//! Schedule model of start_vm, publish_fd and vm_entry in c-host/alloc.inc,
//! with the publication order of lunox_host_entry. This is a model of the C
//! code, not the C code. Shared fields are non-atomic cells outside the
//! mutex, so an access that the handshake leaves unordered is a race.
use loom::cell::Cell;
use loom::sync::atomic::{AtomicBool, Ordering::SeqCst};
use loom::sync::{Arc, Condvar, Mutex};
use loom::thread;

struct Startup {
    mutex: Mutex<()>,
    ready: Condvar,
    fd: Cell<i32>,
    published: Cell<bool>,
    // Set by pthread_cond_destroy and pthread_mutex_destroy. Every use
    // checks it. Unlocking is taken to touch the mutex last at its release.
    destroyed: AtomicBool,
    used_after: AtomicBool,
}

impl Startup {
    fn touch(&self) {
        if self.destroyed.load(SeqCst) {
            self.used_after.store(true, SeqCst);
        }
    }

    fn publish(&self, fd: i32, signal_after_unlock: bool) {
        self.touch();
        let guard = self.mutex.lock().unwrap();
        self.fd.set(fd);
        self.published.set(true);
        if signal_after_unlock {
            drop(guard);
        }
        self.touch();
        self.ready.notify_one();
    }
}

#[derive(Clone, Copy)]
struct Run {
    // None when no stack size lets pthread_create succeed.
    fd: Option<i32>,
    // Loom has no spurious wakeups. An early signal stands in for one.
    early_signal: bool,
    signal_after_unlock: bool,
    recheck: bool,
}

const GOOD: Run = Run {
    fd: Some(7),
    early_signal: false,
    signal_after_unlock: false,
    recheck: true,
};

// Returns the published flag and descriptor that start_vm read, its
// success, and whether the worker used a destroyed object.
fn start(run: Run) -> (bool, i32, bool, bool) {
    let s = Arc::new(Startup {
        mutex: Mutex::new(()),
        ready: Condvar::new(),
        fd: Cell::new(-1),
        published: Cell::new(false),
        destroyed: AtomicBool::new(false),
        used_after: AtomicBool::new(false),
    });
    let shared = s.clone();
    let mut worker = run.fd.map(|fd| {
        thread::spawn(move || {
            if run.early_signal {
                shared.ready.notify_one();
            }
            shared.publish(fd, run.signal_after_unlock);
        })
    });
    let (mut published, mut fd) = (false, 0);
    if worker.is_some() {
        let mut guard = s.mutex.lock().unwrap();
        while !s.published.get() {
            guard = s.ready.wait(guard).unwrap();
            if !run.recheck {
                break;
            }
        }
        published = s.published.get();
        fd = s.fd.get();
        drop(guard);
        if fd < 0 {
            worker.take().unwrap().join().unwrap();
        }
    }
    let ok = worker.is_some();
    s.destroyed.store(true, SeqCst);
    // Not part of start_vm. Let the worker finish before reading the flag.
    if let Some(worker) = worker {
        worker.join().unwrap();
    }
    (published, fd, ok, s.used_after.load(SeqCst))
}

// A lost wakeup leaves every thread blocked, which loom reports.
#[test]
fn publication_reaches_the_creator_once() {
    loom::model(|| assert_eq!(start(GOOD), (true, 7, true, false)));
}

#[test]
fn worker_failure_is_published_and_joined() {
    let run = Run {
        fd: Some(-1),
        ..GOOD
    };
    loom::model(move || assert_eq!(start(run), (true, -1, false, false)));
}

#[test]
fn creation_failure_never_waits() {
    let run = Run { fd: None, ..GOOD };
    loom::model(move || assert_eq!(start(run), (false, 0, false, false)));
}

#[test]
fn an_early_wakeup_waits_again() {
    let run = Run {
        early_signal: true,
        ..GOOD
    };
    loom::model(move || assert_eq!(start(run), (true, 7, true, false)));
}

// Whether some schedule of a changed protocol gives a bad result.
fn some_schedule(run: Run, bad: fn((bool, i32, bool, bool)) -> bool) -> bool {
    let found = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let seen = found.clone();
    loom::model(move || {
        if bad(start(run)) {
            seen.store(true, SeqCst);
        }
    });
    found.load(SeqCst)
}

#[test]
fn a_single_check_accepts_an_early_wakeup() {
    let run = Run {
        early_signal: true,
        recheck: false,
        ..GOOD
    };
    assert!(some_schedule(run, |out| !out.0));
}

#[test]
fn signalling_after_unlock_uses_a_destroyed_condvar() {
    let run = Run {
        signal_after_unlock: true,
        ..GOOD
    };
    assert!(some_schedule(run, |out| out.3));
}
