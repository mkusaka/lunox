/* Main of the matched dynamic Linux CLI. Entering Rust from here skips the
 * standard library's runtime entry, which reads /proc/self/maps to name the
 * stack guard page in its overflow message. SIGPIPE keeps its default action
 * as in lua.c. Rust reads argv through glibc's .init_array arguments. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdlib.h>

extern void lunox_cli_entry(void) __asm__(LUNOX_ENTRY);

int main(void) {
    /* Files the VM opens must not land on a closed standard descriptor. */
    struct pollfd fds[] = {{.fd = 0}, {.fd = 1}, {.fd = 2}};
    while (poll(fds, 3, 0) == -1)
        if (errno != EINTR) abort();
    for (int i = 0; i < 3; i++)
        if ((fds[i].revents & POLLNVAL) && open("/dev/null", O_RDWR) == -1) abort();
    lunox_cli_entry();
}
