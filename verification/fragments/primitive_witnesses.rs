//! Ordinary source examples for primitive lowering.
use super::*;
use super::super::super::strings;

verus! {
fn integer_folds(Ghost(g): Ghost<Scope>, Ghost(x): Ghost<Ctx>, Ghost(s): Ghost<Store>) {
    let negated = Expr::Unary("-", Box::new(Expr::Int(2)));
    let added = Expr::Binary("+", Box::new(Expr::Int(2)), Box::new(Expr::Int(3)), None);
    proof {
        words();
        reveal_with_fuel(eval, 3);
        reveal(combine);
        assert(folding::numeric_binary(6, Value::Int(2), Value::Int(3)) == Some(Value::Int(5))) by {
            lowering::binary_integer(6, 2, 3);
        }
        assert(binary_effect(x, "+"@, Value::Int(2), Value::Int(3), s) == Some((Value::Int(5), s)));
        assert(eval(negated, g, x, s) == Some((Value::Int(-2i64), s)));
        assert(eval(added, g, x, s) == Some((Value::Int(5), s)));
    }
    let _ = folded_number(&negated);
    let _ = folded_number(&added);
}

fn float_negation(Ghost(x): Ghost<Ctx>)
    requires folding::numeric_unary_reply("-"@, Value::FloatBits(0x3ff8_0000_0000_0000u64))
        == Some(Value::FloatBits(0xbff8_0000_0000_0000u64)),
{
    let name = "n".to_string();
    let left = Expr::Var("n".to_string());
    let ghost a = left;
    let expr = Expr::Unary("-", Box::new(left));
    let arg = Expr::Var("n".to_string());
    let ghost operand = arg;
    let bitwise = Expr::Unary("~", Box::new(arg));
    let ghost g = Scope { locals:seq![(name, 0usize)], vararg:None, fixed:0, flags:0, table_slot:None };
    let ghost v = Value::FloatBits(0x3ff8_0000_0000_0000u64);
    let ghost s = Store { locals:seq![v], outside:Seq::empty(), log:Seq::empty(), id:0 };
    proof {
        words();
        assert(variable("n"@, g.locals, x, s) == Some(Ref::Slot(0)));
        assert(place_of(a, g, x, s) == Some((Ref::Slot(0), s)));
        assert(eval(a, g, x, s) == Some((v, s)));
        assert(eval(expr, g, x, s) == Some((Value::FloatBits(0xbff8_0000_0000_0000u64), s)));
        let k = Value::FloatBits(0x40f0_0010_0000_0000u64);
        let t = Store { locals: seq![k], ..s };
        assert(bind::table_key(Value::FloatBits(0x40f0_0010_0000_0000u64)) == Some(Value::Int(65537))) by (compute_only);
        assert(place_of(operand,g,x,t)==Some((Ref::Slot(0),t)));
        assert(eval(operand,g,x,t)==Some((k,t)));
        assert(eval(bitwise,g,x,t)==Some((Value::Int(-65538i64),t)));
    }
}

fn boolean_raw_key(Ghost(x): Ghost<Ctx>) {
    let name = "t".to_string();
    let name_ref = Expr::Var("t".to_string());
    let ghost receiver = name_ref;
    let index = Expr::Index(Box::new(name_ref), Box::new(Expr::Bool(true)));
    let ghost g = Scope { locals: seq![(name, 0usize)], vararg: None, fixed: 0,
        flags: 0, table_slot: None };
    let ghost at = Address { table: 1, key: Value::Bool(true) };
    let ghost s = Store { locals: seq![Value::Table(1)], outside: Seq::empty(),
        log: seq![Entry::Write { at, value: Value::Int(7) }], id: 2 };
    proof {
        assert(variable("t"@, g.locals, x, s) == Some(Ref::Slot(0)));
        assert(place_of(receiver, g, x, s) == Some((Ref::Slot(0), s)));
        assert(eval(receiver, g, x, s) == Some((Value::Table(1), s)));
        assert(!hidden(receiver, g));
        assert(!pending(receiver, Expr::Bool(true), g, x));
        assert(place_of(index, g, x, s) == Some((Ref::Field(at), s))) by {
            reveal(place_of);
        };
        assert(field(Value::Table(1), Value::Bool(true)) == Some(Ref::Field(at)));
        assert(raw(s.log, at) == Value::Int(7)) by {
            super::super::super::last_write(Seq::empty(), s.log.last(), at);
            assert(Seq::<Entry>::empty().push(s.log.last()) =~= s.log);
        }
        assert(!needs_field(Request::Index, at, store_heap(s)));
        assert(read_ref(x, Ref::Field(at), s) == Some((Value::Int(7), s)));
        assert(eval(index, g, x, s) == Some((Value::Int(7), s)));
    }
}

fn integral_float_key(Ghost(x): Ghost<Ctx>) {
    let table_name = "t".to_string();
    let key_name = "k".to_string();
    let left = Expr::Var("t".to_string());
    let right = Expr::Var("k".to_string());
    let ghost a = left;
    let ghost b = right;
    let index = Expr::Index(Box::new(left), Box::new(right));
    let ghost g = Scope { locals: seq![(table_name, 0usize), (key_name, 1usize)],
        vararg: None, fixed: 0, flags: 0, table_slot: None };
    let ghost float = Value::FloatBits(0x40f0_0010_0000_0000u64); // 65537.0
    let ghost written = Address { table: 1, key: Value::Int(65537) };
    let ghost at = Address { table: 1, key: float };
    let ghost entry = Entry::Write { at: written, value: Value::Int(7) };
    let ghost s = Store { locals: seq![Value::Table(1), float], outside: Seq::empty(),
        log: seq![entry], id: 2 };
    proof {
        reveal_strlit("t");
        reveal_strlit("k");
        assert(lookup(g.locals, "t"@, 2) == Some(0usize)) by { reveal_with_fuel(lookup, 3); };
        assert(variable("t"@, g.locals, x, s) == Some(Ref::Slot(0)));
        assert(variable("k"@, g.locals, x, s) == Some(Ref::Slot(1)));
        assert(place_of(a, g, x, s) == Some((Ref::Slot(0), s)));
        assert(place_of(b, g, x, s) == Some((Ref::Slot(1), s)));
        assert(eval(a, g, x, s) == Some((Value::Table(1), s)));
        assert(eval(b, g, x, s) == Some((float, s)));
        assert(bind::table_key(Value::FloatBits(0x40f0_0010_0000_0000u64)) == Some(Value::Int(65537))) by (compute_only);
        assert(bind::table_key(Value::FloatBits(1u64 << 63)) == Some(Value::Int(0))) by (compute_only);
        assert(bind::table_key(Value::FloatBits(0x7ff8_0000_0000_0000u64)).is_none()) by (compute_only);
        assert(bind::table_key(Value::Nil).is_none()) by (compute_only);
        assert(field(Value::Table(1), float) == Some(Ref::Field(at)));
        assert(!hidden(a, g) && !pending(a, b, g, x));
        assert(place_of(index, g, x, s) == Some((Ref::Field(at), s))) by { reveal(place_of); };
        assert(raw(s.log, at) == Value::Int(7)) by {
            bind::last_write(Seq::empty(), entry, at);
            assert(Seq::<Entry>::empty().push(entry) =~= s.log);
        }
        assert(!needs_field(Request::Index, at, store_heap(s)));
        assert(read_ref(x, Ref::Field(at), s) == Some((Value::Int(7), s)));
        assert(eval(index, g, x, s) == Some((Value::Int(7), s)));
    }
}

fn hidden_vararg_float_key() {
    let mut args = vec![Value::Nil; 65536usize];
    args.push(Value::Int(7));
    let l = Layout { strings: Vec::new(), descriptors: Vec::new(), bodies: Vec::new(),
        arity: Vec::new(), budget: Vec::new(), hidden: true, fixed: 0, args, n_token: 0,
        regs: vec![0usize, 1usize], up: Vec::new(), constants: Vec::new() };
    let vararg = "args".to_string();
    let name = "k".to_string();
    let left = Expr::Var("args".to_string());
    let right = Expr::Var("k".to_string());
    let ghost a = left;
    let ghost b = right;
    let index = Expr::Index(Box::new(left), Box::new(right));
    let ghost x = Ctx { l, cap: Seq::empty(), native_numbers: false };
    let ghost g = Scope { locals: seq![(vararg, 0usize), (name, 1usize)],
        vararg: Some("args"@), fixed: 0, flags: 1, table_slot: None };
    let ghost key = Value::FloatBits(0x40f0_0010_0000_0000u64);
    let ghost s = Store { locals: seq![Value::Nil, key], outside: Seq::empty(), log: Seq::empty(), id: 0 };
    proof {
        reveal_strlit("args");
        reveal_strlit("k");
        assert(lookup(g.locals, "args"@, 2) == Some(0usize)) by { reveal_with_fuel(lookup, 3); };
        assert(hidden(a, g) && hidden_args(g, l));
        assert(variable("k"@, g.locals, x, s) == Some(Ref::Slot(1)));
        assert(place_of(b, g, x, s) == Some((Ref::Slot(1), s)));
        assert(eval(b, g, x, s) == Some((key, s)));
        assert(bind::table_key(Value::FloatBits(0x40f0_0010_0000_0000u64)) == Some(Value::Int(65537))) by (compute_only);
        super::super::super::variadic::normalized_numeric_index(&l, key, 65537);
        assert(eval(index, g, x, s) == Some((Value::Int(7), s)));
    }
}

fn missing_nil_key(Ghost(x): Ghost<Ctx>)
    requires !field_handler(Request::Index, Address { table:1, key:Value::Nil },
        Heap { outside:Seq::empty(), log:Seq::empty(), id:2 }),
        !field_handler(Request::NewIndex, Address { table:1, key:Value::Nil },
            Heap { outside:Seq::empty(), log:Seq::empty(), id:2 }),
{
    let name = "t".to_string();
    let left = Expr::Var("t".to_string());
    let ghost a = left;
    let index = Expr::Index(Box::new(left), Box::new(Expr::Nil));
    let ghost g = Scope { locals: seq![(name, 0usize)], vararg: None, fixed: 0,
        flags: 0, table_slot: None };
    let ghost s = Store { locals:seq![Value::Table(1)], outside:Seq::empty(), log:Seq::empty(), id:2 };
    let ghost at = Address { table:1, key:Value::Nil };
    proof {
        assert(variable("t"@, g.locals, x, s) == Some(Ref::Slot(0)));
        assert(place_of(a, g, x, s) == Some((Ref::Slot(0), s)));
        assert(eval(a, g, x, s) == Some((Value::Table(1), s)));
        assert(!hidden(a, g) && !pending(a, Expr::Nil, g, x));
        assert(place_of(index, g, x, s) == Some((Ref::Field(at), s))) by { reveal(place_of); };
        assert(raw(s.log, at) == Value::Nil);
        assert(!needs_field(Request::Index, at, store_heap(s)));
        assert(!needs_field(Request::NewIndex, at, store_heap(s)));
        assert(eval(index, g, x, s) == Some((Value::Nil, s)));
        assert(write_field(x.l, at, Value::Int(7), store_heap(s)).is_none());
    }
}

fn unanswered_table_index()
    requires field_handler(Request::Index, Address { table:1, key:Value::Nil },
        Heap { outside:Seq::empty(), log:Seq::empty(), id:2 }),
        ask(Request::Index, seq![Value::Table(1), Value::Nil],
            Heap { outside:Seq::empty(), log:Seq::empty(), id:2 }).is_none(),
{
    let l = Layout { strings: Vec::new(), descriptors: Vec::new(), bodies: Vec::new(),
        arity: Vec::new(), budget: Vec::new(), hidden: false, fixed: 0, args: Vec::new(),
        n_token: 0, regs: vec![0usize, 1usize, 2usize], up: Vec::new(), constants: Vec::new() };
    let ghost a: Snapshot = (seq![Value::Table(1),Value::Nil,Value::Int(7)], Seq::empty(), 2usize, 0int);
    let ghost code = seq![0x0100_010cu32]; // GETTABLE 2 0 1
    proof {
        let w = code[0];
        assert(word(0x0100_010cu32, 12, 2, 0, 1, false)) by (compute_only);
        assert(tag(w)==12);
        assert(bind::decode_spec(w)==bind::Action::Load(2,bind::Source::Reg(0),bind::Source::Reg(1),false));
        assert(bind::valid(&l, a.0, bind::decode_spec(w)));
        assert(bind::read(&l,a.0,bind::Source::Reg(0))==Value::Table(1));
        assert(bind::read(&l,a.0,bind::Source::Reg(1))==Value::Nil);
        let h = Heap { outside:Seq::empty(), log:Seq::empty(), id:2 };
        assert(a.0.skip(l.regs.len() as int) =~= h.outside);
        assert(heap(l,a)==h);
        assert(needs_field(Request::Index, Address { table:1,key:Value::Nil }, h));
        assert(needs_index_reply(l,a,w));
        assert(indexed_answer(l,a,code).is_none());
        assert(world_trace(l,a,code,1).is_none());
    }
}

fn boolean_arithmetic(Ghost(x): Ghost<Ctx>)
    requires super::super::super::capture::detached(&x.l,0),
        ask(Request::Arithmetic(1),seq![Value::Bool(true),Value::Int(0)],
            Heap { outside:Seq::empty(),log:Seq::empty(),id:0 })
            ==Some((seq![Value::Int(42)],Heap { outside:Seq::empty(),log:Seq::empty(),id:0 })),
{
    let left=Expr::Bool(true);
    let right=Expr::Int(0);
    let ghost a=left;
    let ghost b=right;
    let e=Expr::Binary("-",Box::new(left),Box::new(right),None);
    let ghost g=Scope { locals:Seq::empty(),vararg:None,fixed:0,flags:0,table_slot:None };
    let ghost s=Store { locals:Seq::empty(),outside:Seq::empty(),log:Seq::empty(),id:0 };
    proof {
        words();
        assert(request_value(x,Request::Arithmetic(1),seq![Value::Bool(true),Value::Int(0)],s)
            ==Some((Value::Int(42),s)));
        reveal_strlit("-");
        assert(!logical("-"@) && event("-"@)==Some(7usize));
        assert(binary_effect(x,"-"@,Value::Bool(true),Value::Int(0),s)==Some((Value::Int(42),s))) by {
            reveal(binary_effect);
        };
        assert(eval(a,g,x,s)==Some((Value::Bool(true),s)));
        assert(eval(b,g,x,s)==Some((Value::Int(0),s)));
        assert(combine("-"@,Value::Bool(true),b,g,x,s)==Some((Value::Int(42),s))) by { reveal(combine); };
        assert(eval(e,g,x,s)==combine("-"@,Value::Bool(true),b,g,x,s));
    }
}

fn float_concat()
    requires strings::formatted_float(Value::FloatBits(0x3ff8_0000_0000_0000u64))
        == seq![49u8, 46u8, 53u8], // Native formatting of 1.5.
{
    let l = Layout { strings: vec![vec![120u8], vec![49u8, 46u8, 53u8, 120u8]],
        descriptors: Vec::new(), bodies: Vec::new(), arity: Vec::new(), budget: Vec::new(),
        hidden: false, fixed: 0, args: Vec::new(), n_token: 0, regs: vec![0usize, 1usize],
        up: Vec::new(), constants: Vec::new() };
    let name = "n".to_string();
    let suffix = "s".to_string();
    let left = Expr::Var("n".to_string());
    let right = Expr::Var("s".to_string());
    let ghost a = left;
    let ghost b = right;
    let expr = Expr::Binary("..", Box::new(left), Box::new(right), None);
    let ghost x = Ctx { l, cap: Seq::empty(), native_numbers: false };
    let ghost g = Scope { locals: seq![(name, 0usize), (suffix, 1usize)], vararg: None, fixed: 0,
        flags: 0, table_slot: None };
    let ghost v = Value::FloatBits(0x3ff8_0000_0000_0000u64);
    let ghost s = Store { locals: seq![v, Value::Text(0, 1)], outside: Seq::empty(), log: Seq::empty(), id: 0 };
    proof {
        words();
        reveal_strlit("n");
        reveal_strlit("s");
        assert("n"@ != "s"@);
        assert(lookup(g.locals, "n"@, 2) == Some(0usize)) by { reveal_with_fuel(lookup, 3); };
        assert(variable("n"@, g.locals, x, s) == Some(Ref::Slot(0)));
        assert(place_of(a, g, x, s) == Some((Ref::Slot(0), s)));
        assert(eval(a, g, x, s) == Some((v, s)));
        strings::token_bytes(&l, 0);
        assert(strings::data(&l, Value::Text(0, 1)) == seq![120u8]);
        let bytes = seq![49u8, 46u8, 53u8, 120u8];
        strings::named_last(&l, bytes);
        assert(strings::formatted_float(v)+strings::data(&l, Value::Text(0, 1)) =~= bytes);
        strings::formatted_join(&l, v, Value::Text(0, 1));
        assert(strings::joined(&l, v, Value::Text(0, 1)) == Some(Value::Text(1, 4)));
        assert(variable("s"@, g.locals, x, s) == Some(Ref::Slot(1)));
        assert(place_of(b, g, x, s) == Some((Ref::Slot(1), s)));
        assert(eval(b, g, x, s) == Some((Value::Text(0, 1), s)));
        let vs = seq![v, Value::Text(0, 1)];
        strings::reject_nontext(&l, vs, 0);
        assert(concat_needs_service(vs));
        let h = store_heap(s);
        assert(vs.skip(1) =~= seq![Value::Text(0, 1)]);
        assert(concat_reduce(l, vs.skip(1), h) == Some((Value::Text(0, 1), h)));
        assert(concat_pair_result(l, v, Value::Text(0, 1), h) == Some((Value::Text(1, 4), h)));
        assert(concat_reduce(l, vs, h) == Some((Value::Text(1, 4), h)));
        assert(concat_result(x, vs, s) == Some((Value::Text(1, 4), s)));
        assert(binary_effect(x, ".."@, v, Value::Text(0, 1), s) == Some((Value::Text(1, 4), s)));
        assert(combine(".."@, v, b, g, x, s) == Some((Value::Text(1, 4), s)));
        assert(eval(expr, g, x, s) == Some((Value::Text(1, 4), s)));
    }
}
}
