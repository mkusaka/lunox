//! Ordinary source examples for primitive lowering.
use super::*;
use super::super::super::strings;

verus! {
proof fn empty_open(regs:Seq<Value>)
    ensures super::super::super::capture::publish(super::super::super::capture::open_slots(Seq::empty()),regs)==Map::<int,Value>::empty(),
{
    use super::super::super::capture;
    capture::owners_initial(Seq::empty());
    capture::owned_below(Seq::empty(),Seq::empty());
    let slots=capture::open_slots(Seq::empty());
    capture::published(slots,regs);
    assert(capture::publish(slots,regs) =~= Map::<int,Value>::empty());
}

proof fn binary_example(e:Expr,g:Scope,x:Ctx,s:Store,a:Value,out:(Value,Store))
    requires e is Binary, eval(*e->Binary_1,g,x,s)==Some((a,s)),
        eval(*e->Binary_2,g,x,s).is_some() && eval(*e->Binary_2,g,x,s).unwrap().1==s,
        combine(e->Binary_0@,a,*e->Binary_2,g,x,s)==Some(out),
    ensures eval(e,g,x,s)==Some(out),
{
    let (op,left,right)=(e->Binary_0@,*e->Binary_1,*e->Binary_2);
    operand_syntax_agrees(left,g,x,s,a,s);
    assert(operand_read(left,g,s,a)==a);
    assert(eval(e,g,x,s)==combine_operand(op,left,a,right,g,x,s));
    assert(combine_operand(op,left,a,right,g,x,s)==combine(op,a,right,g,x,s)) by {
        reveal(combine_operand); reveal(combine);
    }
}

#[verifier::spinoff_prover]
fn integer_folds(Ghost(g): Ghost<Scope>, Ghost(x): Ghost<Ctx>, Ghost(s): Ghost<Store>) {
    let negated = Expr::Unary("-", Box::new(Expr::Int(2)));
    let added = Expr::Binary("+", Box::new(Expr::Int(2)), Box::new(Expr::Int(3)), None);
    proof {
        words();
        assert(folding::numeric_binary(6, Value::Int(2), Value::Int(3)) == Some(Value::Int(5))) by {
            lowering::binary_integer(6, 2, 3);
        }
        assert(binary_effect(x, "+"@, Value::Int(2), Value::Int(3), s) == Some((Value::Int(5), s)));
        assert(unary("-"@,Value::Int(2))==Some(Value::Int(-2i64)));
        assert(eval(Expr::Int(2),g,x,s)==Some((Value::Int(2),s)));
        assert(eval(negated,g,x,s)==unary_action("-"@)(x,Value::Int(2),s));
        assert(eval(negated,g,x,s)==Some((Value::Int(-2i64),s)));
        let out=(Value::Int(5),s);
        assert(combine("+"@,Value::Int(2),Expr::Int(3),g,x,s)==Some(out));
        binary_example(added,g,x,s,Value::Int(2),out);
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
    let ghost g = Scope { locals:seq![(name, 0usize)], vararg:None, fixed:0, flags:0 };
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
        flags: 0 };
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
        vararg: None, fixed: 0, flags: 0 };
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
        assert(!hidden(a,g) && captured_receiver(a,g,x).is_none());
        local_operand(a,g);
        assert(operand_read(a,g,s,Value::Table(1))==Value::Table(1));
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
    let ghost x = Ctx { l, cap: Seq::empty(), child_at: Map::empty(), table_widths: Map::empty() };
    let ghost g = Scope { locals: seq![(vararg, 0usize), (name, 1usize)],
        vararg: Some("args"@), fixed: 0, flags: 1 };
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
    requires table_world(Request::Index,Address { table:1, key:Value::Nil },
        Heap { outside:Seq::empty(), open:Map::empty(), log:Seq::empty(), id:2 }) is Raw,
        table_world(Request::NewIndex,Address { table:1, key:Value::Nil },
            Heap { outside:Seq::empty(), open:Map::empty(), log:Seq::empty(), id:2 }) is Raw,
{
    let name = "t".to_string();
    let left = Expr::Var("t".to_string());
    let ghost a = left;
    let index = Expr::Index(Box::new(left), Box::new(Expr::Nil));
    let ghost g = Scope { locals: seq![(name, 0usize)], vararg: None, fixed: 0,
        flags: 0 };
    let ghost s = Store { locals:seq![Value::Table(1)], outside:Seq::empty(), log:Seq::empty(), id:2 };
    let ghost at = Address { table:1, key:Value::Nil };
    proof {
        assert(variable("t"@, g.locals, x, s) == Some(Ref::Slot(0)));
        assert(place_of(a, g, x, s) == Some((Ref::Slot(0), s)));
        assert(eval(a, g, x, s) == Some((Value::Table(1), s)));
        assert(!hidden(a, g) && !pending(a, Expr::Nil, g, x));
        assert(place_of(index, g, x, s) == Some((Ref::Field(at), s))) by { reveal(place_of); };
        assert(raw(s.log, at) == Value::Nil);
        empty_open(s.locals);
        assert(store_heap(s).open==Map::<int,Value>::empty());
        assert(!needs_field(Request::Index, at, store_heap(s)));
        assert(!needs_field(Request::NewIndex, at, store_heap(s)));
        assert(eval(index, g, x, s) == Some((Value::Nil, s)));
        assert(write_index(x.l,Ref::Field(at),Value::Int(7),store_heap(s)).is_none());
    }
}

fn unanswered_table_index()
    requires table_world(Request::Index,Address { table:1, key:Value::Nil },
        Heap { outside:Seq::empty(), open:Map::empty(), log:Seq::empty(), id:2 })==TableAction::Handler(|_:Option<Value>| None),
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
        let h = Heap { outside:Seq::empty(), open:Map::empty(), log:Seq::empty(), id:2 };
        assert(a.0.skip(l.regs.len() as int) =~= h.outside);
        empty_open(a.0);
        assert(heap(l,a).open==h.open);
        assert(heap(l,a)==h);
        assert(needs_field(Request::Index, Address { table:1,key:Value::Nil }, h));
        assert(needs_index_reply(l,a,w));
        assert(indexed_answer(l,a,code).is_none());
        assert(world_trace(l,a,code,1).is_none());
    }
}

fn immediate_signed_zero_word(Ghost(x): Ghost<Ctx>)
    requires x.l.regs.len()==2,
        folding::numeric_binary_reply(6,Value::FloatBits(1u64<<63),Value::Int(0))==Some(Value::FloatImmediate(0)),
        folding::numeric_binary_reply(7,Value::FloatBits(1u64<<63),Value::Int(0))==Some(Value::FloatBits(1u64<<63)),
{
    let w=lowering::immediate(7,false,0).unwrap();
    let name="x".to_string();
    let left=Expr::Var("x".to_string());
    let right=Expr::Int(0);
    let ghost a=left;
    let ghost b=right;
    let e=Expr::Binary("-",Box::new(left),Box::new(right),None);
    proof {
        let prior=Seq::<u32>::empty();
        let code=lowering::emitted(prior,w,1,0);
        assert(1u64<<63 == 0x8000_0000_0000_0000u64) by(bit_vector);
        let negative=Value::FloatBits(1u64<<63);
        let positive=Value::FloatImmediate(0);
        let d:Snapshot=(seq![negative,Value::Nil],Seq::empty(),0usize,0int);
        let s=Store { locals:seq![negative],outside:Seq::empty(),log:Seq::empty(),id:0 };
        let g=Scope { locals:seq![(name,0usize)],vararg:None,fixed:0,flags:0 };
        assert(d.0.skip(2) =~= s.outside);
        reveal_strlit("x"); reveal_strlit("-"); words();
        assert(variable("x"@,g.locals,x,s)==Some(Ref::Slot(0)));
        assert(place_of(a,g,x,s)==Some((Ref::Slot(0),s)));
        assert(eval(a,g,x,s)==Some((negative,s)));
        assert(eval(b,g,x,s)==Some((Value::Int(0),s)));
        folding::unfolded_atom(b);
        lowering::emitted_words(prior,w,1,0);
        source_arithmetic::signed_zero_selection(negative,positive);
        assert(combine("-"@,negative,b,g,x,s)==Some((positive,s))) by { reveal(combine); };
        binary_example(e,g,x,s,negative,(positive,s));
        empty_open(d.0);
        empty_open(s.locals);
        assert(heap(x.l,d)==store_heap(s));
        selected_subtraction_word(x,code,d,s,0,w,1,0,prior,positive);
        assert(completed_value(x,code,d,s,(positive,s),1,2));
    }
}

#[verifier::spinoff_prover]
fn native_division_examples(Ghost(x):Ghost<Ctx>)
    requires folding::numeric_binary_reply(11,Value::Int(7),Value::Int(2))
        ==Some(Value::FloatBits(0x400c_0000_0000_0000u64)),
{
    let name="x".to_string();
    let other="y".to_string();
    let read_y=Expr::Var("y".to_string());
    let local_x=Expr::Var("x".to_string());
    let ghost y=read_y;
    let ghost ax=local_x;
    let locals=Expr::Binary("/",Box::new(local_x),Box::new(read_y),None);
    let left=Expr::Var("x".to_string());
    let right=Expr::Var("x".to_string());
    let ghost a=left;
    let ghost b=right;
    let folded=Expr::Binary("/",Box::new(Expr::Int(7)),Box::new(Expr::Int(2)),None);
    let register=Expr::Binary("/",Box::new(Expr::Int(7)),Box::new(right),None);
    let local=Expr::Binary("/",Box::new(left),Box::new(Expr::Int(2)),None);
    proof {
        words(); reveal_strlit("/"); reveal_strlit("x"); reveal_strlit("y");
        let g=Scope { locals:seq![(name,0usize),(other,1usize)],vararg:None,fixed:0,flags:0 };
        let s=Store { locals:seq![Value::Int(7),Value::Int(2)],outside:Seq::empty(),log:Seq::empty(),id:0 };
        let t=Store { locals:seq![Value::Int(2),Value::Int(2)],..s };
        assert("x"@[0]!="y"@[0]);
        assert(lookup(g.locals,"x"@,2)==Some(0usize)) by { reveal_with_fuel(lookup,3); };
        assert(lookup(g.locals,"y"@,2)==Some(1usize));
        let v=Value::FloatBits(0x400c_0000_0000_0000u64);
        assert(binary_effect(x,"/"@,Value::Int(7),Value::Int(2),s)==Some((v,s)));
        assert(binary_effect(x,"/"@,Value::Int(7),Value::Int(2),t)==Some((v,t)));
        assert(eval(a,g,x,s)==Some((Value::Int(7),s))) by {
            assert(variable("x"@,g.locals,x,s)==Some(Ref::Slot(0)));
            assert(place_of(a,g,x,s)==Some((Ref::Slot(0),s)));
        };
        assert(eval(b,g,x,t)==Some((Value::Int(2),t))) by {
            assert(variable("x"@,g.locals,x,t)==Some(Ref::Slot(0)));
            assert(place_of(b,g,x,t)==Some((Ref::Slot(0),t)));
        };
        assert(eval(Expr::Int(7),g,x,t)==Some((Value::Int(7),t)));
        assert(eval(Expr::Int(7),g,x,s)==Some((Value::Int(7),s)));
        assert(eval(Expr::Int(2),g,x,s)==Some((Value::Int(2),s)));
        assert(combine("/"@,Value::Int(7),b,g,x,t)==Some((v,t))) by { reveal(combine); };
        assert(combine("/"@,Value::Int(7),Expr::Int(2),g,x,s)==Some((v,s))) by { reveal(combine); };
        binary_example(register,g,x,t,Value::Int(7),(v,t));
        binary_example(local,g,x,s,Value::Int(7),(v,s));
        binary_example(folded,g,x,s,Value::Int(7),(v,s));
        assert(variable("y"@,g.locals,x,s)==Some(Ref::Slot(1)));
        assert(place_of(y,g,x,s)==Some((Ref::Slot(1),s)));
        assert(eval(y,g,x,s)==Some((Value::Int(2),s)));
        assert(combine("/"@,Value::Int(7),y,g,x,s)==Some((v,s))) by { reveal(combine); };
        assert(place_of(ax,g,x,s)==Some((Ref::Slot(0),s)));
        assert(eval(ax,g,x,s)==Some((Value::Int(7),s)));
        binary_example(locals,g,x,s,Value::Int(7),(v,s));
    }
}

fn default_string_subtraction(Ghost(x):Ghost<Ctx>)
    requires super::super::super::capture::detached(&x.l,0), x.l.strings.len()>0,
        x.l.strings@[0]@==seq![45u8,48u8,46u8,48u8],
        numeric_string_bytes(seq![45u8,48u8,46u8,48u8])==Some(Value::FloatBits(0x8000_0000_0000_0000u64)),
        folding::numeric_binary_reply(7,Value::FloatBits(0x8000_0000_0000_0000u64),Value::Int(0))
            ==Some(Value::FloatBits(0x8000_0000_0000_0000u64)),
        builtin_string_arithmetic(1,seq![Value::Text(0,4),Value::Int(0)],
            Heap { outside:Seq::empty(),open:Map::empty(),log:Seq::empty(),id:0 }),
{
    let name="x".to_string();
    let left=Expr::Var("x".to_string());
    let right=Expr::Int(0);
    let ghost a=left;
    let ghost b=right;
    let e=Expr::Binary("-",Box::new(left),Box::new(right),None);
    proof {
        words(); reveal_strlit("-"); reveal_strlit("x");
        let g=Scope { locals:seq![(name,0usize)],vararg:None,fixed:0,flags:0 };
        let s=Store { locals:seq![Value::Text(0,4)],outside:Seq::empty(),log:Seq::empty(),id:0 };
        let negative=Value::FloatBits(0x8000_0000_0000_0000u64);
        strings::token_bytes(&x.l,0);
        empty_open(s.locals);
        assert(store_heap(s).open==Map::<int,Value>::empty());
        assert(numeric_coercion(x.l,Value::Text(0,4))==Some(negative));
        assert(variable("x"@,g.locals,x,s)==Some(Ref::Slot(0)));
        assert(place_of(a,g,x,s)==Some((Ref::Slot(0),s)));
        assert(eval(a,g,x,s)==Some((Value::Text(0,4),s)));
        assert(eval(b,g,x,s)==Some((Value::Int(0),s)));
        super::super::super::capture::refresh_empty(s.locals,store_heap(s).open);
        assert(reply_store(s,store_heap(s))==s);
        assert(binary_reply(x.l,1,seq![Value::Text(0,4),Value::Int(0)],store_heap(s))==Some((seq![negative],store_heap(s))));
        assert(combine("-"@,Value::Text(0,4),b,g,x,s)==Some((negative,s))) by { reveal(combine); };
        binary_example(e,g,x,s,Value::Text(0,4),(negative,s));
    }
}

fn boolean_arithmetic(Ghost(x): Ghost<Ctx>)
    requires super::super::super::capture::detached(&x.l,0),
        ask(Request::Arithmetic(1),seq![Value::Bool(true),Value::Int(0)],
            Heap { outside:Seq::empty(),open:Map::empty(),log:Seq::empty(),id:0 })
            ==Some((seq![Value::Int(42)],Heap { outside:Seq::empty(),open:Map::empty(),log:Seq::empty(),id:0 })),
{
    let left=Expr::Bool(true);
    let right=Expr::Int(0);
    let ghost a=left;
    let ghost b=right;
    let e=Expr::Binary("-",Box::new(left),Box::new(right),None);
    let ghost g=Scope { locals:Seq::empty(),vararg:None,fixed:0,flags:0 };
    let ghost s=Store { locals:Seq::empty(),outside:Seq::empty(),log:Seq::empty(),id:0 };
    proof {
        words();
        empty_open(s.locals);
        assert(store_heap(s).open==Map::<int,Value>::empty());
        super::super::super::capture::refresh_empty(s.locals,store_heap(s).open);
        assert(reply_store(s,store_heap(s))==s);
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
        binary_example(e,g,x,s,Value::Bool(true),(Value::Int(42),s));
    }
}

proof fn unanswered_non_table_access(x:Ctx,s:Store,v:Value,k:Value,new:Value)
    requires !(v is Table), ask(Request::Index,seq![v,k],store_heap(s)).is_none(),
        ask(Request::NewIndex,seq![v,k,new],store_heap(s)).is_none(),
    ensures field(v,k)==Some(Ref::Index(v,k)), read_ref(x,Ref::Index(v,k),s).is_none(),
        write_index(x.l,Ref::Index(v,k),new,store_heap(s)).is_none(),
{}

fn non_table_nan_index(Ghost(x):Ghost<Ctx>,Ghost(h):Ghost<Heap>)
    requires h==store_heap(Store {locals:seq![Value::Bool(false),Value::FloatBits(0x7ff8_0000_0000_0000u64)],
            outside:h.outside,log:h.log,id:h.id}),
        ask(Request::Index,seq![Value::Bool(false),Value::FloatBits(0x7ff8_0000_0000_0000u64)],h)
            ==Some((seq![Value::Int(7)],h)),
{
    let tn="t".to_string();
    let kn="k".to_string();
    let t=Expr::Var("t".to_string());
    let k=Expr::Var("k".to_string());
    let ghost (a,b)=(t,k);
    let e=Expr::Index(Box::new(t),Box::new(k));
    proof {
        reveal_strlit("t"); reveal_strlit("k");
        let nan=Value::FloatBits(0x7ff8_0000_0000_0000u64);
        let g=Scope { locals:seq![(tn,0usize),(kn,1usize)],vararg:None,fixed:0,flags:0 };
        let s=Store { locals:seq![Value::Bool(false),nan],outside:h.outside,log:h.log,id:h.id };
        assert(lookup(g.locals,"t"@,2)==Some(0usize)) by { reveal_with_fuel(lookup,3); };
        assert(lookup(g.locals,"k"@,2)==Some(1usize));
        assert(variable("t"@,g.locals,x,s)==Some(Ref::Slot(0)) && variable("k"@,g.locals,x,s)==Some(Ref::Slot(1)));
        assert(place_of(a,g,x,s)==Some((Ref::Slot(0),s)) && place_of(b,g,x,s)==Some((Ref::Slot(1),s)));
        assert(eval(a,g,x,s)==Some((Value::Bool(false),s)) && eval(b,g,x,s)==Some((nan,s)));
        local_operand(a,g); local_operand(b,g);
        super::super::super::capture::refresh_published(super::super::super::capture::open_slots(s.log),s.locals);
        assert(reply_store(s,h)==s);
        assert(!hidden(a,g) && !pending(a,b,g,x));
        assert(place_of(e,g,x,s)==Some((Ref::Index(Value::Bool(false),nan),s))) by { reveal(place_of); };
        assert(eval(e,g,x,s)==Some((Value::Int(7),s)));
    }
}

#[verifier::spinoff_prover]
fn string_receiver_method(Ghost(h):Ghost<Heap>)
    requires h==store_heap(Store {locals:seq![Value::Text(0,1)],outside:h.outside,log:h.log,id:h.id}),
        ask(Request::Index,seq![Value::Text(0,1),Value::Text(2,1)],h)==Some((seq![Value::Opaque(1)],h)),
        ask(Request::Call(1),seq![Value::Opaque(1),Value::Text(0,1)],h)==Some((seq![Value::Text(1,1)],h)),
{
    let key=vec!['m' as u8];
    let ghost bytes=key@;
    let l=Layout { strings:vec![vec![97u8],vec![65u8],key],descriptors:Vec::new(),bodies:Vec::new(),
        arity:Vec::new(),budget:Vec::new(),hidden:false,fixed:0,args:Vec::new(),n_token:0,
        regs:vec![0usize,1usize],up:Vec::new(),constants:Vec::new() };
    let name="x".to_string();
    let a=Expr::Var("x".to_string());
    let ghost obj=a;
    let args=Vec::new();
    let ghost es=args@;
    let e=Expr::Method(Box::new(a),"m".to_string(),args,1);
    proof {
        reveal_strlit("x"); reveal_strlit("m");
        let x=Ctx { l,cap:Seq::empty(),child_at:Map::empty(),table_widths:Map::empty() };
        let g=Scope { locals:seq![(name,0usize)],vararg:None,fixed:0,flags:0 };
        let s=Store { locals:seq![Value::Text(0,1)],outside:h.outside,log:h.log,id:h.id };
        super::super::super::capture::detached_without_children(&l,0);
        assert(variable("x"@,g.locals,x,s)==Some(Ref::Slot(0)));
        assert(place_of(obj,g,x,s)==Some((Ref::Slot(0),s)));
        assert(eval(obj,g,x,s)==Some((Value::Text(0,1),s)));
        assert(l.strings@.last()==l.strings@[2]);
        assert(l.strings@[2]@ =~= bytes);
        strings::named_last(&l,bytes);
        assert(vstd::utf8::is_ascii_chars("m"@));
        vstd::utf8::is_ascii_chars_encode_utf8("m"@);
        assert(vstd::utf8::encode_utf8("m"@) =~= bytes);
        assert(text(l,bytes)==Value::Text(2,1));
        super::super::super::capture::refresh_published(super::super::super::capture::open_slots(s.log),s.locals);
        assert(reply_store(s,h)==s);
        assert(read_ref(x,field(Value::Text(0,1),Value::Text(2,1)).unwrap(),s)==Some((Value::Opaque(1),s)));
        assert(argument_values(es,g,x,s)==Some((Seq::<Value>::empty(),s)));
        assert(call_window(e,g,x,s)==Some((seq![Value::Opaque(1),Value::Text(0,1)],s)));
        assert(eval(e,g,x,s)==Some((Value::Text(1,1),s)));
    }
}

fn raw_table_length(Ghost(x):Ghost<Ctx>,Ghost(h):Ghost<Heap>)
    requires h==store_heap(Store {locals:seq![Value::Table(1)],outside:h.outside,log:h.log,id:h.id}),
        !length_handler(1,h), raw(h.log,Address { table:1,key:Value::Int(1) })==Value::Bool(true),
        raw(h.log,Address { table:1,key:Value::Int(2) })==Value::Nil,
        ask(Request::RawLength,seq![Value::Table(1)],h)==Some((seq![Value::Int(1)],h)),
{
    let name="t".to_string();
    let v=Expr::Var("t".to_string());
    let ghost a=v;
    let e=Expr::Unary("#",Box::new(v));
    proof {
        words(); reveal_strlit("t"); reveal_strlit("#");
        let g=Scope { locals:seq![(name,0usize)],vararg:None,fixed:0,flags:0 };
        let s=Store { locals:seq![Value::Table(1)],outside:h.outside,log:h.log,id:h.id };
        assert(variable("t"@,g.locals,x,s)==Some(Ref::Slot(0)));
        assert(place_of(a,g,x,s)==Some((Ref::Slot(0),s)));
        assert(eval(a,g,x,s)==Some((Value::Table(1),s)));
        assert(table_border(1,1,h));
        assert(eval(e,g,x,s)==Some((Value::Int(1),s)));
    }
}

#[verifier::spinoff_prover]
fn comparison_examples() {
    let a_bytes=vec![107u8];
    let b_bytes=vec![122u8];
    let ghost (sign_a,sign_b)=(a_bytes@,b_bytes@);
    let l=Layout { strings:vec![b_bytes,a_bytes],descriptors:Vec::new(),bodies:Vec::new(),
        arity:Vec::new(),budget:Vec::new(),hidden:false,fixed:0,args:Vec::new(),n_token:0,
        regs:vec![0usize,1usize],up:Vec::new(),constants:Vec::new() };
    let xn="x".to_string();
    let yn="y".to_string();
    let x1=Expr::Var("x".to_string());
    let x2=Expr::Var("x".to_string());
    let x3=Expr::Var("x".to_string());
    let by=Expr::Var("y".to_string());
    let key=Expr::Bytes(Rc::new(vec![107u8]));
    let ghost (a,b,c,d,k)=(x1,x2,x3,by,key);
    let imm=Expr::Binary("<",Box::new(x1),Box::new(Expr::Int(4)),None);
    let pool=Expr::Binary("==",Box::new(x2),Box::new(key),None);
    let regs=Expr::Binary("<",Box::new(x3),Box::new(by),None);
    proof {
        words(); reveal_strlit("<"); reveal_strlit("=="); reveal_strlit("x"); reveal_strlit("y");
        let x=Ctx { l,cap:Seq::empty(),child_at:Map::empty(),table_widths:Map::empty() };
        let g=Scope { locals:seq![(xn,0usize),(yn,1usize)],vararg:None,fixed:0,flags:0 };
        let s=Store { locals:seq![Value::Text(1,1),Value::Text(0,1)],outside:Seq::empty(),log:Seq::empty(),id:0 };
        let t=Store { locals:seq![Value::FloatImmediate(3),Value::Nil],..s };
        assert("x"@[0]!="y"@[0]);
        assert(lookup(g.locals,"x"@,2)==Some(0usize)) by { reveal_with_fuel(lookup,3); };
        assert(lookup(g.locals,"y"@,2)==Some(1usize));
        assert(variable("x"@,g.locals,x,s)==Some(Ref::Slot(0)) && variable("y"@,g.locals,x,s)==Some(Ref::Slot(1)));
        assert(variable("x"@,g.locals,x,t)==Some(Ref::Slot(0)));
        assert(place_of(a,g,x,t)==Some((Ref::Slot(0),t)));
        assert(place_of(b,g,x,s)==Some((Ref::Slot(0),s)) && place_of(c,g,x,s)==Some((Ref::Slot(0),s)));
        assert(place_of(d,g,x,s)==Some((Ref::Slot(1),s)));
        assert(eval(a,g,x,t)==Some((Value::FloatImmediate(3),t)));
        assert(eval(b,g,x,s)==Some((Value::Text(1,1),s)) && eval(c,g,x,s)==Some((Value::Text(1,1),s)));
        assert(eval(d,g,x,s)==Some((Value::Text(0,1),s)));
        let bytes=seq![107u8];
        assert(l.strings@[1]@ =~= sign_a);
        assert(l.strings@[0]@ =~= sign_b);
        assert(l.strings@[0]@ =~= seq![122u8]);
        assert(l.strings@.last()==l.strings@[1]);
        assert(l.strings@[1]@ =~= bytes);
        strings::named_last(&l,bytes);
        assert(text(l,bytes)==Value::Text(1,1));
        assert(k->Bytes_0@ =~= bytes);
        assert(eval(k,g,x,s)==Some((Value::Text(1,1),s)));
        strings::token_bytes(&l,0); strings::token_bytes(&l,1);
        comparison::scalar(l,58,Value::FloatImmediate(3),Value::Int(4));
        comparison::text_example(l,Value::Text(1,1),Value::Text(0,1));
        assert(combine("<"@,Value::FloatImmediate(3),Expr::Int(4),g,x,t)==Some((Value::Bool(true),t))) by { reveal(combine); };
        assert(combine("=="@,Value::Text(1,1),k,g,x,s)==Some((Value::Bool(true),s))) by { reveal(combine); };
        assert(combine("<"@,Value::Text(1,1),d,g,x,s)==Some((Value::Bool(true),s))) by { reveal(combine); };
        binary_example(imm,g,x,t,Value::FloatImmediate(3),(Value::Bool(true),t));
        binary_example(pool,g,x,s,Value::Text(1,1),(Value::Bool(true),s));
        binary_example(regs,g,x,s,Value::Text(1,1),(Value::Bool(true),s));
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
    let ghost x = Ctx { l, cap: Seq::empty(), child_at: Map::empty(), table_widths: Map::empty() };
    let ghost g = Scope { locals: seq![(name, 0usize), (suffix, 1usize)], vararg: None, fixed: 0,
        flags: 0 };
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
        use super::super::super::capture;
        capture::refresh_published(capture::open_slots(s.log),s.locals);
        assert(reply_store(s,h)==s);
        assert(concat_result(x, vs, s) == Some((Value::Text(1, 4), s)));
        assert(binary_effect(x, ".."@, v, Value::Text(0, 1), s) == Some((Value::Text(1, 4), s)));
        assert(combine(".."@, v, b, g, x, s) == Some((Value::Text(1, 4), s)));
        binary_example(expr,g,x,s,v,(Value::Text(1,4),s));
    }
}
}
