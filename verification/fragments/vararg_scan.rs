//! Lexical capabilities of a named rest parameter in the shared scanner.
use super::*;
use super::closure_lowering::kernels::child_vararg_flags;

#[path = "../../src/kernels/vararg_scan.rs"]
pub(super) mod kernels;

verus! {

pub(crate) open spec fn named(name:Seq<char>,e:Expr) -> bool {
    e is Var && e->Var_0@==name
}

pub(crate) open spec fn mentions(name:Seq<char>,names:Seq<String>) -> bool {
    exists |i:int| 0<=i<names.len() && (#[trigger] names[i])@==name
}

// The sole use of the receiver itself is the raw index operation. In a
// write target only its key and base expressions are read; an immediate
// occurrence as the base would expose the private table to a write.
pub(crate) open spec fn confined_expr(name:Seq<char>,e:Expr) -> bool
    decreases e,
{
    match e {
        Expr::Var(local) => local@!=name,
        Expr::Index(base,key) => (named(name,*base) || confined_expr(name,*base)) && confined_expr(name,*key),
        Expr::Paren(inner) | Expr::Unary(_,inner) => confined_expr(name,*inner),
        Expr::Binary(_,a,b,_) => confined_expr(name,*a) && confined_expr(name,*b),
        Expr::Table(items) => forall |i:int| 0<=i<items.len() ==>
            !optional_escape(name,(#[trigger] items@[i]).0) && confined_expr(name,items@[i].1),
        Expr::Chain(first,steps) => confined_expr(name,*first)
            && forall |i:int| 0<=i<steps.len() ==> confined_expr(name,(#[trigger] steps@[i]).1),
        Expr::Concat(values) => forall |i:int| 0<=i<values.len() ==> confined_expr(name,#[trigger] values@[i]),
        Expr::Function(_,_,_,lines) => !mentions(name,lines.captures@),
        Expr::Call(f,args,_) => confined_expr(name,*f)
            && forall |i:int| 0<=i<args.len() ==> confined_expr(name,#[trigger] args@[i]),
        Expr::Method(f,_,args,_) => confined_expr(name,*f)
            && forall |i:int| 0<=i<args.len() ==> confined_expr(name,#[trigger] args@[i]),
        _ => true,
    }
}

pub(crate) open spec fn optional_escape(name:Seq<char>,e:Option<Expr>) -> bool
    decreases e,
{
    match e { Some(inner)=>!confined_expr(name,inner),None=>false }
}

pub(crate) open spec fn optional_confined(name:Seq<char>,e:Option<Expr>) -> bool { !optional_escape(name,e) }

pub(crate) open spec fn confined_target(name:Seq<char>,e:Expr) -> bool {
    match e {
        Expr::Var(local) => local@!=name,
        Expr::Index(base,key) => confined_expr(name,*base) && confined_expr(name,*key),
        _ => false,
    }
}

pub(crate) open spec fn shadows(name:Seq<char>,st:Stmt) -> bool {
    match st {
        Stmt::Local(names,_) | Stmt::CloseLocal(names,_,_) => mentions(name,names@),
        Stmt::LocalFunction(local,_) => local@==name,
        _ => false,
    }
}

pub(crate) open spec fn shadowed(name:Seq<char>,body:Block,at:int) -> bool {
    exists |i:int| 0<=i<at && shadows(name,#[trigger] body@[i])
}

pub(crate) open spec fn confined_block(name:Seq<char>,body:Block,test:Option<Expr>) -> bool
    decreases body,
{
    &&& forall |i:int| 0<=i<body.len() && !shadowed(name,body,i) ==> confined_stmt(name,#[trigger] body@[i])
    &&& shadowed(name,body,body.len() as int) || optional_confined(name,test)
}

pub(crate) open spec fn confined_stmt(name:Seq<char>,st:Stmt) -> bool
    decreases st,
{
    match st {
        Stmt::Local(_,values) => forall |i:int| 0<=i<values.len() ==> confined_expr(name,#[trigger] values@[i]),
        Stmt::CloseLocal(_,values,_) => forall |i:int| 0<=i<values.len() ==> confined_expr(name,#[trigger] values@[i]),
        Stmt::Return(values) => forall |i:int| 0<=i<values.len() ==> confined_expr(name,#[trigger] values@[i]),
        Stmt::LocalFunction(local,rhs) => local@==name || confined_expr(name,rhs),
        Stmt::Global(_,values) => name!="_ENV"@
            && forall |i:int| 0<=i<values.len() ==> confined_expr(name,#[trigger] values@[i]),
        Stmt::Assign(targets,values) => {
            &&& forall |i:int| 0<=i<targets.len() ==> confined_target(name,#[trigger] targets@[i])
            &&& forall |i:int| 0<=i<values.len() ==> confined_expr(name,#[trigger] values@[i])
        },
        Stmt::Call(e) => confined_expr(name,e),
        Stmt::Do(body) => confined_block(name,body,None),
        Stmt::If(branches,other) => {
            &&& forall |i:int| 0<=i<branches.len() ==> confined_expr(name,(#[trigger] branches@[i]).0)
                && confined_block(name,branches@[i].1,None)
            &&& confined_block(name,other,None)
        },
        Stmt::While(e,body) => confined_expr(name,e) && confined_block(name,body,None),
        Stmt::Repeat(body,e) => confined_block(name,body,Some(e)),
        Stmt::For(local,first,last,step,body) => confined_expr(name,first) && confined_expr(name,last)
            && confined_expr(name,*step) && (local@==name || confined_block(name,body,None)),
        Stmt::ForIn(names,values,body) => {
            &&& forall |i:int| 0<=i<values.len() ==> confined_expr(name,#[trigger] values@[i])
            &&& mentions(name,names@) || confined_block(name,body,None)
        },
        _ => true,
    }
}

pub(super) proof fn confined_table_fields(name:Seq<char>,e:Expr)
    requires e is Table, confined_expr(name,e),
    ensures forall |i:int| 0<=i<e->Table_0.len() ==> ({let f=#[trigger] e->Table_0@[i];
        confined_expr(name,f.1) && (f.0.is_some() ==> confined_expr(name,f.0.unwrap()))
    }),
{
    reveal(confined_expr);
    reveal(optional_escape);
    if let Expr::Table(fs)=e {
        assert forall |i:int| 0<=i<fs.len() implies ({let f=#[trigger] fs@[i];
            confined_expr(name,f.1) && (f.0.is_some() ==> confined_expr(name,f.0.unwrap()))
        }) by {
            assert(!optional_escape(name,fs@[i].0));
        }
    }
}

pub(super) proof fn confined_call_args(name:Seq<char>,e:Expr)
    requires e is Call, confined_expr(name,e),
    ensures confined_expr(name,*e->Call_0),
        forall |i:int| 0<=i<e->Call_1.len() ==> confined_expr(name,#[trigger] e->Call_1@[i]),
{
    reveal(confined_expr);
    if let Expr::Call(f,args,line)=e {
        assert forall |i:int| 0<=i<args.len() implies confined_expr(name,#[trigger] args@[i]) by {
            assert(args@[i]==Expr::Call(f,args,line)->Call_1@[i]);
        }
    }
}

pub(super) proof fn confined_method_args(name:Seq<char>,e:Expr)
    requires e is Method, confined_expr(name,e),
    ensures confined_expr(name,*e->Method_0),
        forall |i:int| 0<=i<e->Method_2.len() ==> confined_expr(name,#[trigger] e->Method_2@[i]),
{
    reveal(confined_expr);
    if let Expr::Method(f,key,args,line)=e {
        assert forall |i:int| 0<=i<args.len() implies confined_expr(name,#[trigger] args@[i]) by {
            assert(args@[i]==Expr::Method(f,key,args,line)->Method_2@[i]);
        }
    }
}

pub(super) proof fn confined_if_arms(name:Seq<char>,bs:Vec<(Expr,Block)>,other:Block)
    requires confined_stmt(name,Stmt::If(bs,other)),
    ensures confined_block(name,other,None), forall |i:int| 0<=i<bs.len() ==>
        confined_expr(name,(#[trigger] bs@[i]).0) && confined_block(name,bs@[i].1,None),
{
    reveal(confined_stmt);
    assert forall |i:int| 0<=i<bs.len() implies
        confined_expr(name,(#[trigger] bs@[i]).0) && confined_block(name,bs@[i].1,None) by {
        assert(bs@[i]==Stmt::If(bs,other)->If_0@[i]);
    }
}

pub(super) proof fn confined_do_body(name:Seq<char>,b:Block)
    requires confined_stmt(name,Stmt::Do(b)),
    ensures confined_block(name,b,None),
{ reveal(confined_stmt); }

pub(super) proof fn confined_call_stmt(name:Seq<char>,e:Expr)
    requires confined_stmt(name,Stmt::Call(e)),
    ensures confined_expr(name,e),
{ reveal(confined_stmt); }

pub(super) proof fn confined_value_list(name:Seq<char>,st:Stmt,es:Vec<Expr>)
    requires st==Stmt::Return(es) || st is Local && st->Local_1==es, confined_stmt(name,st),
    ensures forall |i:int| 0<=i<es.len() ==> confined_expr(name,#[trigger] es@[i]),
{
    reveal(confined_stmt);
    match st {
        Stmt::Local(names,args) => {
            assert forall |i:int| 0<=i<es.len() implies confined_expr(name,#[trigger] es@[i]) by {
                assert(es@[i]==Stmt::Local(names,args)->Local_1@[i]);
            }
        },
        Stmt::Return(args) => {
            assert forall |i:int| 0<=i<es.len() implies confined_expr(name,#[trigger] es@[i]) by {
                assert(es@[i]==Stmt::Return(args)->Return_0@[i]);
            }
        },
        _=>{},
    }
}

pub(crate) open spec fn child_vararg_choice(name:Option<Seq<char>>,indexed:Option<Seq<char>>,flags:u8,body:Block) -> bool {
    match name {
        None => indexed.is_none() && flags==0,
        Some(n) => if n.len()==0 { indexed.is_none() && flags==1 }
            else if indexed.is_some() {indexed==Some(n) && flags==1 && confined_block(n,body,None)}
            else { flags==2 },
    }
}

proof fn shadowed_after(name:Seq<char>,body:Block,shadow:int,at:int)
    requires 0<=shadow<at<=body.len(), shadows(name,body@[shadow]),
    ensures shadowed(name,body,at),
{
}

pub(super) proof fn hidden_after_shadow(name:Seq<char>,body:Block,shadow:int,test:Option<Expr>)
    requires 0<=shadow<body.len(), shadows(name,body@[shadow]),
        forall |i:int| 0<=i<=shadow ==> confined_stmt(name,#[trigger] body@[i]),
    ensures confined_block(name,body,test),
{
    shadowed_after(name,body,shadow,body.len() as int);
    assert forall |i:int| 0<=i<body.len() && !shadowed(name,body,i) implies confined_stmt(name,#[trigger] body@[i]) by {
        if i>shadow { shadowed_after(name,body,shadow,i); }
    }
}

} // verus!
