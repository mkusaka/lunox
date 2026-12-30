-- Semantic diagnostics refer to the last consumed token, without lookahead.
local function invalid(source, line, expected)
    local f, err = load(source, "=semantic")
    assert(not f and err == "semantic:" .. line .. ": " .. expected, err)
end

invalid("goto m\n", 1, "no visible label 'm' for <goto> at line 1")
invalid("goto m\nlocal a=[[first\nsecond]]\n", 3, "no visible label 'm' for <goto> at line 1")
invalid("return function()\ngoto z\nend\n", 3, "no visible label 'z' for <goto> at line 2")
invalid("::a::\n::a::\nreturn 1", 2, "label 'a' already defined on line 2")
invalid("::a::\n;::b::\n::a::\n;\nreturn", 4, "label 'a' already defined on line 3")
invalid("::a::\ndo ::a:: end", 2, "label 'a' already defined on line 1")
invalid("::a:: local x\n::a::", 2, "label 'a' already defined on line 1")

local jump = "<goto l> at line 2 jumps into the scope of 'a'"
invalid("function f()\ngoto l\nlocal a\n::l::\nprint(a)\nend\n", 6, jump)
invalid("repeat\ngoto l\nlocal a\n::l::\nuntil true\n", 5, jump)
invalid("do\ngoto l\nlocal a\n::l::\nreturn a\nend\n", 5, jump)
invalid("\ngoto l\nlocal a <const> = 1\n::l::\nreturn a\n", 5, jump)
assert(load("goto a local x ::a:: ; ::b:: ;"))()

invalid("local a <bad>\n=1", 1, "unknown attribute 'bad'")
invalid("local a <close>, b <close> = nil,nil", 1, "multiple to-be-closed variables in local list")
invalid("global a <close>", 1, "global variables cannot be to-be-closed")
invalid("global a\n return b", 2, "variable 'b' not declared")
invalid("global _ENV, x\n return x", 2, "_ENV is global when accessing variable 'x'")
invalid("local a <const> = 2\na\n=1", 2, "attempt to assign to const variable 'a'")
invalid("global <const> a\nfunction a()\nend", 2, "attempt to assign to const variable 'a'")
invalid("for i=1,3 do i\n=2 end", 1, "attempt to assign to const variable 'i'")
