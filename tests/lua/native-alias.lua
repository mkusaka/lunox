local base = {verify=assert, open=load, fetch=require, pack=table.pack}
local module = {basic=string.dump, as_text=tostring, co=coroutine.create}
local args = base.pack(base.verify("ok", nil, false, 4))
assert(args.n == 4 and args[1] == "ok" and args[2] == nil and args[3] == false and args[4] == 4)
local marker = {}
local ok, err = pcall(base.verify, false, marker)
assert(not ok and err == marker and not pcall(base.verify))
local function add(s, n) return s + n end
local loaded = base.verify(base.open(module.basic(add), "=alias", "b"))
assert(loaded("3", 7) == 10)
assert(base.fetch("string") == string and module.as_text(11) == "11")
local co = module.co(loaded)
local ran, value = coroutine.resume(co, "5", 7)
assert(ran and value == 12)
assert(not pcall(base.open, {}))
