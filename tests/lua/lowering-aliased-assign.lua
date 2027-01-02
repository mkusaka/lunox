local a, b = 1, 2
local token = {}
local function raise()
    b = 66
    error(token)
end
local sink = setmetatable({}, {__newindex = function(_, k, v)
    print("setter", b, k, v)
    b = b + 1
    error(token)
end})

local function run(mode)
    local x, y = a, b
    if mode == "single" then
        a = 42
        x = b
        print(mode, x, a, b, y)
    elseif mode == "swap" then
        a, b = 20, 30
        print(mode, a, b)
    elseif mode == "conflict" then
        local old, new = {}, {}
        b = old
        a.key, a = 7, new
        print("same name", old.key, new.key, a == b)
        b = old
        a.other, b = 8, new
        print("different names", old.other, new.other, a == b)
    elseif mode == "rhs" then
        a, b = 0, raise()
    elseif mode == "setter" then
        a, sink.key, b = 70, 9, 80
    end
end

debug.upvaluejoin(run, 1, run, 2)
assert(debug.upvalueid(run, 1) == debug.upvalueid(run, 2))
run("single")
run("swap")
run("conflict")
for _, mode in ipairs {"rhs", "setter"} do
    local ok, err = pcall(run, mode)
    print(mode, ok, err == token, b)
end
