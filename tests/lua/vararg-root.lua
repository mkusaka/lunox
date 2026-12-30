-- Remove the only original reference after the first argument is read.
local function change()
    assert(debug.setlocal(2, -1, {tag=42}))
end
local function drop()
    assert(debug.setlocal(2, -1, nil))
    collectgarbage()
    return {tag=99}
end
local function check(a,b)
    collectgarbage()
    assert(a.tag==42 and b.tag==99 and a~=b)
end
local function pass(...)
    change()
    check(..., drop())
end
pass(false)
