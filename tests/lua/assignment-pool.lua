-- Inline indices include 255. The next distinct key spills to a
-- temporary. The same spelling can be inline in a sibling prototype.
local function pool(n, reused)
    local constants = {}
    for i = 1, n do constants[i] = "'field"..i.."'" end
    if reused then constants[1] = "'value'" end
    return "local t={"..table.concat(constants,",").."}; "
end
local function test(n, reused, assignment)
    local function make_body(fields)
        return "function() "..fields..assignment.." = change() end"
    end
    -- Use the same line and source label for distinct bodies.
    local src = "local function factory() local a,b={},{}; local _ENV=a; "..
        "local function change() _ENV=b; return 42 end; return "..
        make_body(pool(n,reused))..", "..make_body(pool(260,true))..", a,b end; return factory"
    local chunk = assert(load(src, "=fields"))
    for _, f in ipairs({chunk, assert(load(string.dump(chunk))), assert(load(string.dump(chunk,true)))}) do
        local factory = f()
        for i = 1, 2 do
            local first, _, old, new = factory()
            first()
            if n > 255 and not reused then
                assert(old.value == 42 and new.value == nil)
            else
                assert(old.value == nil and new.value == 42)
            end
            local _, second, left, right = factory()
            second()
            assert(left.value == nil and right.value == 42)
        end
    end
end
for _, assignment in ipairs({"value", "global value", "_ENV.value"}) do
    test(255, false, assignment)
    test(256, false, assignment)
    test(260, true, assignment)
end
