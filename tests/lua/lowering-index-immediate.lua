local params = {"x", "sink"}
for i = 1, 198 do params[#params + 1] = "p" .. i end
local prefix = "return function(" .. table.concat(params, ",") .. ")"
local args = ("false,"):rep(53)

local function sink(...)
    assert(select("#", ...) == 54)
    return select(54, ...)
end

local cases = {
    {"<", true}, {"<=", true}, {">", false},
    {">=", false}, {"==", false}, {"~=", true},
}
for _, case in ipairs(cases) do
    for _, number in ipairs{"3", "(3.0)", "(1+2)"} do
        local source = prefix .. " return sink(" .. args .. "x[1]\n"
            .. case[1] .. "\n" .. number .. ") end"
        local f = assert(load(source, "=index-immediate", "t"))()
        assert(f({2}, sink) == case[2])
        for _, strip in ipairs{false, true} do
            local chunk = assert(load(string.dump(f, strip), "=index-immediate", "b"))
            assert(chunk({2}, sink) == case[2])
        end
    end
end

local names = {}
for i = 1, 260 do names[i] = ('sink("k%d");'):format(i) end
local full_pool = table.concat(names)

local function last_arg(...)
    return select(select("#", ...), ...)
end

local equality = {
    {"==", "(129)", 129, true}, {"~=", "(129)", 129, false},
    {"==", "'short'", "short", true}, {"~=", "'short'", "short", false},
    {"==", "nil", nil, true}, {"~=", "false", false, false},
    {"==", "(true)", true, true}, {"==", "('short')", "short", true},
}
for _, case in ipairs(equality) do
    for _, exhausted in ipairs{false, true} do
        local setup = exhausted and full_pool or ""
        local padding = ("false,"):rep(exhausted and 52 or 53)
        local source = prefix .. " " .. setup .. " return sink(" .. padding
            .. "x[1] " .. case[1] .. " " .. case[2] .. ") end"
        local f = assert(load(source, "=index-pool", "t"))()
        assert(f({case[3]}, last_arg) == case[4])
        for _, strip in ipairs{false, true} do
            local chunk = assert(load(string.dump(f, strip), "=index-pool", "b"))
            assert(chunk({case[3]}, last_arg) == case[4])
        end
    end
end

local numeric_kind
local receiver = setmetatable({}, {
    __lt = function(left, right)
        assert(type(left) == "table" and right == 3)
        numeric_kind = math.type(right)
        return true
    end,
})
local function integer(x) return x[1] < 3 end
local function float(x) return x[1] < (3.0) end
assert(integer{receiver} and numeric_kind == "integer")
assert(float{receiver} and numeric_kind == "float")
