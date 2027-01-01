local function diagnostic(source)
    local _, message = load(source, "=parser")
    print(message)
end

diagnostic([[local x <const> = {}; return function() x = {} end]])
diagnostic([[goto done; global *; ::done:: return 1]])
local name = string.rep("long", 11)
diagnostic(("local %s <const> = {}; %s = nil"):format(name, name))
diagnostic("global _ENV, " .. name .. "; return " .. name)
diagnostic("global allowed; return " .. name)
diagnostic(("global <const> %s; %s = nil"):format(name, name))
diagnostic(("goto %s; local %s; ::%s:: return 1"):format(name, name, name))
diagnostic("goto " .. name)
diagnostic(("::%s:: ::%s:: return"):format(name, name))
diagnostic("local x <" .. name .. ">")

-- The nested collective declaration wins without hiding the named one.
local _ENV = setmetatable({}, {__index = _ENV})
global print, assert
global *
global function identity(x) return x end
do
    local n = 42
    global *
    print(identity(n))
end

local function jump(skip, leave)
    do
        if leave then goto second end
        if skip then goto first end
        local value = 42
        local function capture() return value end
        if capture() == 42 then goto second end
        ::first::
    end
    do return "first" end
    ::second::
    return "second"
end
print(jump(true), jump(false))

local t, k = {}, 1
local old = t
t[k], t, k = 42, {}, 2
print(old[1], k)
local function assign()
    local u = {}
    u[k], k = 43, 3
    return u[2]
end
print(assign(), k)
