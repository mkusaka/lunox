-- Test identity consistency without assuming a particular address.
for _,v in ipairs{{}, function() end, assert, coroutine.create(function() end),
                  (coroutine.running())} do
    local mt=debug.getmetatable(v)
    local address=string.format("%p",v)
    local function check(kind)
        local expected=kind..": "..address
        assert(tostring(v)==expected)
        assert(string.format("%s",v)==expected)
        assert(string.format("%p",v)==address)
    end
    check(type(v))
    for _,name in ipairs{"special","",123,"a\0b","a\255b"} do
        debug.setmetatable(v,{__name=name})
        check(type(name)=="string" and name:match("^[^%z]*") or type(v))
    end
    debug.setmetatable(v,mt)
end
local named=setmetatable({}, {__name="ignored",__tostring=function() return "a\0b" end})
assert(tostring(named)=="a\0b" and string.format("%s",named)=="a\0b")
