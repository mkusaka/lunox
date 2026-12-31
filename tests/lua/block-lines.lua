-- Jumps out of a block belong to its last line and the implicit return
-- to the last token, in loaded text and in a reloaded dump.
local function trace(source, expected)
    local text = assert(load(source, "=lines"))
    for _, f in ipairs{text, assert(load(string.dump(text)))} do
        local lines = {}
        local function hook(_, line) lines[#lines + 1] = line end
        debug.sethook(hook, "l") f() debug.sethook()
        local actual = table.concat(lines, ",")
        assert(actual == expected, source .. actual)
    end
end
trace("if\nmath.sin(1)\nthen\n  a=1\nelse\n  a=2\nend\n", "2,4,7")
trace("--\nif nil then\n  a=1\nelse\n  a=2\nend\n", "2,5,6")
trace("a=2\nwhile a<=3 do\n  a=a+1\nend\n", "1,2,3,2,3,2,4")
trace("for i=1,2 do\n  a=i\nend\n", "1,2,1,2,1,3")
trace("for _ in pairs{1} do\n  a=1\nend\n\n", "1,2,1,3")
trace("local i=0\nwhile i<2 do\n local a\n f=function() return a end\n i=i+1\nend\n",
    "1,2,3,4,5,2,3,4,5,2,6")
