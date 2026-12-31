-- A jump to a jump goes straight to the final target. A line hook would
-- otherwise see the end of the loop body on the way.
local text = assert(load("local i=0\nwhile i<2 do\n i=i+1\n if i==2 then\n  goto c\n end\n x=i\n ::c::\nend\n"))
for _, f in ipairs{text, assert(load(string.dump(text)))} do
    local lines = {}
    local function hook(_, line) lines[#lines + 1] = line end
    debug.sethook(hook, "l") f() debug.sethook()
    -- The source evaluator does not visit the label itself.
    local actual = table.concat(lines, ","):gsub(",8", "")
    assert(actual == "1,2,3,4,7,2,3,4,5,2,9", actual)
end
