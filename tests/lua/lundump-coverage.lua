local function inspect(chunk)
    local _, message = load(chunk, "=undump", "b")
    print(message)
end

local chunk = string.dump(assert(load("return 'marker'")), true)
local function replace(position, bytes)
    return chunk:sub(1, position - 1) .. bytes .. chunk:sub(position + #bytes)
end

-- Format byte, then the value probes for int, instruction and Lua integer.
for _, position in ipairs {6, 14, 19, 24} do
    inspect(replace(position, string.char(chunk:byte(position) ~ 1)))
end
local upvalues = 41 -- after the standard Lua 5.5.1 header
inspect(chunk:sub(1, upvalues - 1))
inspect(replace(upvalues, string.char(chunk:byte(upvalues) + 1)))
inspect(chunk:sub(1, upvalues) .. ("\255"):rep(9) .. "\127")

-- Walk to the first constant, avoiding any dependency on how many
-- instructions the compiler emits for the string return.
local pos = upvalues + 1
local function varint()
    local value = 0
    repeat
        local byte = chunk:byte(pos)
        pos = pos + 1
        value = (value << 7) | (byte & 127)
        if byte < 128 then return value end
    until false
end
varint() -- first and last line
varint()
pos = pos + 3 -- nparams, flags, maxstack
local instructions = varint()
pos = ((pos - 1 + 3) & ~3) + 1 + 4 * instructions
assert(varint() == 1)
assert(chunk:sub(pos + 2, pos + 7) == "marker")
inspect(chunk:sub(1, pos - 1))
inspect(replace(pos, "\255"))
inspect(replace(pos + 1, "\0\1")) -- missing string backreference
inspect(replace(pos + 1, "\0\0")) -- null is not a constant string

-- A reader can run GC while the loader has partially populated a proto.
collectgarbage("generational")
local source = ("return function() return '%s', '%s' end, '%s', '%s'")
    :format(("q"):rep(80), ("x"):rep(70), ("q"):rep(80), ("y"):rep(9))
for i = 1, 9 do source = source .. (", 'loader-string-%d'"):format(i) end
local binary = string.dump(assert(load(source, "=" .. ("reader"):rep(9))))
local index = 0
local parsed = assert(load(function()
    collectgarbage("collect")
    index = index + 1
    if index <= #binary then return binary:sub(index, index) end
end, "=reader", "b"))
local child, long, short = parsed()
local repeated, other = child()
print(#long, short, repeated == long, #other)

-- Also collect between complete fields: the loader can then allocate a
-- new child while its table of saved strings is already black.
for split = 1, #binary - 1 do
    local part = 0
    local decoded = assert(load(function()
        part = part + 1
        if part == 1 then return binary:sub(1, split) end
        if part == 2 then
            collectgarbage("collect")
            return binary:sub(split + 1)
        end
    end, "=split", "b"))
    local inner, _, value = decoded()
    assert(#inner() == 80 and value == short)
end
