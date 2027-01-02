-- The error names the global even in a stripped dump.
local function redeclare(source, name)
    local text = assert(load(source, "=globals"))
    for f, where in pairs{
        [text] = "globals:2: ",
        [load(string.dump(text))] = "globals:2: ",
        [load(string.dump(text, true))] = "?:?: ",
    } do
        local ok, message = pcall(f)
        assert(not ok and message == where .. "global '" .. name .. "' already defined", message)
    end
end
redeclare("\nglobal print = 10", "print")
redeclare("local _ENV = {AA = false}\nglobal AA = 10", "AA")
redeclare("local _ENV = {alpha = 1, beta = 1}\nglobal beta = 10", "beta")
local long = ("g"):rep(60)
redeclare("local _ENV = {" .. long .. " = 1}\nglobal " .. long .. " = 2", long)
