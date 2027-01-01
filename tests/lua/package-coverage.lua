local path = os.tmpname()
assert(assert(io.open(path, "w")):close())
local path_pattern = path:gsub("(%W)", "%%%1")
local function report(f, ...)
    local results = table.pack(pcall(f, ...))
    for i = 1, results.n do
        local result = results[i]
        if type(result) == "string" then
            results[i] = (result:gsub(path_pattern, "<file>"))
        end
    end
    print(table.unpack(results, 1, results.n))
end

print(package.searchpath("part.name", path) == path)
print(package.searchpath("missing.name", "?.lua;?/init.lua"))
print(package.searchpath("missing.name", "?.lua", ""))
local long = string.rep("x", 1024)
local missing, why = package.searchpath("x", long)
print(missing, why == "no file '" .. long .. "'")
local searchers = package.searchers
package.searchers = false
report(require, "coverage-unloaded")
package.searchers = searchers
package.path = false
report(searchers[2], "coverage-unloaded")
package.path = path
local f = assert(io.open(path, "w"))
assert(f:write("local ="))
assert(f:close())
report(require, "coverage-unloaded")
f = assert(io.open(path, "w"))
assert(f:write("return nil"))
assert(f:close())
local value, loader = require("coverage-unloaded")
print(value, loader == path, package.loaded["coverage-unloaded"])

-- Generic Lua does not load native modules, even when a file exists.
package.cpath = path
report(package.loadlib, path, "*")
report(searchers[3], "coverage-a.b")
report(searchers[3], "coverage_plain")
report(searchers[4], "coverage-a.b")
report(searchers[4], "coverage-root")
package.cpath = path .. ".missing"
report(searchers[4], "coverage-a.b")
package.cpath = path
local registry = debug.getregistry()
local clibs = registry._CLIBS or {}
registry._CLIBS = clibs
local anchor = 1
clibs[path] = debug.upvalueid(function() return anchor end, 1)
report(package.loadlib, path, "*")
report(package.loadlib, path, "luaopen_coverage")
report(searchers[3], "coverage-a.b")
report(searchers[4], "coverage-a.b")
clibs[path] = nil
assert(os.remove(path))
