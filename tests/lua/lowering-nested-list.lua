local inner = "{" .. ("1,"):rep(10) .. "[1]=42}"
local outer = "{(" .. inner .. ")}"
local env = { last = function(...) return (select(-1, ...))[1][1] end }
local function result(prefix)
    return assert(load("return last(" .. ("0,"):rep(prefix) .. outer .. ")", "=nested", "t", env))()
end

-- The inner destination, one slot beyond the outer destination, crosses
-- the batch-width boundary. The same record either precedes or follows SETLIST.
print(result(92), result(93))
