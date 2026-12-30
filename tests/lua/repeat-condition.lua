local function root()
   local funcs,n={},0
   repeat
      local x = n
      n = n + 1
   until (function(f) funcs[n] = f; return n == 3 end)(function() return x end)
   return funcs[1](), funcs[2](), funcs[3]()
end
print(root())
print(assert(load(string.dump(root)))())
