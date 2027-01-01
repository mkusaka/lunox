local t = {}
for i = 1, 256 do t[i] = i end
local key, value = next(t, 127)
print(key, value, #t, rawlen(t))
t[127], t[256] = nil, nil
local sum, count = 0, 0
for k, v in pairs(t) do sum, count = sum + v, count + 1 end
print(sum, count, t[128])
