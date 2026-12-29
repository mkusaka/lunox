local t = {}
for i = 1, 10 do
    if i % 2 == 0 then t[i] = i ^ 2 end
end
return t
