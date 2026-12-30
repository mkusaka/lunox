local function fails(op, a, b, why)
    local fn = assert(load("local a,b=...;return a"..op.."b"))
    local ok, err = pcall(fn, a, b)
    assert(not ok and err:find(why,1,true), err)
end
for _, op in ipairs{"&","|","~","<<",">>"} do
    fails(op,1.5,false,"bitwise operation on a boolean value")
    fails(op,nil,false,"bitwise operation on a nil value")
    fails(op,1.5,2,"number (local 'a') has no integer representation")
end
