# Step 1 literal encoding (Claude). A09
PARAMS = {"s": 20, "m": 9}
m, s = param("m"), param("s")
t = var("t")
PROBLEM = count(t, tuples(integers(1, None), integers(1, None), integers(1, None)), (t[0] + t[1] + t[2] == s) & (t[0] <= m) & (t[1] <= m) & (t[2] <= m))
