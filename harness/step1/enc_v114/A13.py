# Step 1 literal encoding (Claude). A13
PARAMS = {"n": 5}
n = param("n")
f, x = var("f"), var("x")
PROBLEM = count(f, functions(integers(1, n), integers(1, n)), forall(x, integers(1, n), f[f[x]] == x))
