# Step 1 literal encoding (Claude). A07
PARAMS = {"n": 30}
n = param("n")
S, a, b = var("S"), var("a"), var("b")
PROBLEM = maximum(S, subsets(integers(1, n)), card(S), forall(a, S, forall(b, S, (a == b) | (b % a != 0))))
