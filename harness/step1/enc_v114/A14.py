# Step 1 literal encoding (Claude). A14
PARAMS = {"n": 10, "k": 3}
k, n = param("k"), param("n")
c, i = var("c"), var("i")
PROBLEM = count(c, colourings(integers(1, n), k), forall(i, integers(1, n - 1), c[i] != c[i + 1]) & (c[n] != c[1]))
