# Step 1 literal encoding (Claude). A15
PARAMS = {"lo": 1}
lo = param("lo")
i, n, r = var("i"), var("n"), var("r")
PROBLEM = minimum(n, integers(lo + 1, None), n, exists(r, integers(0, None), total(i, integers(1, n), i ** 2) == r * r))
