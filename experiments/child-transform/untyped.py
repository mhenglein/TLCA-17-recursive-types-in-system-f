"""Check the erased βη comparison by evaluating with closures, without
the named normalizer, its substitution code, or its alpha comparison.
The two type constructors stay visible. See the normal-form argument.
"""

LIMIT = 100_000
visits = 0


def tick():
    global visits
    visits += 1
    if visits > LIMIT:
        raise TimeoutError


def evaluate(term, env):
    tick()
    tag = term[0]
    if tag in ("v", "T"):
        return env.get(term, ("free", term))
    if tag in ("app", "at"):
        f = evaluate(term[1], env)
        arg = evaluate(term[2], env)
        return f(arg) if callable(f) else ("apply", f, arg)
    if tag == "arr":
        return ("apply", ("apply", ("constant", "arr"), evaluate(term[1], env)),
                evaluate(term[2], env))
    if tag in ("lam", "gen", "all"):
        key = ("v" if tag == "lam" else "T", term[1])

        def closure(x):
            return evaluate(term[-1], env | {key: x})

        return ("apply", ("constant", "all"), closure) if tag == "all" else closure
    raise ValueError(f"unexpected syntax {tag}")


def contains(t, var):
    if t[0] == "bind":
        return contains(t[2], var)
    if t[0] == "apply":
        return contains(t[1], var) or contains(t[2], var)
    return t == var


def quote(value, level):
    """Reify using levels. Different nested binders have distinct levels."""
    tick()
    if callable(value):
        var = ("ref", level)
        body = quote(value(var), level + 1)
        if body[0] == "apply" and body[2] == var and not contains(body[1], var):
            return body[1]
        return ("bind", level, body)
    if value[0] == "apply":
        return ("apply", quote(value[1], level), quote(value[2], level))
    return value


def indices(t, scope):
    # Eta removal can change depth, so turn levels into indices only now.
    if t[0] == "bind":
        return ("bind", indices(t[2], (t[1],) + scope))
    if t[0] == "apply":
        return ("apply", indices(t[1], scope), indices(t[2], scope))
    if t[0] == "ref":
        return ("index", scope.index(t[1]))
    return t


def normal(term):
    return indices(quote(evaluate(term, {}), 0), ())
