"""Supplied starting scientist, as executable list data. No evaluation here."""


def q(x):
    return ['quote',x]


def request(verb, *args):
    return ['request',['list',verb,*args]]


def bind(name, value, expr):
    return ['let',name,value,expr]


def seq(*effects):
    *head, last = effects
    for effect in reversed(head):
        last = bind('$ignore',effect,last)
    return last


def products():
    # Form products of the current bank with each base coordinate.
    return ['flat',['map','$base',bind('$a','$it',
            ['map','$bank',['list','*','$a','$it']])]]


def seed():
    # The learner can read and replace the entire expression, including the
    # code below which manufactures and nominates another learner.
    n = q('$n')
    plan = ['range',1,15]
    generator = ['list']
    ideas = ['cat',['list',n],'$memory',
             ['flat',['map','$constants',bind('$k','$it',
                       ['map',q(['//','%','*','+','-']),['list','$it',n,'$k']])]]]
    # Compose previously useful abstractions with unknown arguments. The
    # output expressions can themselves be quoted into future generations.
    # Assemble source which generates its own measurements on future tasks.
    # The transform can be a program, including one composed by an earlier agent.
    lift = ['list','map',q('$ideas'),['list','subst',['list','quote','$z'],
            ['list','quote',n],q('$it')]]
    child = ['subst','$self','$gen',['list','cat',lift,'$gen']]
    shorter = ['subst','$self','$plan',
               ['list','range',1,['+',9,['len','$hit']]]]
    nominate = seq(request('spawn',child),request('spawn',shorter),1)
    expand = ['cat',['list',1],products()]
    # A falsifying experiment creates another constraint. Recompute
    # measurements at the offending site before constructing another bank.
    # Keep the same question open until no new witness arrives.
    failures = request('witnesses')
    attempt = ['list',['len',failures],request('fit','$next','$z')]
    retry = ['while',attempt,
             ['<',['at','$acc',0],['len',failures]],
             seq(request('probe',['at',['at',failures,-1],0]),attempt)]
    step = bind('$bank','$acc',bind('$next',expand,
           bind('$hit',['at',retry,1],['if','$hit',nominate,'$next'])))
    search = bind('$base',['list',n,'$z'],
             ['fold',['range',0,4],['list',1],
              ['if',['islist','$acc'],step,'$acc']])
    search = ['fold',['cat',['run','$gen',0],'$ideas'],0,
              ['if','$acc',1,bind('$z','$it',['=',search,1])]]
    return bind('$plan',q(plan),bind('$gen',q(generator),
           seq(['map',['run','$plan',0],request('probe','$it')],
               ['if',['fold','$book',0,['if','$acc',1,request('test','$it')]],
                1,bind('$ideas',ideas,search)])))


def plain():
    # Conventional one-variable interpolation with the same fitting instrument.
    return seq(['map',['range',1,15],request('probe','$it')],
               request('fit',['fold',['range',1,10],['list',1],
                        ['cat','$acc',['list',['list','*',q('$n'),['at','$acc',-1]]]]]))
