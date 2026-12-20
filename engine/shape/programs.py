"""Executable starting knowledge. Only the VM may interrogate a residual.
A generated split policy is a list-valued B program, as is its generator.
"""
from openlab.machine import VM
from openlab.seed import q, bind
from psolve import base_objects as B

HALF = ['list','cut',['//','$length',2]]
STRIDE = ['list','stride','$d']
# Always retain the strong supplied partition strategy as a first try.
DIRECT = ['if',['<',0,'$d'],STRIDE,HALF]


def frontier():
    """Propose the first change in a signal. No monotonicity assumption in the kernel."""
    lo, hi = ['at','$acc',0], ['at','$acc',1]
    step = bind('$mid',['//',['+',lo,hi],2],
                ['if',['=',['request','$mid'],'$initial'],
                 ['list','$mid',hi],['list',lo,'$mid']])
    return bind('$initial',['request',0],
                ['at',['while',['list',0,['-','$length',1]],
                       ['<',['+',lo,1],hi],step],1])


def recurrence():
    return bind('$initial',['request',0],
                ['while',1,['if',['<','$acc',128],
                            ['if',['=',['request','$acc'],'$initial'],0,1],0],
                 ['+','$acc',1]])


def pair_recurrence():
    """Challenge a possible repeat by comparing its continuation as well."""
    same = ['=', ['request','$acc'], '$initial']
    pair = ['=', ['request',['+','$acc',1]], '$next']
    advance = ['if',same,['if',pair,0,1],1]
    return bind('$initial',['request',0],bind('$next',['request',1],
                ['while',1,['if',['<','$acc',128],advance,0],['+','$acc',1]]))


# The VM combines observations with operations. All are conjectures.
IDEAS = [HALF, ['list','stride',2], STRIDE, ['list','cut',frontier()],
         ['list','stride',recurrence()], ['list','stride',pair_recurrence()],
         ['list','stride',['//','$d','$step']],
         ['list','stride',['//','$d','$slope']]]
# Build conditional programs addressing the outstanding obstruction. The
# generator can be rewritten to insert a different proposal prefix for any
# observation. $tail is an accumulated partial solution, not an answer.
SEED = ['map','$ideas',['list','if',['list','=',q('$op'),'$problem'],'$it','$tail']]

# Splice a new branch into the generator's source. Generalise an operation
# across residuals by selecting on the *presence* of an integer modulus.
REWRITE = ['subst','$self',q('$ideas'),
           ['list','if',['list','=',q('$periodic'),'$class'],
            ['list','cat',['list','quote',['list','$action']],q('$ideas')],q('$ideas')]]


def execute(source, env, m):
    arena = B.Arena(m)
    return VM(m, 32000).run(arena.value(arena.datum(source)), env)


def proposals(source, problem, tail, m):
    return execute(source, {'$problem':problem, '$tail':tail, '$ideas':IDEAS,
                            '$periodic':int(problem in ('mod','floordiv'))}, m)


def rewrite(source, problem, action, m):
    return execute(REWRITE, {'$self':source, '$class':int(problem in ('mod','floordiv')),
                             '$action':action}, m)
