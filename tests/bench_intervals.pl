/*  bench_intervals.pl - time characters 1..N: one call per position
    against NAME__charsN from plop2 intervals.

    swipl tests/bench_intervals.pl     (after swipl build.pl)
*/
:- initialization(main, main).

relation(_).

cases([greet-100-91, greet-400-391, greet-400-3, guarded-400-391, guarded-400-3]).
loop_cases([backwards-400-391, shout-400-391]).

main :-
    cases(Cs), loop_cases(Ls),
    forall(member(C, Cs), run_case(C, [])),
    forall(member(C, Ls), run_case(C, ['--loops'])).

run_case(Name-N-L, Flags) :-
    format(atom(Out), "build/bench_~w_~d.pl", [Name, N]),
    format(atom(Key), "~w/2", [Name]),
    atom_number(NA, N),
    append([intervals, 'examples/greet.pl', Key, NA|Flags], ['-o', Out], Args),
    process_create('./build/plop2', Args, [stdout(null), stderr(null), process(Pid)]),
    process_wait(Pid, _),
    format(atom(Mod), "bench_~w_~d", [Name, N]),
    Mod:use_module(library(lists)),
    load_files(Out, [module(Mod)]),
    numlist(1, L, Is), maplist(letter, Is, In), numlist(1, N, Ks),
    maplist(pred_name(Name), Ks, Ps),
    maplist(call_r(Mod, In), Ps, Want),
    format(atom(CN), "~w__chars~d", [Name, N]),
    call(Mod:CN, In, Got),
    ( Got == Want -> Same = same ; Same = 'DIFFERENT' ),
    time_ms(maplist(call_r(Mod, In), Ps, _), T1),
    time_ms(call(Mod:CN, In, _), T2),
    R is T1 / max(T2, 0.0001),
    format("~w~w  N=~d input=~d  one call per position ~3f ms  intervals ~3f ms  ~1fx  ~w~n",
           [Name, Flags, N, L, T1, T2, R, Same]).

letter(I, C) :- C0 is 0'a + (I * 7) mod 26, char_code(C, C0).
pred_name(Name, K, P) :- format(atom(P), "~w__char~d__r", [Name, K]).
call_r(M, In, P, R) :- call(M:P, In, R).
time_ms(G, T) :-
    statistics(cputime, T0),
    forall(between(1, 20, _), once(G)),
    statistics(cputime, T1),
    T is (T1 - T0) / 20 * 1000.
