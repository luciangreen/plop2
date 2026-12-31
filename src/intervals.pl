/*  intervals.pl - one program per interval of output positions.

    plop2 chars writes one program per output character.  Many neighbouring
    positions have the same program except for the position number: in
    greet("bob", Out), characters 8, 9, 10 ... are all

        plop2_chain(K, [plop2_chain_c([plop2_static("Hello, "), plop2_value(Name)]),
                        plop2_static("!")], R)

    with K = 8, 9, 10.  plop2 intervals groups maximal runs Lo..Hi of such
    positions and writes, for each run, one program whose position number
    is a loop counter running from Lo to Hi:

        p__spanLo_Hi(In..., Rs)        Rs = [R_Lo, ..., R_Hi]
        p__spanLo_Hi__alt(In..., Rs)   one clause per source clause

    Each clause keeps the per-position clause's goals; only its last goal
    changes:

        plop2_chain(K, Parts, R)   ->  plop2_span(Lo, Hi, Parts, Rs)
        plop2_nth_r(K, T, R)       ->  plop2_span_nth(Lo, Hi, T, Rs)
        R = V_K   (a constant)     ->  Rs = [V_Lo, ..., V_Hi]

    plop2_span/4 walks the parts once, so the run costs one pass instead of
    one chain walk per position.  A position that fits no run is a run of
    its own, read through its per-position program.

        p__charsN(In..., Rs)           Rs = [R_1, ..., R_N]

    joins the runs.  R_K is what p__charK__r gives: c(C) or none.

    The proof checker (plop_proof.pl) does not use this module: it turns
    every span clause back into the per-position clause for each K in
    Lo..Hi and requires it to be a variant of that position's checked
    program (docs/proof_rules.md, rule INTERVAL).
*/

iv_name(spec(F/N, J, _), Lo, Hi, Name) :-
    N1 is N - 1,
    if_commit(J =:= N1,
              format(atom(Name), "~w__span~d_~d", [F, Lo, Hi]),
              ( J1 is J + 1, format(atom(Name), "~w__a~d_span~d_~d", [F, J1, Lo, Hi]) )).

chars_name(F/N, J, Nn, Name) :-
    N1 is N - 1,
    if_commit(J =:= N1,
              format(atom(Name), "~w__chars~d", [F, Nn]),
              ( J1 is J + 1, format(atom(Name), "~w__a~d_chars~d", [F, J1, Nn]) )).

%  iv_shape(+J, +K, +Alts, -Shape): the clauses of position K with the
%  position number and the constants taken out: just(span(Ss)) when the
%  last goals can be computed for the whole run in one pass, just(loop(Ts))
%  when the position number can be a loop variable, or nothing.
iv_shape(J, K, Alts, Shape) :-
    if_commit(maplist(iv_clause_shape(J, K), Alts, Ss),
              Shape = just(span(Ss)),
              if_commit(maplist(iv_loop_template(J, K), Alts, Ts),
                        Shape = just(loop(Ts)),
                        Shape = nothing)).

%  The clause with every int(K) replaced by a variable K (id NV).
iv_loop_template(J, K, clause(comp(_, Args), Body, NV), lt(Args1, Body1, NV1)) :-
    J1 is J + 1,
    nth_det(J1, Args, just(var(_, _))),
    Kv = var(NV, 'K'),
    NV1 is NV + 1,
    iv_abstract(K, Kv, comp(p, Args), comp(p, Args1)),
    iv_abstract(K, Kv, Body, Body1).

iv_abstract(K, Kv, T, T1) :-
    if_commit(( T = int(I), I =:= K ), T1 = Kv,
              if_commit(T = comp(F, As),
                        ( maplist(iv_abstract(K, Kv), As, As1), T1 = comp(F, As1) ),
                        T1 = T)).

iv_clause_shape(J, K, clause(comp(_, Args), Body, NV), cs(Args, Prefix, Final, NV)) :-
    J1 is J + 1,
    nth_det(J1, Args, just(R)),
    R = var(RI, _),
    conj_list(Body, Gs),
    split_last(Gs, Prefix, Last),
    iv_final(Last, K, R, Final),
    term_var_ids(comp(p, Prefix), PV),
    if_commit(memberchk(RI, PV), fail, true),
    findall(A, ( nth0(I, Args, A), I =\= J ), Others),
    term_var_ids(comp(p, Others), OV),
    if_commit(memberchk(RI, OV), fail, true).

%  split_last(+Goals, -Prefix, -Last) for a non-empty list.
split_last([G|Gs], Prefix, Last) :-
    split_last_(Gs, G, Prefix, Last).

split_last_([], G, [], G).
split_last_([H|Hs], G, [G|P], Last) :-
    split_last_(Hs, H, P, Last).

iv_final(comp(plop2_chain, [int(K0), Parts, R0]), K, R, chain(Parts)) :-
    K0 =:= K, R0 == R.
iv_final(comp(plop2_nth_r, [int(K0), T, R0]), K, R, nth(T)) :-
    K0 =:= K, R0 == R.
iv_final(comp('=', [R0, V]), _, R, cell) :-
    R0 == R,
    iv_constant(V).

:- relation(iv_final/4).

iv_constant(atom(none)).
iv_constant(comp(c, [atom(_)])).

%  iv_cells(+J, +Alts, -Vs): the constant of each clause (or nothing).
iv_cells(J, Alts, Vs) :-
    maplist(iv_cell(J), Alts, Vs).

iv_cell(J, clause(comp(_, Args), Body, _), V) :-
    J1 is J + 1,
    nth_det(J1, Args, just(R)),
    conj_list(Body, Gs),
    last_of(Gs, Last),
    if_commit(( Last = comp('=', [R0, V0]), R0 == R ), V = just(V0), V = nothing).

%  interval_plan(+ClMap, +Key, +J, +N, -Runs): Runs = [run(Lo, Hi, Shape)],
%  maximal runs of positions with equal shapes, covering 1..N in order.
interval_plan(ClMap, Key, J, N, Loops, Runs) :-
    findall(K-S, ( between(1, N, K), map_find(ClMap, spec(Key, J, K), [], Alts),
                   iv_shape(J, K, Alts, S0), iv_allowed(Loops, S0, S) ), KSs),
    iv_group(KSs, Runs).

%  Loop runs are as fast as one program per position (they save code, not
%  time), so they are made only with --loops.
iv_allowed(Loops, S0, S) :-
    if_commit(( S0 = just(loop(_)), Loops == false ), S = nothing, S = S0).

iv_group([], []).
iv_group([K-S|KSs], [run(K, Hi, S1)|Runs]) :-
    iv_take(KSs, K, S, Hi, Rest),
    %  a loop over one position is just that position's own program
    if_commit(( Hi =:= K, S = just(loop(_)) ), S1 = nothing, S1 = S),
    iv_group(Rest, Runs).

iv_take(KSs, Hi0, S, Hi, Rest) :-
    if_commit(( S = just(_), KSs = [K1-S1|KSs1], K1 =:= Hi0 + 1, S1 == S ),
              iv_take(KSs1, K1, S, Hi, Rest),
              ( Hi = Hi0, Rest = KSs )).

%  interval_clauses(+ClMap, +Key, +J, +N, +Loops, -Clauses, -Steps)
interval_clauses(ClMap, Key, J, N, Loops, Clauses, Steps) :-
    interval_plan(ClMap, Key, J, N, Loops, Runs),
    findall(C, ( member(Run, Runs), run_clause(ClMap, Key, J, Run, C) ), RunCls),
    chars_clause(Key, J, N, Runs, CharsC),
    conc(RunCls, [CharsC], Clauses),
    maplist(run_step(Key, J), Runs, RSteps),
    Key = F/A,
    CStep = comp(chars_step, [comp('/', [atom(F), int(A)]), int(J), int(N)]),
    conc(RSteps, [CStep], Steps).

run_step(F/A, J, run(Lo, Hi, S), comp(interval_step, [comp('/', [atom(F), int(A)]), int(J), int(Lo), int(Hi), atom(Kind)])) :-
    run_kind(S, Kind).

run_kind(S, Kind) :-
    if_commit(S = just(span(_)), Kind = span,
              if_commit(S = just(loop(_)), Kind = loop, Kind = single)).

%  The clauses of one run of kind loop: NAME__spanLo_Hi(In..., Rs) runs
%  K = Lo..Hi through NAME__spanLo_Hi__at(K, In..., R), the per-position
%  clauses with the position number as the variable K.
run_clause(_, Key, J, run(Lo, Hi, just(loop(Ts))), C) :-
    iv_name(spec(Key, J, Lo), Lo, Hi, Name),
    loop_names(Name, AtN, RN, LoopN),
    findall(AC, ( member(lt(Args, Body, NV), Ts), NV0 is NV - 1,
                  AC = clause(comp(AtN, [var(NV0, 'K')|Args]), Body, NV) ), ACs),
    loop_frame(Key, J, Lo, Hi, Name, AtN, RN, LoopN, Frame),
    conc(Frame, ACs, All),
    member(C, All).
%  The span clauses (wrapper first) of one run of kind span.
run_clause(ClMap, Key, J, run(Lo, Hi, just(span(_))), C) :-
    Sp = spec(Key, J, Lo),
    iv_name(Sp, Lo, Hi, Name),
    atom_concat(Name, '__alt', AltName),
    span_wrapper(Key, J, Name, AltName, W),
    map_find(ClMap, Sp, [], Alts),
    findall(Vs, ( between(Lo, Hi, K), map_find(ClMap, spec(Key, J, K), [], AK), iv_cells(J, AK, Vs) ), Cols),
    numbered_list(Alts, 0, NAlts),
    findall(SC, ( member(I-Alt, NAlts), span_alt_clause(AltName, J, Lo, Hi, Cols, I, Alt, SC) ), SCs),
    member(C, [W|SCs]).

:- relation(run_clause/5).

loop_names(Name, AtN, RN, LoopN) :-
    atom_concat(Name, '__at', AtN),
    atom_concat(Name, '__r', RN),
    atom_concat(Name, '__loop', LoopN).

%  span(In.., Rs) :- loop(Lo, In.., Rs).
%  loop(K, In.., Rs) :- ( K > Hi -> Rs = [] ; r(K, In.., R), Rs = [R|Rs1], K1 is K + 1, loop(K1, In.., Rs1) ).
%  r(K, In.., R) :- once(at(K, In.., R)).
loop_frame(_/N, J, Lo, Hi, Name, AtN, RN, LoopN, [CS, CL, CR]) :-
    pp_head_vars(N, As),
    Rs = var(N, 'Rs'),
    Kv is N + 1, K = var(Kv, 'K'),
    Rv is N + 2, R = var(Rv, 'R'),
    R1v is N + 3, Rs1 = var(R1v, 'Rs1'),
    K1v is N + 4, K1 = var(K1v, 'K1'),
    NV is N + 5,
    replace_nth0(As, J, Rs, ArgsRs),
    replace_nth0(As, J, R, ArgsR),
    replace_nth0(As, J, Rs1, ArgsRs1),
    CS = clause(comp(Name, ArgsRs), comp(LoopN, [int(Lo)|ArgsRs]), NV),
    mk_conj([comp(RN, [K|ArgsR]), comp('=', [Rs, comp('.', [R, Rs1])]),
             comp(is, [K1, comp('+', [K, int(1)])]), comp(LoopN, [K1|ArgsRs1])], Step),
    CL = clause(comp(LoopN, [K|ArgsRs]),
                comp(';', [comp('->', [comp('>', [K, int(Hi)]), comp('=', [Rs, atom('[]')])]), Step]), NV),
    CR = clause(comp(RN, [K|ArgsR]), comp(once, [comp(AtN, [K|ArgsR])]), NV).

span_wrapper(_/N, J, Name, AltName, clause(comp(Name, Args), comp(once, [comp(AltName, Args)]), NV)) :-
    pp_head_vars(N, As),
    replace_nth0(As, J, var(N, 'Rs'), Args),
    NV is N + 1.

span_alt_clause(AltName, J, Lo, Hi, Cols, I, clause(comp(_, Args), Body, NV), clause(comp(AltName, Args1), Body1, NV1)) :-
    NV1 is NV + 1,
    Rs = var(NV, 'Rs'),
    replace_nth0(Args, J, Rs, Args1),
    conj_list(Body, Gs),
    split_last(Gs, Prefix, Last),
    span_last(Last, Lo, Hi, Cols, I, Rs, Last1),
    conc(Prefix, [Last1], Gs1),
    mk_conj(Gs1, Body1).

span_last(comp(plop2_chain, [_, Parts, _]), Lo, Hi, _, _, Rs, comp(plop2_span, [int(Lo), int(Hi), Parts, Rs])).
span_last(comp(plop2_nth_r, [_, T, _]), Lo, Hi, _, _, Rs, comp(plop2_span_nth, [int(Lo), int(Hi), T, Rs])).
span_last(comp('=', [_, _]), _, _, Cols, I, Rs, comp('=', [Rs, L])) :-
    findall(V, ( member(Col, Cols), nth0(I, Col, just(V)) ), Vs),
    list_t(Vs, L).

:- relation(span_last/7).

%  p__charsN(In..., Rs) :- span or __r per run, then plop2_append_all/2.
chars_clause(F/N, J, Nn, Runs, clause(comp(Name, Args), Body, NV)) :-
    chars_name(F/N, J, Nn, Name),
    pp_head_vars(N, As),
    replace_nth0(As, J, var(N, 'Rs'), Args),
    length(Runs, NR),
    numbered_list(Runs, 0, NRuns),
    findall(G-Piece, ( member(I-Run, NRuns), run_piece(F/N, J, As, I, N, Run, G, Piece) ), GPs),
    findall(G, member(G-_, GPs), Gs),
    findall(P, member(_-P, GPs), Ps),
    list_t(Ps, PL),
    conc(Gs, [comp(plop2_append_all, [PL, var(N, 'Rs')])], All),
    mk_conj(All, Body),
    NV is N + 1 + NR.

run_piece(Key, J, As, I, N, run(Lo, Hi, S), G, Piece) :-
    V is N + 1 + I,
    format(atom(VN), "R~d", [I]),
    X = var(V, VN),
    replace_nth0(As, J, X, Args),
    if_commit(S = just(_),   % span and loop runs both define NAME__spanLo_Hi
              ( iv_name(spec(Key, J, Lo), Lo, Hi, Name), G = comp(Name, Args), Piece = X ),
              ( spec_name(spec(Key, J, Lo), SN), atom_concat(SN, '__r', RN),
                G = comp(RN, Args), list_t([X], Piece) )).

%  Helpers written into interval files (cut-free).
interval_helper_lines([
  "% plop2_span(+Lo, +Hi, +Parts, -Rs): Rs = [R_Lo, ..., R_Hi], where R_K is element K",
  "% of the concatenation of the parts, as plop2_chain(K, Parts, R_K) gives, in one pass.",
  "plop2_span(Lo, Hi, Parts, Rs) :- plop2_parts_elems(Parts, Es), plop2_span_from(1, Lo, Hi, Es, Rs).",
  "plop2_span_nth(Lo, Hi, T, Rs) :- plop2_span(Lo, Hi, [plop2_value(T)], Rs).",
  "plop2_parts_elems([], []).",
  "plop2_parts_elems([P|Ps], Es) :- plop2_part_elems(P, E1), plop2_parts_elems(Ps, E2), append(E1, E2, Es).",
  "plop2_part_elems(plop2_static(Es), Es).",
  "plop2_part_elems(plop2_value(V), Es) :- plop2_value_elems(V, Es).",
  "plop2_part_elems(plop2_chain_c(Ps), Es) :- plop2_parts_elems(Ps, Es).",
  "plop2_value_elems(V, Es) :- ( is_list(V) -> Es = V ; integer(V) -> number_chars(V, Es) ; atom(V) -> atom_chars(V, Es) ; Es = [] ).",
  "plop2_span_from(K, Lo, Hi, Es, Rs) :- ( K > Hi -> Rs = [] ; Es = [E|Es1] -> K1 is K + 1, ( K >= Lo -> Rs = [c(E)|Rs1] ; Rs = Rs1 ), plop2_span_from(K1, Lo, Hi, Es1, Rs1) ; plop2_span_none(K, Lo, Hi, Rs) ).",
  "plop2_span_none(K, Lo, Hi, Rs) :- ( K > Hi -> Rs = [] ; K1 is K + 1, ( K >= Lo -> Rs = [none|Rs1] ; Rs = Rs1 ), plop2_span_none(K1, Lo, Hi, Rs1) ).",
  "plop2_append_all([], []).",
  "plop2_append_all([L|Ls], Rs) :- plop2_append_all(Ls, R0), append(L, R0, Rs)."
]).

interval_helper_source(S) :-
    interval_helper_lines(Ls),
    atomic_list_concat(Ls, '\n', A),
    atom_concat(A, '\n', A1),
    atom_string(A1, S).
