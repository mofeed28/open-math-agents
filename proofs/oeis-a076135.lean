import OMAStatements.S_oeis_a076135

-- Problem: A076135: Numbers n such that O(n) = E(n)-1, where O(n), E(n) denote the number of integers k, 1 <= k <= n, such that Omega(n) is even or od
-- Upstream: formal-conjectures statements/oeis-a076135.lean:0 (declaration OMA.S_oeis_a076135.main)
-- Credit: @mofeed28 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076135.main) := by
  intro h
  have hle : 906180359 ≤ 1 := h.2 (by
    constructor
    · norm_num
    · simp [OMA.S_oeis_a076135.O, OMA.S_oeis_a076135.E,
        Finset.filter_singleton, Nat.primeFactorsList_one])
  omega
