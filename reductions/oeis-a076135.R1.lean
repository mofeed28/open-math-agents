import OMAStatements.S_oeis_a076135

/-!
# OEIS A076135: separate the endpoint certificate from the lower-range certificate

The published claim has two computationally distinct parts: the Liouville-count
balance reaches `-1` at `906180359`, and it does not reach `-1` at any earlier
positive input.  This reduction exposes those certificates independently while
Lean checks that together they imply the exact catalogue statement.
-/

namespace OMA.R_oeis_a076135_R1

open OMA.S_oeis_a076135

/-- The endpoint has the balance asserted by A076135. -/
def H1 : Prop := O 906180359 + 1 = E 906180359

/-- Every earlier positive input has at least as many even-parity values as
odd-parity values.  This is the finite Pólya range verified by Lehman. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n < 906180359 → E n ≤ O n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076135.main := by
  intro endpoint lower
  constructor
  · exact ⟨by norm_num, endpoint⟩
  · intro n hn
    rcases hn with ⟨hnpos, hbalance⟩
    by_contra hnot
    have hlt : n < 906180359 := Nat.lt_of_not_ge hnot
    have hle := lower n hnpos hlt
    omega

end OMA.R_oeis_a076135_R1
