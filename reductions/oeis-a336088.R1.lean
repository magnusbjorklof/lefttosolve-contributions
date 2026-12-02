import OMAStatements.S_oeis_a336088

/-!
For a block of length t⁴, count congruences of the two Euclidean lengths modulo 2t³.
A congruence with unequal lengths costs at least 16t¹² in the fourth moment of the
discrepancy. Thus the modular count and an upper bound on the ordinary fourth
moment are separate sufficient estimates. Both estimates remain conjectural.

For example, exact enumeration on [10000, 20000) gives 20 congruences modulo
2000 and fourth moment 64748004339364. At most four of those 20 could be
nonzero discrepancies on the strength of the moment bound alone.
-/

namespace OMA.R_oeis_a336088_R1

open OMA.S_oeis_a336088

/-- Each nonzero multiple of the modulus costs at least its fourth power. -/
theorem false_hits (s : Finset ℕ) (D : ℕ → ℕ) (q : ℕ) :
    (s.filter (fun k => q ∣ D k ∧ D k ≠ 0)).card * q^4 ≤ ∑ k ∈ s, D k ^ 4 := by
  let f := s.filter (fun k => q ∣ D k ∧ D k ≠ 0)
  calc
    f.card * q^4 = ∑ _k ∈ f, q^4 := by simp
    _ ≤ ∑ k ∈ f, D k ^ 4 := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hd,hn⟩ := (Finset.mem_filter.mp hk).2
      exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) _
    _ ≤ ∑ k ∈ s, D k ^ 4 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Arbitrarily late blocks have at least t congruence hits modulo 2t³. -/
def H1 : Prop := ∀ B : ℕ, ∃ t ≥ B, t ≤ ((Finset.Ico (t^4) (2*t^4)).filter
  fun k => 2*t^3 ∣ Nat.dist (L (H k 2)) (2*L (H k 1))).card

/-- The sum of the fourth powers of the errors is eventually below 16t¹³. -/
def H2 : Prop := ∃ B : ℕ, ∀ t ≥ B, (∑ k ∈ Finset.Ico (t^4) (2*t^4),
  (Nat.dist (L (H k 2)) (2*L (H k 1)))^4) < 16*t^13

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336088.main := by
  intro hc hm
  let discrepancy := fun k : ℕ => Nat.dist (L (H k 2)) (2*L (H k 1))
  let block := fun t : ℕ => Finset.Ico (t^4) (2*t^4)
  change ∀ B : ℕ, ∃ t ≥ B, t ≤ ((block t).filter fun k => 2*t^3 ∣ discrepancy k).card at hc
  change ∃ B : ℕ, ∀ t ≥ B, (∑ k ∈ block t, discrepancy k^4) < 16*t^13 at hm
  obtain ⟨B,hB⟩ := hm
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨t,ht,htc⟩ := hc (max B (b+1))
  have small := hB t ((le_max_left ..).trans ht)
  have late : b < t := (le_max_right ..).trans ht
  have far : t ≤ t^4 := Nat.le_self_pow (by decide) t
  by_contra! hnone
  have sub : ((block t).filter fun k => 2*t^3 ∣ discrepancy k) ⊆
      ((block t).filter fun k => 2*t^3 ∣ discrepancy k ∧ discrepancy k ≠ 0) := by
    intro k hk
    obtain ⟨hblock,hd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hblock
    refine Finset.mem_filter.mpr ⟨hblock,hd,fun h => ?_⟩
    have hh := Nat.eq_of_dist_eq_zero h
    have mem : k ∈ {k : ℕ | 1 ≤ k ∧ L (H k 2) = 2*L (H k 1)} := ⟨by omega,hh⟩
    have := hnone k mem
    omega
  have hcount := htc.trans (Finset.card_le_card sub)
  have hsum := (Nat.mul_le_mul_right ((2*t^3)^4) hcount).trans
    (false_hits (block t) discrepancy (2*t^3))
  have eqpow : t * (2*t^3)^4 = 16*t^13 := by ring
  omega

end OMA.R_oeis_a336088_R1
