import FormalConjectures.Mathoverflow.«434111»
import Mathlib

/-!
# Prime prefix sums and higher powers

Meštrović's restricted prime number conjecture counts primes among the sums of
initial segments of the primes (arXiv:1804.04198, Conjecture 3.3). The weighted
formulation below has two remaining estimates: a von Mangoldt asymptotic and a
bound on how often a prefix sum is the square of a prime. The decomposition
uses the normalized weights from the project's earlier reduction of the
even-subsequence variant (R3) and its mod-3 refinement (R1.H1.R1).

The number of prefix sums among the first n with a representation a^e,
a ≥ 2 and e ≥ 3, is O(n^(11/12)). The proof counts possible bases and exponents,
bounds the nth prime using Chebyshev's explicit inequality, and interpolates
between consecutive twelfth powers. Those values contribute o(n/log n).
-/


namespace SparsePowers

open Finset
open scoped Classical

/-- Count values with a power representation of exponent at least three. -/
theorem count_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hinj : Function.Injective f)
    (B : ℕ) (hmax : ∀ i ∈ s, f i ≤ B^3) :
    (s.filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ f i = a^e)).card ≤
      (B - 1) * (Nat.log 2 (B^3) - 2) := by
  classical
  let pairs := Icc 2 B ×ˢ Icc 3 (Nat.log 2 (B^3))
  let values := s.filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ f i = a^e)
  change values.card ≤ _
  rw [← card_image_of_injective values hinj]
  have sub : values.image f ⊆ pairs.image (fun z : ℕ × ℕ => z.1^z.2) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨hi, a, e, ha, he, eqn⟩ := mem_filter.mp hi
    have H := hmax i hi
    rw [eqn] at H
    have hab : a ≤ B := by
      by_contra! contra
      have := Nat.pow_lt_pow_left contra (show 3 ≠ 0 by decide)
      exact (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0 < a) he).trans H)) this
    have helog := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left ha e).trans H)
    exact mem_image.mpr ⟨(a,e), mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hab⟩,
      mem_Icc.mpr ⟨he,helog⟩⟩, eqn.symm⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  simp [pairs, Nat.card_Icc]


open Real

/-- An elementary Chebyshev bound at integer power scales. -/
theorem nth_prime_block {t k : ℕ} (ht : 128 ≤ t) (hk : k ≤ 2*t^6) :
    Nat.nth Nat.Prime k ≤ t^8 := by
  have htR : (128 : ℝ) ≤ t := by exact_mod_cast ht
  have one : (1 : ℝ) ≤ t := by linarith
  have pos : (0 : ℝ) < t := by linarith
  have le1 : (1 : ℝ) ≤ (t:ℝ)^6 := one_le_pow₀ one
  have le7 : (t:ℝ) ≤ (t:ℝ)^7 := by
    simpa using pow_le_pow_right₀ one (show 1 ≤ 7 by decide)
  have base : (1 : ℝ) ≤ (t:ℝ)^8 := one_le_pow₀ one
  have next : (t:ℝ)^8 + 1 ≤ (t:ℝ)^9 := by
    rw [pow_succ _ 8]
    nlinarith [mul_nonneg (sub_nonneg.mpr base) (sub_nonneg.mpr one)]
  have l8 : Real.log ((t:ℝ)^8) ≤ 8*t := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.log_le_sub_one_of_pos pos]
  have l9 : Real.log ((t:ℝ)^8+1) ≤ 9*t := calc
    _ ≤ Real.log ((t:ℝ)^9) := Real.log_le_log (by positivity) next
    _ ≤ _ := by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; nlinarith [Real.log_le_sub_one_of_pos pos]
  have lower : (2*(t:ℝ)^6 + 1) * Real.log ((t:ℝ)^8) + Real.log ((t:ℝ)^8+1) ≤
      (t:ℝ)^8 * Real.log 2 := calc
    _ ≤ (3*(t:ℝ)^6) * (8*t) + 9*t := by
      have := Real.log_nonneg base
      gcongr
      linarith
    _ ≤ 33*(t:ℝ)^7 := by linarith only [le7]
    _ ≤ (t:ℝ)^8 * (1/2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htR) (pow_nonneg pos.le 7)]
    _ ≤ _ := by gcongr; linarith [Real.log_two_gt_d9]
  have hlpos : 0 < Real.log ((t:ℝ)^8) := Real.log_pos (one_lt_pow₀ (by linarith : 1 < (t:ℝ)) (by decide))
  have small := (le_div_iff₀ hlpos).2 (by linarith only [lower] :
      (2*(t:ℝ)^6+1) * log ((t:ℝ)^8) ≤ (t:ℝ)^8 * log 2 - log ((t:ℝ)^8+1))
  have big := Chebyshev.pi_ge (t^8)
  push_cast at big
  have : 2*t^6 + 1 ≤ Nat.primeCounting (t^8) := by exact_mod_cast small.trans big
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime)
    (show k < Nat.primeCounting (t^8) by omega))


open MathOverflow434111 Finset
open scoped Classical

private theorem sum_strict : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [S, sum_range_succ]
  exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime i).pos

theorem block_bound {T n : ℕ} (ht : 128 ≤ T) (hn : n ≤ T^12) :
    ((Finset.Icc 1 n).filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ S i = a^e)).card ≤ 30*T^11 := by
  have ht2 : 128 ≤ T^2 := by nlinarith
  have hsum (i : ℕ) (hi : i ∈ Icc 1 n) : S i ≤ (T^10)^3 := by
    have him := (mem_Icc.mp hi).2.trans hn
    calc
      S i ≤ ∑ _j ∈ range i, (T^2)^8 := by
        apply sum_le_sum
        intro j hj
        apply nth_prime_block ht2
        have hj' := mem_range.mp hj
        rw [← pow_mul]
        change j ≤ 2*T^12
        omega
      _ = i * T^16 := by simp [← pow_mul]
      _ ≤ T^12 * T^16 := Nat.mul_le_mul_right _ him
      _ ≤ (T^10)^3 := by
        rw [← pow_add, ← pow_mul]
        apply Nat.pow_le_pow_right (by omega)
        decide
  have bound := count_bound (Icc 1 n) S sum_strict.injective (T^10) hsum
  have hlt : T < 2 ^ T := Nat.lt_pow_self (by decide : 1 < 2)
  have helog : Nat.log 2 ((T^10)^3) < T*30 := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [← pow_mul, pow_mul 2 T 30]
    exact Nat.pow_lt_pow_left hlt (by decide)
  calc
    ((Finset.Icc 1 n).filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ S i = a^e)).card ≤ _ := bound
    _ ≤ T^10 * (T*30) := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    _ = _ := by ring


open Asymptotics Filter Topology Real

theorem higher_bound : (fun n : ℕ => (((Finset.Icc 1 n).filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ S i = a^e)).card : ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ) ^ (11/12 : ℝ)) := by
  apply IsBigO.of_bound (30 * 2^11)
  filter_upwards [eventually_ge_atTop (128^12 : ℕ)] with n hn
  let r := Nat.nthRoot 12 n
  have hr : 128 ≤ r := (Nat.le_nthRoot_iff (by decide : 12 ≠ 0)).2 hn
  have hpow : r^12 ≤ n := Nat.pow_nthRoot_le (.inl (by decide))
  have hnext : n < (r+1)^12 := Nat.lt_pow_nthRoot_add_one (by decide) n
  have hb := block_bound (by omega : 128 ≤ r+1) hnext.le
  have hrle : r+1 ≤ 2*r := by omega
  have hc : ((Finset.Icc 1 n).filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ S i = a^e)).card ≤ 30*(2*r)^11 :=
    hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrle _))
  have root_le : (r:ℝ) ≤ (n:ℝ) ^ (12:ℝ)⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)).2
    norm_cast
  have lift := pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)) root_le 11
  have ex : ((n:ℝ) ^ (12:ℝ)⁻¹)^11 = (n:ℝ) ^ (11/12:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))]
    norm_num
  rw [ex] at lift
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have hcR : (((Finset.Icc 1 n).filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ S i = a^e)).card:ℝ) ≤ 30*(2*(r:ℝ))^11 := by exact_mod_cast hc
  calc
    _ ≤ _ := hcR
    _ = (30*2^11)*(r:ℝ)^11 := by ring
    _ ≤ _ := by gcongr

theorem higher_negligible : (fun n : ℕ => (((Finset.Icc 1 n).filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ S i = a^e)).card : ℝ)) =o[atTop]
    (fun n : ℕ => (n:ℝ) / (2 * Real.log n)) := by
  apply higher_bound.trans_isLittleO
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact fun h => ((div_ne_zero (by positivity) (by positivity)) h).elim
  have H := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := H.const_mul (2:ℝ)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ) ^ (11/12 : ℝ) * (n:ℝ) ^ (1/12 : ℝ) = n := by
    rw [← Real.rpow_add pos]
    norm_num
  change 2 * (Real.log n / (n:ℝ) ^ (1/12 : ℝ)) =
    (n:ℝ) ^ (11/12:ℝ) / ((n:ℝ) / (2 * Real.log n))
  field_simp [pos.ne', (Real.rpow_pos_of_pos pos (1/12 : ℝ)).ne']
  linear_combination (Real.log n) * he.symm

end SparsePowers

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3

open Filter Asymptotics MathOverflow434111 Finset
open scoped ArithmeticFunction Classical

private theorem weight_error (v : ℕ) :
    ‖Λ v / Real.log v - (if v.Prime then (1:ℝ) else 0)‖ ≤
      (if ∃ p : ℕ, p.Prime ∧ v = p^2 then (1:ℝ) else 0) +
      (if ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ v = a^e then (1:ℝ) else 0) := by
  classical
  by_cases hp : v.Prime
  · have hl := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < v)
    rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hl.ne', sub_self, norm_zero]
    positivity
  rw [if_neg hp, sub_zero]
  by_cases hpow : IsPrimePow v
  · have hl := Real.log_pos (by exact_mod_cast hpow.one_lt : (1:ℝ) < v)
    have nonneg := div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := v)) hl.le
    rw [Real.norm_eq_abs, abs_of_nonneg nonneg]
    apply (show Λ v / Real.log v ≤ 1 from (div_le_one hl).2 ArithmeticFunction.vonMangoldt_le_log).trans
    obtain ⟨p,e,hp',he,eqn⟩ := (isPrimePow_nat_iff v).1 hpow
    have two : 2 ≤ e := by
      by_contra! h
      obtain rfl : e = 1 := by omega
      exact hp (eqn ▸ (by simpa using hp'))
    rcases eq_or_lt_of_le two with h | h
    · rw [if_pos (show ∃ q : ℕ, q.Prime ∧ v = q^2 from ⟨p, hp', by simpa [← h] using eqn.symm⟩)]
      split <;> norm_num
    · rw [if_pos (show ∃ a b : ℕ, 2 ≤ a ∧ 3 ≤ b ∧ v = a^b from
        ⟨p,e,hp'.two_le,by omega,eqn.symm⟩)]
      split <;> norm_num
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow, zero_div, norm_zero]
    positivity

/-- A prime number theorem with normalized von Mangoldt weights on the prefix sums. -/
def H1 : Prop :=
  (fun n : ℕ => ∑ i ∈ Icc 1 n, Λ (S i) / Real.log (S i)) ~[atTop]
    (fun n : ℕ => (n:ℝ) / (2 * Real.log n))

/-- Prime squares occur rarely among the prefix sums on the restricted PNT scale. -/
def H2 : Prop :=
  (fun n : ℕ => (((Icc 1 n).filter (fun i => ∃ p : ℕ, p.Prime ∧ S i = p^2)).card : ℝ))
    =o[atTop] (fun n : ℕ => (n:ℝ) / (2 * Real.log n))

theorem main : H1 → H2 → type_of% @MathOverflow434111.restricted_prime_number_theorem := by
  intro hw hs
  let W := fun n : ℕ => ∑ i ∈ Icc 1 n, Λ (S i) / Real.log (S i)
  let P := fun n : ℕ => (piRestricted n : ℝ)
  let Q := fun n : ℕ => (((Icc 1 n).filter (fun i => ∃ p : ℕ, p.Prime ∧ S i = p^2)).card : ℝ)
  let E := fun n : ℕ => (((Finset.Icc 1 n).filter (fun i => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ S i = a^e)).card : ℝ)
  have he : (W-P) =O[atTop] (Q+E) := by
    apply IsBigO.of_bound'
    apply Eventually.of_forall
    intro n
    rw [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs (Q n + E n), abs_of_nonneg (by dsimp [Q,E]; positivity)]
    dsimp only [W,P,Q,E,piRestricted]
    rw [← sum_boole, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    simpa only [sum_add_distrib, sum_boole] using
      sum_le_sum (s := Icc 1 n) (fun i _ => weight_error (S i))
  have small := he.trans_isLittleO (show (Q+E) =o[atTop] _ from
    (show Q =o[atTop] _ from hs).add SparsePowers.higher_negligible)
  have result := (show W ~[atTop] _ from hw).sub_isLittleO small
  simpa only [sub_sub_cancel, P] using result

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3
