import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.NumberTheory.LucasPrimality

/-!
# Which A220949 polynomials are irreducible modulo 2?

For degree n ≥ 2, the polynomial with descending-power coefficients 1, 3, …, 2n+1
is irreducible modulo 2 precisely when n+1 is prime and 2 has multiplicative order
n modulo n+1. Reducing the coefficients gives a geometric sum. For composite n+1,
a proper cyclotomic factor divides this sum. For prime n+1, the sum is cyclotomic,
and Mathlib's finite-field factor-degree theorem gives the order criterion.

The final example has degree 2 · 3^320. A Lucas certificate checks the primality of
2 · 3^320 + 1 and the order of 2. This determines irreducibility without expanding
the polynomial. The example gives a witness for one degree of the open tail.

Source sequence: https://oeis.org/A220949.
-/

namespace OddCoefficientModTwo
open Polynomial

theorem map_odd_sum_two (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), C (2*(k:ℤ)+1)*X^(n-k)).map (Int.castRingHom (ZMod 2)) =
      ∑ i ∈ Finset.range (n+1), (X : (ZMod 2)[X])^i := by
  have two_zero : (2 : ZMod 2) = 0 := by decide
  simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,
    two_zero,zero_mul,zero_add,map_one,one_mul]
  simpa only [Nat.add_sub_cancel] using
    Finset.sum_range_reflect (fun j => (X : (ZMod 2)[X])^j) (n+1)

theorem geometric_criterion (n : ℕ) (hn : 2 ≤ n) (G : (ZMod 2)[X])
    (geom : G = ∑ i ∈ Finset.range (n+1), (X : (ZMod 2)[X])^i)
    (deg : G.natDegree = n) :
    Irreducible G ↔ (n+1).Prime ∧ orderOf (2 : ZMod (n+1)) = n := by
  have prime_of_irr (h : Irreducible G) : (n+1).Prime := by
    let r := (n+1).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have rd : r ∣ n+1 := Nat.minFac_dvd _
    have hd : cyclotomic r (ZMod 2) ∣ G := by
      rw [geom]
      exact cyclotomic_dvd_geom_sum_of_dvd _ rd hr.ne_one
    have dc : (cyclotomic r (ZMod 2)).natDegree = r-1 := by rw [natDegree_cyclotomic, Nat.totient_prime hr]
    obtain ⟨v,hv⟩ := hd
    have hnu : ¬ IsUnit (cyclotomic r (ZMod 2)) := fun hu => by
      have := natDegree_eq_zero_of_isUnit hu
      have := hr.two_le
      omega
    have vu := (h.isUnit_or_isUnit hv).resolve_left hnu
    have ve := natDegree_eq_zero_of_isUnit vu
    rw [hv,natDegree_mul (cyclotomic_ne_zero _ _) vu.ne_zero,dc,ve,Nat.add_zero] at deg
    exact Nat.prime_def_minFac.mpr ⟨by omega,by change r=n+1; omega⟩
  have iff_of_prime (hq : (n+1).Prime) : Irreducible G ↔ orderOf (2 : ZMod (n+1)) = n := by
    let : Fact (n+1).Prime := ⟨hq⟩
    have hnd : ¬ 2 ∣ n+1 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
      omega
    have cop : Nat.Coprime 2 (n+1) := Nat.prime_two.coprime_iff_not_dvd.mpr hnd
    have e : G = cyclotomic (n+1) (ZMod 2) := geom.trans (cyclotomic_prime _ _).symm
    have d : G ∣ cyclotomic (n+1) (ZMod 2) := by rw [e]
    constructor
    · intro hi
      have K := Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible (K:=ZMod 2) (p:=2)
        (f:=1) (by simp) cop d hi
      simpa only [deg,←orderOf_units,ZMod.coe_unitOfCoprime,pow_one,Nat.cast_ofNat] using K.symm
    · intro ho
      apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hnd d
      simpa only [deg,←orderOf_units,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using ho.symm
  constructor
  · intro hi
    have hp := prime_of_irr hi
    exact ⟨hp,(iff_of_prime hp).1 hi⟩
  · rintro ⟨hp,ho⟩
    exact (iff_of_prime hp).2 ho


theorem natDegree_geom_two (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (X : (ZMod 2)[X])^i).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,natDegree_add_eq_right_of_natDegree_lt,natDegree_X_pow]
    simp [ih]

theorem odd_sum_criterion (n : ℕ) (hn : 2 ≤ n) :
    Irreducible ((∑ k ∈ Finset.range (n+1), C (2*(k:ℤ)+1)*X^(n-k)).map
      (Int.castRingHom (ZMod 2))) ↔
      (n+1).Prime ∧ orderOf (2 : ZMod (n+1)) = n := by
  apply geometric_criterion n hn _ (map_odd_sum_two n)
  rw [map_odd_sum_two,natDegree_geom_two]

def powRem (m b e : ℕ) : ℕ → ℕ
  | 0 => b ^ e % m
  | d + 1 =>
    if e = 0 then 1 % m else
      let r := powRem m b (e / 2) d
      (if e % 2 = 0 then r*r else r*r*b) % m

theorem powRem_spec (m b e d : ℕ) : powRem m b e d = b ^ e % m := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih =>
    rw [powRem]
    split
    · simp [*]
    · rw [ih]
      split
      · next h =>
          rw [← Nat.mul_mod, ← pow_add]
          congr 2
          omega
      · next h =>
          have hm := Nat.mod_modEq (b ^ (e/2)) m
          calc
            _ = (b ^ (e/2) * b ^ (e/2) * b) % m := (hm.mul hm).mul_right b
            _ = _ := by rw [← pow_add, ← pow_succ, show e/2+e/2+1=e by omega]


set_option exponentiation.threshold 512 in
set_option maxRecDepth 8192 in
/-- The arithmetic certificate for the degree uses only the prime factors 2 and 3. -/
theorem large_order :
    (2*3^320+1 : ℕ).Prime ∧ orderOf (2 : ZMod (2*3^320+1)) = 2*3^320 := by
  let n : ℕ := 2*3^320
  change (n+1).Prime ∧ orderOf (2 : ZMod (n+1)) = n
  have hn : 1 < n+1 := by decide +kernel
  have eqone (k : ℕ) : (2 : ZMod (n+1))^k = 1 ↔ powRem (n+1) 2 k 520 = 1 := by
    rw [powRem_spec,show (2 : ZMod (n+1)) = ((2:ℕ) : ZMod (n+1)) by rfl,← Nat.cast_pow,
      ← Nat.cast_one (R := ZMod (n+1)), ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hn]
  have power : (2 : ZMod (n+1))^n = 1 := (eqone n).2 (by decide +kernel)
  have reduced (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : (2 : ZMod (n+1))^(n/q) ≠ 1 := by
    change q ∣ 2*3^320 at hd
    rcases hq.dvd_mul.mp hd with h|h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      exact fun he => (by decide +kernel : powRem (n+1) 2 (n/2) 520 ≠ 1) ((eqone _).1 he)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
      exact fun he => (by decide +kernel : powRem (n+1) 2 (n/3) 520 ≠ 1) ((eqone _).1 he)
  exact ⟨lucas_primality (n+1) 2 (by simpa using power) (by simpa using reduced),
    orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel : 0<n) power reduced⟩


theorem large_odd_sum :
    let n : ℕ := 2*3^320
    Irreducible ((∑ k ∈ Finset.range (n+1), C (2*(k:ℤ)+1)*X^(n-k)).map
      (Int.castRingHom (ZMod 2))) :=
  (odd_sum_criterion _ (by decide +kernel)).2 large_order

end OddCoefficientModTwo

#print axioms OddCoefficientModTwo.odd_sum_criterion
#print axioms OddCoefficientModTwo.large_odd_sum
