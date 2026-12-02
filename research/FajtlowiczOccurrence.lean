import OMAReductions.R_oeis_a185956_R1

namespace FajtlowiczWitness

/-- If the shift of a prime is the product of two ordered primes, its larger
factor cannot be the least factor of any smaller composite shift. -/
theorem semiprime_witness (r s x : ℕ) (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≤ s) (hx : x.Prime) (hx7 : 7 < x) (hshift : x + 2 = r*s) :
    7 < x ∧ x.Prime ∧ ¬ (x+2).Prime ∧ (x+2).minFac = r ∧
      ∀ y : ℕ, 7 ≤ y → y < x → y.Prime → ¬ (y+2).Prime →
        (y+2).minFac ∣ x+2 → (y+2).minFac = r := by
  have rdvd : r ∣ x+2 := hshift ▸ dvd_mul_right r s
  have factors {p : ℕ} (hp : p.Prime) (hd : p ∣ x+2) : p = r ∨ p = s := by
    rw [hshift] at hd
    exact (hp.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hp hr).mp
      (Nat.prime_dvd_prime_iff_eq hp hs).mp
  have hcomp : ¬ (x+2).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd r rdvd with h | h
    · exact hr.ne_one h
    · have hlt : r * 1 < r * s := Nat.mul_lt_mul_of_pos_left hs.one_lt hr.pos
      omega
  have hmin : (x+2).minFac = r := by
    have hle := Nat.minFac_le_of_dvd hr.two_le rdvd
    rcases factors (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _) with h | h <;> omega
  refine ⟨hx7, hx, hcomp, hmin, ?_⟩
  intro y _ hlt _ hy hd
  rcases factors (Nat.minFac_prime (by omega)) hd with h | h
  · exact h
  · have hb := Nat.minFac_sq_le_self (by omega : 0 < y+2) hy
    rw [h, pow_two] at hb
    have hrsq : r*s ≤ s*s := Nat.mul_le_mul_right s hrs
    omega

theorem of_prime_pairs
    (pairs : ∀ r : ℕ, r.Prime → 3 < r → ∃ s : ℕ, r ≤ s ∧ s.Prime ∧ (r*s-2).Prime) :
    OMA.R_oeis_a185956_R1.H2 := by
  intro r hr hr3
  obtain ⟨s, hrs, hs, hx⟩ := pairs r hr hr3
  have h16 : 4*4 ≤ r*s := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨r*s-2, semiprime_witness r s _ hr hs hrs hx (by omega) (by omega)⟩


/-- Each prime modulus admits a residue at which both linear forms are nonzero. -/
theorem prime_pair_admissible (r l : ℕ) (hr : r.Prime) (hr3 : 3 < r) (hl : l.Prime) :
    ∃ t : ZMod l, t ≠ 0 ∧ (r : ZMod l) * t - 2 ≠ 0 := by
  let : Fact l.Prime := ⟨hl⟩
  by_cases h : (r : ZMod l) = 2
  · have h2 : (2 : ZMod l) ≠ 0 := by
      intro hz
      have hd : l ∣ r := (ZMod.natCast_eq_zero_iff r l).mp (h.trans hz)
      have hd2 : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using hz)
      have he := (Nat.prime_dvd_prime_iff_eq hl hr).mp hd
      have he2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hd2
      omega
    refine ⟨2, h2, ?_⟩
    rw [h]
    convert h2 using 1
    ring
  · exact ⟨1, one_ne_zero, by simpa using sub_ne_zero.mpr h⟩

end FajtlowiczWitness

namespace PrimeWitnessCertificate

def quickPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt - 1)).all (fun d => decide (¬ d ∣ n))

theorem quickPrime_iff (n : ℕ) : quickPrime n = true ↔ n.Prime := by
  simp only [quickPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_le_sqrt]
  constructor
  · intro ⟨hn, h⟩
    refine ⟨hn, fun d hd hlt => h d (List.mem_range'.2 ⟨d-2, by omega, by simp; omega⟩)⟩
  · intro ⟨hn, h⟩
    refine ⟨hn, fun d hd => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hd
    apply h <;> simp only [Nat.one_mul] <;> omega

theorem quickPrime_eq (n : ℕ) : quickPrime n = decide n.Prime :=
  Bool.eq_iff_iff.mpr (by simp only [quickPrime_iff, decide_eq_true_eq])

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

def lucasCheck (p a : ℕ) (factors : List ℕ) : Bool :=
  decide (1 < p) && decide (p-1 ∣ factors.prod ^ 40) &&
  (powRem p a (p-1) 40 == 1) &&
  factors.all (fun r => powRem p a ((p-1)/r) 40 != 1)

theorem lucasCheck_sound (p a : ℕ) (factors : List ℕ)
    (primeFactors : ∀ r ∈ factors, Nat.Prime r)
    (cert : lucasCheck p a factors = true) : p.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at cert
  obtain ⟨⟨⟨hp, hdiv⟩, hpow⟩, hrest⟩ := cert
  have eqone (k : ℕ) : (a : ZMod p)^k = 1 ↔ powRem p a k 40 = 1 := by
    rw [powRem_spec, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  apply lucas_primality p (a : ZMod p) ((eqone _).2 hpow)
  intro q hq hqd he
  have hd : q ∣ factors.prod := hq.dvd_of_dvd_pow (hqd.trans hdiv)
  obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hd
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (primeFactors r hr)).mp hqr
  exact hrest r hr (heq ▸ (eqone _).1 he)

inductive Certificate where
  | small (p : ℕ)
  | lucas (p generator : ℕ) (factors : List Certificate)

def Certificate.number : Certificate → ℕ
  | .small p => p
  | .lucas p _ _ => p

def verifies : ℕ → Certificate → Bool
  | 0, _ => false
  | _ + 1, .small p => quickPrime p
  | d + 1, .lucas p a cs =>
    cs.all (verifies d) && lucasCheck p a (cs.map Certificate.number)

theorem verifies_sound (d : ℕ) (c : Certificate) (hc : verifies d c = true) : c.number.Prime := by
  induction d generalizing c with
  | zero => simp [verifies] at hc
  | succ d ih =>
    cases c with
    | small p => exact (quickPrime_iff p).mp hc
    | lucas p a cs =>
      simp only [verifies, Bool.and_eq_true] at hc
      obtain ⟨hcs, hcheck⟩ := hc
      apply lucasCheck_sound p a _ _ hcheck
      intro r hr
      obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hr
      exact ih c (List.all_eq_true.mp hcs c hmem)

structure Row where
  p : ℕ
  q : ℕ
  certs : List Certificate

def Row.values (r : Row) : List ℕ := [r.q, r.p*r.q - 2]

def Row.check (r : Row) : Bool :=
  decide (r.p ≤ r.q) && decide (7 < r.p*r.q-2) && decide (r.p*r.q-2 ≤ 104185049) &&
    (r.certs.map Certificate.number == r.values) && r.certs.all (verifies 8)

theorem row_pair (r : Row) (checked : r.check = true) :
    r.p ≤ r.q ∧ r.q.Prime ∧ (r.p*r.q-2).Prime ∧ r.p*r.q-2 ≤ 104185049 := by
  simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨hle, _⟩, hbound⟩, hvals⟩, hall⟩ := checked
  have hp (v : ℕ) (hv : v ∈ r.values) : v.Prime := by
    rw [← hvals] at hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    exact verifies_sound 8 c (List.all_eq_true.mp hall c hc)
  exact ⟨hle, hp _ (by simp [Row.values]), hp _ (by simp [Row.values]), hbound⟩

structure Evidence (start width count : ℕ) (rows : List Row) : Prop where
  checked : rows.all Row.check = true
  cover : (List.range' start width).filter (fun x => decide x.Prime) = rows.map Row.p
  size : rows.length = count

theorem Evidence.append {s a b i j : ℕ} {xs ys : List Row}
    (left : Evidence s a i xs) (right : Evidence (s+a) b j ys) :
    Evidence s (a+b) (i+j) (xs ++ ys) := by
  constructor
  · rw [List.all_append, left.checked, right.checked]
    rfl
  · rw [← List.range'_append_1, List.filter_append, left.cover, right.cover, List.map_append]
  · rw [List.length_append, left.size, right.size]

def group0 : List Row := [
  ⟨5, 5, [.small 5, .small 23]⟩,
  ⟨7, 7, [.small 7, .small 47]⟩,
  ⟨11, 23, [.small 23, .small 251]⟩,
  ⟨13, 13, [.small 13, .small 167]⟩,
  ⟨17, 23, [.small 23, .small 389]⟩,
  ⟨19, 19, [.small 19, .small 359]⟩,
  ⟨23, 41, [.small 41, .small 941]⟩,
  ⟨29, 29, [.small 29, .small 839]⟩,
  ⟨31, 61, [.small 61, .lucas 1889 3 [.small 2, .small 59]]⟩,
  ⟨37, 37, [.small 37, .lucas 1367 5 [.small 2, .small 683]]⟩,
  ⟨41, 59, [.small 59, .lucas 2417 3 [.small 2, .small 151]]⟩,
  ⟨43, 43, [.small 43, .lucas 1847 5 [.small 2, .small 13, .small 71]]⟩,
  ⟨47, 47, [.small 47, .lucas 2207 5 [.small 2, .lucas 1103 5 [.small 2, .small 19, .small 29]]]⟩,
  ⟨53, 71, [.small 71, .lucas 3761 3 [.small 2, .small 5, .small 47]]⟩,
  ⟨59, 107, [.small 107, .lucas 6311 7 [.small 2, .small 5, .small 631]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence0 : Evidence 5 56 15 group0 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group1 : List Row := [
  ⟨61, 61, [.small 61, .lucas 3719 7 [.small 2, .small 11, .small 13]]⟩,
  ⟨67, 73, [.small 73, .lucas 4889 3 [.small 2, .small 13, .small 47]]⟩,
  ⟨71, 71, [.small 71, .lucas 5039 11 [.small 2, .small 11, .small 229]]⟩,
  ⟨73, 97, [.small 97, .lucas 7079 7 [.small 2, .lucas 3539 2 [.small 2, .small 29, .small 61]]]⟩,
  ⟨79, 109, [.small 109, .lucas 8609 3 [.small 2, .small 269]]⟩,
  ⟨83, 113, [.small 113, .lucas 9377 3 [.small 2, .small 293]]⟩,
  ⟨89, 89, [.small 89, .lucas 7919 7 [.small 2, .small 37, .small 107]]⟩,
  ⟨97, 157, [.small 157, .lucas 15227 2 [.small 2, .small 23, .small 331]]⟩,
  ⟨101, 113, [.small 113, .lucas 11411 7 [.small 2, .small 5, .small 7, .small 163]]⟩,
  ⟨103, 103, [.small 103, .lucas 10607 5 [.small 2, .lucas 5303 5 [.small 2, .small 11, .small 241]]]⟩,
  ⟨107, 107, [.small 107, .lucas 11447 5 [.small 2, .small 59, .small 97]]⟩,
  ⟨109, 127, [.small 127, .lucas 13841 6 [.small 2, .small 5, .small 173]]⟩,
  ⟨113, 167, [.small 167, .lucas 18869 2 [.small 2, .small 53, .small 89]]⟩,
  ⟨127, 127, [.small 127, .lucas 16127 5 [.small 2, .small 11, .small 733]]⟩,
  ⟨131, 131, [.small 131, .lucas 17159 7 [.small 2, .small 23, .small 373]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence1 : Evidence 61 76 15 group1 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group2 : List Row := [
  ⟨137, 149, [.small 149, .lucas 20411 6 [.small 2, .small 5, .small 13, .small 157]]⟩,
  ⟨139, 139, [.small 139, .lucas 19319 11 [.small 2, .small 13, .small 743]]⟩,
  ⟨149, 179, [.small 179, .lucas 26669 2 [.small 2, .small 59, .small 113]]⟩,
  ⟨151, 163, [.small 163, .lucas 24611 13 [.small 2, .small 5, .small 23, .small 107]]⟩,
  ⟨157, 163, [.small 163, .lucas 25589 2 [.small 2, .lucas 6397 2 [.small 2, .small 3, .small 13, .small 41]]]⟩,
  ⟨163, 181, [.small 181, .lucas 29501 2 [.small 2, .small 5, .small 59]]⟩,
  ⟨167, 227, [.small 227, .lucas 37907 2 [.small 2, .small 11, .lucas 1723 3 [.small 2, .small 3, .small 7, .small 41]]]⟩,
  ⟨173, 173, [.small 173, .lucas 29927 5 [.small 2, .small 13, .lucas 1151 17 [.small 2, .small 5, .small 23]]]⟩,
  ⟨179, 251, [.small 251, .lucas 44927 7 [.small 2, .small 7, .lucas 3209 3 [.small 2, .small 401]]]⟩,
  ⟨181, 199, [.small 199, .lucas 36017 3 [.small 2, .lucas 2251 7 [.small 2, .small 3, .small 5]]]⟩,
  ⟨191, 191, [.small 191, .lucas 36479 7 [.small 2, .small 13, .small 23, .small 61]]⟩,
  ⟨193, 223, [.small 223, .lucas 43037 2 [.small 2, .small 7, .small 29, .small 53]]⟩,
  ⟨197, 257, [.small 257, .lucas 50627 2 [.small 2, .small 17, .lucas 1489 14 [.small 2, .small 3, .small 31]]]⟩,
  ⟨199, 229, [.small 229, .lucas 45569 3 [.small 2, .small 89]]⟩,
  ⟨211, 211, [.small 211, .lucas 44519 13 [.small 2, .lucas 22259 2 [.small 2, .small 31, .small 359]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence2 : Evidence 137 86 15 group2 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group3 : List Row := [
  ⟨223, 223, [.small 223, .lucas 49727 5 [.small 2, .small 23, .small 47]]⟩,
  ⟨227, 233, [.small 233, .lucas 52889 3 [.small 2, .small 11, .small 601]]⟩,
  ⟨229, 271, [.small 271, .lucas 62057 3 [.small 2, .lucas 7757 2 [.small 2, .small 7, .small 277]]]⟩,
  ⟨233, 233, [.small 233, .lucas 54287 5 [.small 2, .lucas 27143 5 [.small 2, .small 41, .small 331]]]⟩,
  ⟨239, 239, [.small 239, .lucas 57119 19 [.small 2, .lucas 28559 11 [.small 2, .small 109, .small 131]]]⟩,
  ⟨241, 271, [.small 271, .lucas 65309 2 [.small 2, .small 29, .small 563]]⟩,
  ⟨251, 281, [.small 281, .lucas 70529 3 [.small 2, .small 19, .small 29]]⟩,
  ⟨257, 257, [.small 257, .lucas 66047 5 [.small 2, .lucas 33023 5 [.small 2, .small 11, .small 19, .small 79]]]⟩,
  ⟨263, 443, [.small 443, .lucas 116507 2 [.small 2, .small 13, .lucas 4481 3 [.small 2, .small 5, .small 7]]]⟩,
  ⟨269, 389, [.small 389, .lucas 104639 13 [.small 2, .small 113, .small 463]]⟩,
  ⟨271, 373, [.small 373, .lucas 101081 6 [.small 2, .small 5, .small 7, .small 19]]⟩,
  ⟨277, 307, [.small 307, .lucas 85037 2 [.small 2, .small 7, .lucas 3037 2 [.small 2, .small 3, .small 11, .small 23]]]⟩,
  ⟨281, 353, [.small 353, .lucas 99191 11 [.small 2, .small 5, .small 7, .small 13, .small 109]]⟩,
  ⟨283, 337, [.small 337, .lucas 95369 3 [.small 2, .small 7, .small 13, .small 131]]⟩,
  ⟨293, 293, [.small 293, .lucas 85847 5 [.small 2, .lucas 42923 2 [.small 2, .small 11, .lucas 1951 3 [.small 2, .small 3, .small 5, .small 13]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence3 : Evidence 223 84 15 group3 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group4 : List Row := [
  ⟨307, 337, [.small 337, .lucas 103457 3 [.small 2, .small 53, .small 61]]⟩,
  ⟨311, 389, [.small 389, .lucas 120977 3 [.small 2, .lucas 7561 13 [.small 2, .small 3, .small 5, .small 7]]]⟩,
  ⟨313, 313, [.small 313, .lucas 97967 5 [.small 2, .small 11, .small 61, .small 73]]⟩,
  ⟨317, 389, [.small 389, .lucas 123311 11 [.small 2, .small 5, .small 11, .small 19, .small 59]]⟩,
  ⟨331, 439, [.small 439, .lucas 145307 2 [.small 2, .small 7, .small 97, .small 107]]⟩,
  ⟨337, 337, [.small 337, .lucas 113567 5 [.small 2, .lucas 56783 5 [.small 2, .small 11, .small 29, .small 89]]]⟩,
  ⟨347, 353, [.small 353, .lucas 122489 3 [.small 2, .small 61, .small 251]]⟩,
  ⟨349, 457, [.small 457, .lucas 159491 2 [.small 2, .small 5, .small 41, .small 389]]⟩,
  ⟨353, 383, [.small 383, .lucas 135197 2 [.small 2, .small 73, .small 463]]⟩,
  ⟨359, 359, [.small 359, .lucas 128879 7 [.small 2, .lucas 64439 7 [.small 2, .small 11, .small 29, .small 101]]]⟩,
  ⟨367, 373, [.small 373, .lucas 136889 3 [.small 2, .small 71, .small 241]]⟩,
  ⟨373, 397, [.small 397, .lucas 148079 7 [.small 2, .small 7, .lucas 1511 11 [.small 2, .small 5, .small 151]]]⟩,
  ⟨379, 409, [.small 409, .lucas 155009 3 [.small 2, .small 7, .small 173]]⟩,
  ⟨383, 443, [.small 443, .lucas 169667 2 [.small 2, .small 7, .lucas 12119 7 [.small 2, .small 73, .small 83]]]⟩,
  ⟨389, 419, [.small 419, .lucas 162989 2 [.small 2, .small 7, .lucas 5821 6 [.small 2, .small 3, .small 5, .small 97]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence4 : Evidence 307 90 15 group4 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group5 : List Row := [
  ⟨397, 439, [.small 439, .lucas 174281 3 [.small 2, .small 5, .lucas 4357 2 [.small 2, .small 3, .small 11]]]⟩,
  ⟨401, 431, [.small 431, .lucas 172829 2 [.small 2, .lucas 43207 3 [.small 2, .small 3, .small 19, .small 379]]]⟩,
  ⟨409, 439, [.small 439, .lucas 179549 2 [.small 2, .lucas 44887 5 [.small 2, .small 3, .lucas 7481 6 [.small 2, .small 5, .small 11, .small 17]]]]⟩,
  ⟨419, 479, [.small 479, .lucas 200699 2 [.small 2, .small 23, .lucas 4363 2 [.small 2, .small 3, .small 727]]]⟩,
  ⟨421, 421, [.small 421, .lucas 177239 17 [.small 2, .small 23, .lucas 3853 2 [.small 2, .small 3, .small 107]]]⟩,
  ⟨431, 461, [.small 461, .lucas 198689 3 [.small 2, .small 7, .small 887]]⟩,
  ⟨433, 487, [.small 487, .lucas 210869 2 [.small 2, .small 7, .small 17, .small 443]]⟩,
  ⟨439, 487, [.small 487, .lucas 213791 13 [.small 2, .small 5, .lucas 21379 2 [.small 2, .small 3, .small 7, .small 509]]]⟩,
  ⟨443, 443, [.small 443, .lucas 196247 5 [.small 2, .lucas 98123 2 [.small 2, .small 71, .small 691]]]⟩,
  ⟨449, 449, [.small 449, .lucas 201599 13 [.small 2, .lucas 100799 17 [.small 2, .small 101, .small 499]]]⟩,
  ⟨457, 487, [.small 487, .lucas 222557 2 [.small 2, .lucas 55639 3 [.small 2, .small 3, .small 11, .small 281]]]⟩,
  ⟨461, 599, [.small 599, .lucas 276137 3 [.small 2, .small 7, .lucas 4931 6 [.small 2, .small 5, .small 17, .small 29]]]⟩,
  ⟨463, 487, [.small 487, .lucas 225479 7 [.small 2, .small 11, .small 37, .small 277]]⟩,
  ⟨467, 467, [.small 467, .lucas 218087 5 [.small 2, .small 11, .small 23, .small 431]]⟩,
  ⟨479, 509, [.small 509, .lucas 243809 3 [.small 2, .small 19, .small 401]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence5 : Evidence 397 90 15 group5 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group6 : List Row := [
  ⟨487, 499, [.small 499, .lucas 243011 2 [.small 2, .small 5, .small 19, .lucas 1279 3 [.small 2, .small 3, .small 71]]]⟩,
  ⟨491, 491, [.small 491, .lucas 241079 11 [.small 2, .lucas 120539 2 [.small 2, .small 11, .lucas 5479 3 [.small 2, .small 3, .small 11, .small 83]]]]⟩,
  ⟨499, 571, [.small 571, .lucas 284927 5 [.small 2, .small 109, .lucas 1307 2 [.small 2, .small 653]]]⟩,
  ⟨503, 587, [.small 587, .lucas 295259 2 [.small 2, .lucas 147629 2 [.small 2, .small 13, .small 17, .small 167]]]⟩,
  ⟨509, 557, [.small 557, .lucas 283511 13 [.small 2, .small 5, .lucas 28351 6 [.small 2, .small 3, .small 5, .small 7]]]⟩,
  ⟨521, 593, [.small 593, .lucas 308951 11 [.small 2, .small 5, .small 37, .small 167]]⟩,
  ⟨523, 523, [.small 523, .lucas 273527 5 [.small 2, .small 11, .lucas 12433 13 [.small 2, .small 3, .small 7, .small 37]]]⟩,
  ⟨541, 541, [.small 541, .lucas 292679 7 [.small 2, .small 61, .lucas 2399 11 [.small 2, .small 11, .small 109]]]⟩,
  ⟨547, 577, [.small 577, .lucas 315617 3 [.small 2, .small 7, .lucas 1409 3 [.small 2, .small 11]]]⟩,
  ⟨557, 563, [.small 563, .lucas 313589 2 [.small 2, .small 11, .lucas 7127 5 [.small 2, .small 7, .small 509]]]⟩,
  ⟨563, 593, [.small 593, .lucas 333857 3 [.small 2, .lucas 10433 3 [.small 2, .small 163]]]⟩,
  ⟨569, 569, [.small 569, .lucas 323759 7 [.small 2, .lucas 161879 7 [.small 2, .small 29, .lucas 2791 6 [.small 2, .small 3, .small 5, .small 31]]]]⟩,
  ⟨571, 601, [.small 601, .lucas 343169 6 [.small 2, .small 7, .small 383]]⟩,
  ⟨577, 607, [.small 607, .lucas 350237 2 [.small 2, .lucas 87559 3 [.small 2, .small 3, .lucas 14593 5 [.small 2, .small 3, .small 19]]]]⟩,
  ⟨587, 587, [.small 587, .lucas 344567 5 [.small 2, .lucas 172283 5 [.small 2, .small 11, .small 41, .small 191]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence6 : Evidence 487 106 15 group6 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group7 : List Row := [
  ⟨593, 653, [.small 653, .lucas 387227 2 [.small 2, .small 7, .small 17, .lucas 1627 3 [.small 2, .small 3, .small 271]]]⟩,
  ⟨599, 617, [.small 617, .lucas 369581 3 [.small 2, .small 5, .small 17, .lucas 1087 3 [.small 2, .small 3, .small 181]]]⟩,
  ⟨601, 613, [.small 613, .lucas 368411 2 [.small 2, .small 5, .small 7, .small 19, .small 277]]⟩,
  ⟨607, 607, [.small 607, .lucas 368447 5 [.small 2, .small 13, .small 37, .small 383]]⟩,
  ⟨613, 643, [.small 643, .lucas 394157 2 [.small 2, .small 7, .lucas 2011 3 [.small 2, .small 3, .small 5, .small 67]]]⟩,
  ⟨617, 647, [.small 647, .lucas 399197 2 [.small 2, .small 7, .small 53, .small 269]]⟩,
  ⟨619, 691, [.small 691, .lucas 427727 5 [.small 2, .small 13, .lucas 16451 7 [.small 2, .small 5, .small 7, .small 47]]]⟩,
  ⟨631, 643, [.small 643, .lucas 405731 2 [.small 2, .small 5, .small 13, .lucas 3121 7 [.small 2, .small 3, .small 5, .small 13]]]⟩,
  ⟨641, 773, [.small 773, .lucas 495491 2 [.small 2, .small 5, .lucas 49549 6 [.small 2, .small 3, .lucas 4129 13 [.small 2, .small 3, .small 43]]]]⟩,
  ⟨643, 673, [.small 673, .lucas 432737 3 [.small 2, .lucas 13523 2 [.small 2, .lucas 6761 3 [.small 2, .small 5, .small 13]]]]⟩,
  ⟨647, 677, [.small 677, .lucas 438017 3 [.small 2, .small 29, .small 59]]⟩,
  ⟨653, 653, [.small 653, .lucas 426407 5 [.small 2, .lucas 213203 2 [.small 2, .small 11, .small 881]]]⟩,
  ⟨659, 677, [.small 677, .lucas 446141 2 [.small 2, .small 5, .lucas 22307 2 [.small 2, .small 19, .small 587]]]⟩,
  ⟨661, 709, [.small 709, .lucas 468647 5 [.small 2, .lucas 234323 2 [.small 2, .small 11, .lucas 10651 7 [.small 2, .small 3, .small 5, .small 71]]]]⟩,
  ⟨673, 691, [.small 691, .lucas 465041 3 [.small 2, .small 5, .lucas 5813 2 [.small 2, .lucas 1453 2 [.small 2, .small 3, .small 11]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence7 : Evidence 593 84 15 group7 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group8 : List Row := [
  ⟨677, 677, [.small 677, .lucas 458327 5 [.small 2, .small 11, .small 83, .small 251]]⟩,
  ⟨683, 941, [.small 941, .lucas 642701 3 [.small 2, .small 5, .lucas 6427 3 [.small 2, .small 3, .small 7, .small 17]]]⟩,
  ⟨691, 733, [.small 733, .lucas 506501 2 [.small 2, .small 5, .small 1013]]⟩,
  ⟨701, 719, [.small 719, .lucas 504017 3 [.small 2, .small 17, .small 109]]⟩,
  ⟨709, 739, [.small 739, .lucas 523949 2 [.small 2, .lucas 130987 5 [.small 2, .small 3, .small 19, .small 383]]]⟩,
  ⟨719, 719, [.small 719, .lucas 516959 7 [.small 2, .small 13, .small 59, .small 337]]⟩,
  ⟨727, 727, [.small 727, .lucas 528527 5 [.small 2, .lucas 264263 5 [.small 2, .small 71, .lucas 1861 2 [.small 2, .small 3, .small 5, .small 31]]]]⟩,
  ⟨733, 733, [.small 733, .lucas 537287 5 [.small 2, .lucas 268643 2 [.small 2, .small 11, .lucas 12211 2 [.small 2, .small 3, .small 5, .small 11, .small 37]]]]⟩,
  ⟨739, 757, [.small 757, .lucas 559421 2 [.small 2, .small 5, .small 83, .small 337]]⟩,
  ⟨743, 743, [.small 743, .lucas 552047 5 [.small 2, .small 11, .small 23, .lucas 1091 2 [.small 2, .small 5, .small 109]]]⟩,
  ⟨751, 751, [.small 751, .lucas 563999 7 [.small 2, .small 73, .lucas 3863 5 [.small 2, .lucas 1931 2 [.small 2, .small 5, .small 193]]]]⟩,
  ⟨757, 757, [.small 757, .lucas 573047 5 [.small 2, .small 181, .lucas 1583 5 [.small 2, .small 7, .small 113]]]⟩,
  ⟨761, 761, [.small 761, .lucas 579119 7 [.small 2, .lucas 289559 7 [.small 2, .lucas 144779 2 [.small 2, .small 191, .small 379]]]]⟩,
  ⟨769, 829, [.small 829, .lucas 637499 2 [.small 2, .lucas 318749 2 [.small 2, .lucas 79687 3 [.small 2, .small 3, .small 19, .small 233]]]]⟩,
  ⟨773, 797, [.small 797, .lucas 616079 7 [.small 2, .small 23, .small 59, .small 227]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence8 : Evidence 677 110 15 group8 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group9 : List Row := [
  ⟨787, 859, [.small 859, .lucas 676031 11 [.small 2, .small 5, .small 67, .small 1009]]⟩,
  ⟨797, 797, [.small 797, .lucas 635207 5 [.small 2, .small 11, .small 13, .lucas 2221 2 [.small 2, .small 3, .small 5, .small 37]]]⟩,
  ⟨809, 839, [.small 839, .lucas 678749 2 [.small 2, .small 7, .lucas 3463 3 [.small 2, .small 3, .small 577]]]⟩,
  ⟨811, 811, [.small 811, .lucas 657719 17 [.small 2, .small 47, .lucas 6997 5 [.small 2, .small 3, .small 11, .small 53]]]⟩,
  ⟨821, 1091, [.lucas 1091 2 [.small 2, .small 5, .small 109], .lucas 895709 2 [.small 2, .small 11, .lucas 20357 2 [.small 2, .small 7, .small 727]]]⟩,
  ⟨823, 853, [.small 853, .lucas 702017 3 [.small 2, .small 7, .lucas 1567 3 [.small 2, .small 3, .small 29]]]⟩,
  ⟨827, 839, [.small 839, .lucas 693851 2 [.small 2, .small 5, .lucas 13877 2 [.small 2, .lucas 3469 2 [.small 2, .small 3, .small 17]]]]⟩,
  ⟨829, 859, [.small 859, .lucas 712109 2 [.small 2, .small 53, .lucas 3359 11 [.small 2, .small 23, .small 73]]]⟩,
  ⟨839, 911, [.small 911, .lucas 764327 5 [.small 2, .lucas 382163 6 [.small 2, .small 11, .small 29, .small 599]]]⟩,
  ⟨853, 883, [.small 883, .lucas 753197 2 [.small 2, .lucas 188299 2 [.small 2, .small 3, .small 11, .small 317]]]⟩,
  ⟨857, 929, [.small 929, .lucas 796151 11 [.small 2, .small 5, .lucas 15923 2 [.small 2, .small 19, .small 419]]]⟩,
  ⟨859, 877, [.small 877, .lucas 753341 2 [.small 2, .small 5, .small 7, .lucas 5381 3 [.small 2, .small 5, .small 269]]]⟩,
  ⟨863, 863, [.small 863, .lucas 744767 5 [.small 2, .small 11, .small 97, .small 349]]⟩,
  ⟨877, 937, [.small 937, .lucas 821747 2 [.small 2, .small 17, .lucas 24169 11 [.small 2, .small 3, .small 19, .small 53]]]⟩,
  ⟨881, 881, [.small 881, .lucas 776159 13 [.small 2, .small 23, .small 47, .small 359]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence9 : Evidence 787 96 15 group9 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group10 : List Row := [
  ⟨883, 907, [.small 907, .lucas 800879 7 [.small 2, .small 13, .lucas 30803 2 [.small 2, .lucas 15401 6 [.small 2, .small 5, .small 7, .small 11]]]]⟩,
  ⟨887, 953, [.small 953, .lucas 845309 2 [.small 2, .small 17, .small 31, .small 401]]⟩,
  ⟨907, 937, [.small 937, .lucas 849857 3 [.small 2, .small 7, .small 271]]⟩,
  ⟨911, 941, [.small 941, .lucas 857249 3 [.small 2, .small 7, .small 43, .small 89]]⟩,
  ⟨919, 1087, [.lucas 1087 3 [.small 2, .small 3, .small 181], .lucas 998951 7 [.small 2, .small 5, .lucas 19979 2 [.small 2, .small 7, .lucas 1427 2 [.small 2, .small 23, .small 31]]]]⟩,
  ⟨929, 1061, [.lucas 1061 2 [.small 2, .small 5, .small 53], .lucas 985667 2 [.small 2, .small 11, .lucas 4073 3 [.small 2, .small 509]]]⟩,
  ⟨937, 997, [.small 997, .lucas 934187 2 [.small 2, .small 11, .lucas 42463 3 [.small 2, .small 3, .small 7, .small 337]]]⟩,
  ⟨941, 953, [.small 953, .lucas 896771 2 [.small 2, .small 5, .small 7, .small 23, .small 557]]⟩,
  ⟨947, 977, [.small 977, .lucas 925217 3 [.small 2, .small 29, .small 997]]⟩,
  ⟨953, 983, [.small 983, .lucas 936797 2 [.small 2, .small 7, .lucas 33457 10 [.small 2, .small 3, .small 17, .small 41]]]⟩,
  ⟨967, 997, [.small 997, .lucas 964097 5 [.small 2, .small 7, .small 269]]⟩,
  ⟨971, 983, [.small 983, .lucas 954491 2 [.small 2, .small 5, .small 31, .lucas 3079 6 [.small 2, .small 3, .small 19]]]⟩,
  ⟨977, 983, [.small 983, .lucas 960389 3 [.small 2, .small 11, .small 13, .small 23, .small 73]]⟩,
  ⟨983, 1031, [.lucas 1031 14 [.small 2, .small 5, .small 103], .lucas 1013471 7 [.small 2, .small 5, .lucas 101347 2 [.small 2, .small 3, .small 7, .small 19, .small 127]]]⟩,
  ⟨991, 1009, [.small 1009, .lucas 999917 2 [.small 2, .small 457, .small 547]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence10 : Evidence 883 114 15 group10 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group11 : List Row := [
  ⟨997, 1009, [.small 1009, .lucas 1005971 2 [.small 2, .small 5, .small 7, .lucas 2053 2 [.small 2, .small 3, .small 19]]]⟩,
  ⟨1009, 1117, [.lucas 1117 2 [.small 2, .small 3, .small 31], .lucas 1127051 2 [.small 2, .small 5, .lucas 22541 3 [.small 2, .small 5, .small 7, .small 23]]]⟩,
  ⟨1013, 1013, [.small 1013, .lucas 1026167 5 [.small 2, .lucas 513083 2 [.small 2, .lucas 256541 3 [.small 2, .small 5, .small 101, .small 127]]]]⟩,
  ⟨1019, 1091, [.lucas 1091 2 [.small 2, .small 5, .small 109], .lucas 1111727 5 [.small 2, .small 7, .small 11, .lucas 7219 2 [.small 2, .small 3, .small 401]]]⟩,
  ⟨1021, 1021, [.small 1021, .lucas 1042439 13 [.small 2, .small 37, .lucas 14087 5 [.small 2, .lucas 7043 2 [.small 2, .small 7, .small 503]]]]⟩,
  ⟨1031, 1061, [.lucas 1061 2 [.small 2, .small 5, .small 53], .lucas 1093889 3 [.small 2, .lucas 4273 5 [.small 2, .small 3, .small 89]]]⟩,
  ⟨1033, 1051, [.lucas 1051 7 [.small 2, .small 3, .small 5, .small 7], .lucas 1085681 3 [.small 2, .small 5, .small 41, .small 331]]⟩,
  ⟨1039, 1087, [.lucas 1087 3 [.small 2, .small 3, .small 181], .lucas 1129391 7 [.small 2, .small 5, .lucas 112939 10 [.small 2, .small 3, .small 7, .lucas 2689 19 [.small 2, .small 3, .small 7]]]]⟩,
  ⟨1049, 1109, [.lucas 1109 2 [.small 2, .small 277], .lucas 1163339 2 [.small 2, .small 11, .lucas 52879 3 [.small 2, .small 3, .small 7, .lucas 1259 2 [.small 2, .small 17, .small 37]]]]⟩,
  ⟨1051, 1051, [.lucas 1051 7 [.small 2, .small 3, .small 5, .small 7], .lucas 1104599 11 [.small 2, .small 11, .small 23, .small 37, .small 59]]⟩,
  ⟨1061, 1109, [.lucas 1109 2 [.small 2, .small 277], .lucas 1176647 5 [.small 2, .small 29, .lucas 20287 5 [.small 2, .small 3, .small 7, .small 23]]]⟩,
  ⟨1063, 1093, [.lucas 1093 5 [.small 2, .small 3, .small 7, .small 13], .lucas 1161857 3 [.small 2, .small 29, .small 313]]⟩,
  ⟨1069, 1069, [.lucas 1069 6 [.small 2, .small 3, .small 89], .lucas 1142759 7 [.small 2, .small 47, .lucas 12157 2 [.small 2, .small 3, .small 1013]]]⟩,
  ⟨1087, 1123, [.lucas 1123 2 [.small 2, .small 3, .small 11, .small 17], .lucas 1220699 2 [.small 2, .small 139, .lucas 4391 14 [.small 2, .small 5, .small 439]]]⟩,
  ⟨1091, 1091, [.lucas 1091 2 [.small 2, .small 5, .small 109], .lucas 1190279 17 [.small 2, .lucas 595139 2 [.small 2, .small 29, .small 31, .small 331]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence11 : Evidence 997 96 15 group11 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group12 : List Row := [
  ⟨1093, 1123, [.lucas 1123 2 [.small 2, .small 3, .small 11, .small 17], .lucas 1227437 2 [.small 2, .small 7, .small 59, .small 743]]⟩,
  ⟨1097, 1187, [.lucas 1187 2 [.small 2, .small 593], .lucas 1302137 3 [.small 2, .small 11, .lucas 14797 2 [.small 2, .small 3, .small 137]]]⟩,
  ⟨1103, 1277, [.lucas 1277 2 [.small 2, .small 11, .small 29], .lucas 1408529 6 [.small 2, .small 11, .small 53, .small 151]]⟩,
  ⟨1109, 1217, [.lucas 1217 3 [.small 2, .small 19], .lucas 1349651 6 [.small 2, .small 5, .lucas 26993 3 [.small 2, .small 7, .small 241]]]⟩,
  ⟨1117, 1153, [.lucas 1153 5 [.small 2, .small 3], .lucas 1287899 2 [.small 2, .lucas 643949 2 [.small 2, .small 19, .small 37, .small 229]]]⟩,
  ⟨1123, 1153, [.lucas 1153 5 [.small 2, .small 3], .lucas 1294817 3 [.small 2, .small 43, .small 941]]⟩,
  ⟨1129, 1231, [.lucas 1231 3 [.small 2, .small 3, .small 5, .small 41], .lucas 1389797 2 [.small 2, .small 29, .lucas 11981 2 [.small 2, .small 5, .small 599]]]⟩,
  ⟨1151, 1181, [.lucas 1181 7 [.small 2, .small 5, .small 59], .lucas 1359329 3 [.small 2, .small 107, .small 397]]⟩,
  ⟨1153, 1153, [.lucas 1153 5 [.small 2, .small 3], .lucas 1329407 5 [.small 2, .small 13, .lucas 51131 6 [.small 2, .small 5, .lucas 5113 19 [.small 2, .small 3, .small 71]]]]⟩,
  ⟨1163, 1181, [.lucas 1181 7 [.small 2, .small 5, .small 59], .lucas 1373501 2 [.small 2, .small 5, .small 41, .small 67]]⟩,
  ⟨1171, 1279, [.lucas 1279 3 [.small 2, .small 3, .small 71], .lucas 1497707 2 [.small 2, .small 7, .lucas 106979 2 [.small 2, .small 89, .small 601]]]⟩,
  ⟨1181, 1439, [.lucas 1439 7 [.small 2, .small 719], .lucas 1699457 3 [.small 2, .small 11, .small 17, .small 71]]⟩,
  ⟨1187, 1319, [.lucas 1319 13 [.small 2, .small 659], .lucas 1565651 2 [.small 2, .small 5, .small 173, .small 181]]⟩,
  ⟨1193, 1367, [.lucas 1367 5 [.small 2, .small 683], .lucas 1630829 2 [.small 2, .lucas 407707 3 [.small 2, .small 3, .small 13, .lucas 5227 2 [.small 2, .small 3, .small 13, .small 67]]]]⟩,
  ⟨1201, 1231, [.lucas 1231 3 [.small 2, .small 3, .small 5, .small 41], .lucas 1478429 2 [.small 2, .small 7, .small 19, .small 397]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence12 : Evidence 1093 120 15 group12 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group13 : List Row := [
  ⟨1213, 1237, [.lucas 1237 2 [.small 2, .small 3, .small 103], .lucas 1500479 7 [.small 2, .small 7, .small 61, .small 251]]⟩,
  ⟨1217, 1229, [.lucas 1229 2 [.small 2, .small 307], .lucas 1495691 2 [.small 2, .small 5, .small 7, .small 23, .small 929]]⟩,
  ⟨1223, 1223, [.lucas 1223 5 [.small 2, .small 13, .small 47], .lucas 1495727 5 [.small 2, .lucas 747863 5 [.small 2, .small 179, .lucas 2089 7 [.small 2, .small 3, .small 29]]]]⟩,
  ⟨1229, 1277, [.lucas 1277 2 [.small 2, .small 11, .small 29], .lucas 1569431 13 [.small 2, .small 5, .lucas 156943 3 [.small 2, .small 3, .lucas 8719 3 [.small 2, .small 3, .lucas 1453 2 [.small 2, .small 3, .small 11]]]]]⟩,
  ⟨1231, 1231, [.lucas 1231 3 [.small 2, .small 3, .small 5, .small 41], .lucas 1515359 23 [.small 2, .small 13, .small 167, .small 349]]⟩,
  ⟨1237, 1303, [.lucas 1303 6 [.small 2, .small 3, .small 7, .small 31], .lucas 1611809 3 [.small 2, .small 11, .small 19, .small 241]]⟩,
  ⟨1249, 1279, [.lucas 1279 3 [.small 2, .small 3, .small 71], .lucas 1597469 2 [.small 2, .small 61, .lucas 6547 2 [.small 2, .small 3, .lucas 1091 2 [.small 2, .small 5, .small 109]]]]⟩,
  ⟨1259, 1289, [.lucas 1289 6 [.small 2, .small 7, .small 23], .lucas 1622849 3 [.small 2, .lucas 25357 2 [.small 2, .small 3, .lucas 2113 5 [.small 2, .small 3, .small 11]]]]⟩,
  ⟨1277, 1427, [.lucas 1427 2 [.small 2, .small 23, .small 31], .lucas 1822277 2 [.small 2, .small 103, .lucas 4423 3 [.small 2, .small 3, .small 11, .small 67]]]⟩,
  ⟨1279, 1327, [.lucas 1327 3 [.small 2, .small 3, .small 13, .small 17], .lucas 1697231 7 [.small 2, .small 5, .small 89, .lucas 1907 2 [.small 2, .small 953]]]⟩,
  ⟨1283, 1307, [.lucas 1307 2 [.small 2, .small 653], .lucas 1676879 7 [.small 2, .small 7, .small 71, .small 241]]⟩,
  ⟨1289, 1289, [.lucas 1289 6 [.small 2, .small 7, .small 23], .lucas 1661519 13 [.small 2, .small 61, .lucas 13619 2 [.small 2, .small 11, .small 619]]]⟩,
  ⟨1291, 1321, [.lucas 1321 13 [.small 2, .small 3, .small 5, .small 11], .lucas 1705409 3 [.small 2, .lucas 26647 3 [.small 2, .small 3, .lucas 4441 21 [.small 2, .small 3, .small 5, .small 37]]]]⟩,
  ⟨1297, 1297, [.lucas 1297 10 [.small 2, .small 3], .lucas 1682207 5 [.small 2, .lucas 841103 5 [.small 2, .lucas 420551 17 [.small 2, .small 5, .small 13, .small 647]]]]⟩,
  ⟨1301, 1373, [.lucas 1373 2 [.small 2, .small 7], .lucas 1786271 7 [.small 2, .small 5, .lucas 178627 3 [.small 2, .small 3, .small 7, .lucas 4253 2 [.small 2, .lucas 1063 3 [.small 2, .small 3, .small 59]]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence13 : Evidence 1213 90 15 group13 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group14 : List Row := [
  ⟨1303, 1321, [.lucas 1321 13 [.small 2, .small 3, .small 5, .small 11], .lucas 1721261 2 [.small 2, .small 5, .small 89, .small 967]]⟩,
  ⟨1307, 1307, [.lucas 1307 2 [.small 2, .small 653], .lucas 1708247 5 [.small 2, .lucas 854123 2 [.small 2, .small 61, .lucas 7001 3 [.small 2, .small 5, .small 7]]]]⟩,
  ⟨1319, 1427, [.lucas 1427 2 [.small 2, .small 23, .small 31], .lucas 1882211 6 [.small 2, .small 5, .small 11, .small 71, .small 241]]⟩,
  ⟨1321, 1321, [.lucas 1321 13 [.small 2, .small 3, .small 5, .small 11], .lucas 1745039 7 [.small 2, .small 71, .lucas 12289 11 [.small 2, .small 3]]]⟩,
  ⟨1327, 1483, [.lucas 1483 2 [.small 2, .small 3, .small 13, .small 19], .lucas 1967939 2 [.small 2, .small 7, .small 43, .small 467]]⟩,
  ⟨1361, 1523, [.lucas 1523 2 [.small 2, .small 761], .lucas 2072801 3 [.small 2, .small 5, .lucas 2591 7 [.small 2, .small 5, .small 7, .small 37]]]⟩,
  ⟨1367, 1367, [.lucas 1367 5 [.small 2, .small 683], .lucas 1868687 5 [.small 2, .lucas 934343 5 [.small 2, .lucas 467171 2 [.small 2, .small 5, .small 11, .small 31, .small 137]]]]⟩,
  ⟨1373, 1511, [.lucas 1511 11 [.small 2, .small 5, .small 151], .lucas 2074601 3 [.small 2, .small 5, .small 11, .small 23, .small 41]]⟩,
  ⟨1381, 1399, [.lucas 1399 13 [.small 2, .small 3, .small 233], .lucas 1932017 3 [.small 2, .small 17, .lucas 7103 5 [.small 2, .small 53, .small 67]]]⟩,
  ⟨1399, 1627, [.lucas 1627 3 [.small 2, .small 3, .small 271], .lucas 2276171 2 [.small 2, .small 5, .small 13, .lucas 17509 2 [.small 2, .small 3, .lucas 1459 3 [.small 2, .small 3]]]]⟩,
  ⟨1409, 1409, [.lucas 1409 3 [.small 2, .small 11], .lucas 1985279 7 [.small 2, .small 107, .lucas 9277 5 [.small 2, .small 3, .small 773]]]⟩,
  ⟨1423, 1453, [.lucas 1453 2 [.small 2, .small 3, .small 11], .lucas 2067617 3 [.small 2, .lucas 64613 2 [.small 2, .small 29, .small 557]]]⟩,
  ⟨1427, 1493, [.lucas 1493 2 [.small 2, .small 373], .lucas 2130509 2 [.small 2, .small 17, .small 19, .small 97]]⟩,
  ⟨1429, 1429, [.lucas 1429 6 [.small 2, .small 3, .small 7, .small 17], .lucas 2042039 31 [.small 2, .lucas 1021019 2 [.small 2, .small 61, .lucas 8369 3 [.small 2, .small 523]]]]⟩,
  ⟨1433, 1583, [.lucas 1583 5 [.small 2, .small 7, .small 113], .lucas 2268437 2 [.small 2, .small 701, .small 809]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence14 : Evidence 1303 136 15 group14 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group15 : List Row := [
  ⟨1439, 1559, [.lucas 1559 19 [.small 2, .small 19, .small 41], .lucas 2243399 7 [.small 2, .lucas 1121699 2 [.small 2, .small 43, .lucas 13043 2 [.small 2, .lucas 6521 6 [.small 2, .small 5, .small 163]]]]]⟩,
  ⟨1447, 1447, [.lucas 1447 3 [.small 2, .small 3, .small 241], .lucas 2093807 5 [.small 2, .small 11, .small 13, .lucas 7321 7 [.small 2, .small 3, .small 5, .small 61]]]⟩,
  ⟨1451, 1511, [.lucas 1511 11 [.small 2, .small 5, .small 151], .lucas 2192459 2 [.small 2, .small 29, .small 103, .small 367]]⟩,
  ⟨1453, 1471, [.lucas 1471 6 [.small 2, .small 3, .small 5, .small 7], .lucas 2137361 3 [.small 2, .small 5, .lucas 26717 2 [.small 2, .lucas 6679 7 [.small 2, .small 3, .small 7, .small 53]]]]⟩,
  ⟨1459, 1597, [.lucas 1597 11 [.small 2, .small 3, .small 7, .small 19], .lucas 2330021 13 [.small 2, .small 5, .small 7, .small 11, .small 17, .small 89]]⟩,
  ⟨1471, 1489, [.lucas 1489 14 [.small 2, .small 3, .small 31], .lucas 2190317 2 [.small 2, .small 59, .lucas 9281 3 [.small 2, .small 5, .small 29]]]⟩,
  ⟨1481, 1511, [.lucas 1511 11 [.small 2, .small 5, .small 151], .lucas 2237789 2 [.small 2, .small 7, .small 229, .small 349]]⟩,
  ⟨1483, 1543, [.lucas 1543 5 [.small 2, .small 3, .small 257], .lucas 2288267 2 [.small 2, .small 359, .lucas 3187 2 [.small 2, .small 3, .small 59]]]⟩,
  ⟨1487, 1493, [.lucas 1493 2 [.small 2, .small 373], .lucas 2220089 3 [.small 2, .small 13, .lucas 21347 2 [.small 2, .small 13, .small 821]]]⟩,
  ⟨1489, 1531, [.lucas 1531 2 [.small 2, .small 3, .small 5, .small 17], .lucas 2279657 3 [.small 2, .lucas 284957 2 [.small 2, .small 7, .lucas 10177 7 [.small 2, .small 3, .small 53]]]]⟩,
  ⟨1493, 1571, [.lucas 1571 2 [.small 2, .small 5, .small 157], .lucas 2345501 2 [.small 2, .small 5, .lucas 4691 2 [.small 2, .small 5, .small 7, .small 67]]]⟩,
  ⟨1499, 1499, [.lucas 1499 2 [.small 2, .small 7, .small 107], .lucas 2246999 17 [.small 2, .small 13, .lucas 86423 5 [.small 2, .small 7, .lucas 6173 2 [.small 2, .lucas 1543 5 [.small 2, .small 3, .small 257]]]]]⟩,
  ⟨1511, 1523, [.lucas 1523 2 [.small 2, .small 761], .lucas 2301251 2 [.small 2, .small 5, .small 7, .small 263]]⟩,
  ⟨1523, 1553, [.lucas 1553 3 [.small 2, .small 97], .lucas 2365217 3 [.small 2, .small 7, .lucas 10559 23 [.small 2, .lucas 5279 7 [.small 2, .small 7, .small 13, .small 29]]]]⟩,
  ⟨1531, 1543, [.lucas 1543 5 [.small 2, .small 3, .small 257], .lucas 2362331 2 [.small 2, .small 5, .small 23, .lucas 10271 7 [.small 2, .small 5, .small 13, .small 79]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence15 : Evidence 1439 104 15 group15 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group16 : List Row := [
  ⟨1543, 1621, [.lucas 1621 2 [.small 2, .small 3, .small 5], .lucas 2501201 6 [.small 2, .small 5, .small 13, .small 37]]⟩,
  ⟨1549, 1549, [.lucas 1549 2 [.small 2, .small 3, .small 43], .lucas 2399399 7 [.small 2, .lucas 1199699 2 [.small 2, .small 19, .small 131, .small 241]]]⟩,
  ⟨1553, 1613, [.lucas 1613 3 [.small 2, .small 13, .small 31], .lucas 2504987 2 [.small 2, .small 11, .small 31, .lucas 3673 5 [.small 2, .small 3, .small 17]]]⟩,
  ⟨1559, 1607, [.lucas 1607 5 [.small 2, .small 11, .small 73], .lucas 2505311 7 [.small 2, .small 5, .small 29, .small 53, .small 163]]⟩,
  ⟨1567, 1567, [.lucas 1567 3 [.small 2, .small 3, .small 29], .lucas 2455487 5 [.small 2, .small 11, .small 239, .small 467]]⟩,
  ⟨1571, 1601, [.lucas 1601 3 [.small 2, .small 5], .lucas 2515169 3 [.small 2, .small 53, .lucas 1483 2 [.small 2, .small 3, .small 13, .small 19]]]⟩,
  ⟨1579, 1609, [.lucas 1609 7 [.small 2, .small 3, .small 67], .lucas 2540609 3 [.small 2, .small 7, .small 53, .small 107]]⟩,
  ⟨1583, 1811, [.lucas 1811 6 [.small 2, .small 5, .small 181], .lucas 2866811 2 [.small 2, .small 5, .small 43, .small 59, .small 113]]⟩,
  ⟨1597, 1597, [.lucas 1597 11 [.small 2, .small 3, .small 7, .small 19], .lucas 2550407 5 [.small 2, .lucas 1275203 2 [.small 2, .lucas 637601 3 [.small 2, .small 5, .small 797]]]]⟩,
  ⟨1601, 1601, [.lucas 1601 3 [.small 2, .small 5], .lucas 2563199 7 [.small 2, .small 11, .small 263, .small 443]]⟩,
  ⟨1607, 1613, [.lucas 1613 3 [.small 2, .small 13, .small 31], .lucas 2592089 3 [.small 2, .lucas 324011 2 [.small 2, .small 5, .lucas 32401 7 [.small 2, .small 3, .small 5]]]]⟩,
  ⟨1609, 1747, [.lucas 1747 2 [.small 2, .small 3, .small 97], .lucas 2810921 3 [.small 2, .small 5, .small 7, .lucas 10039 3 [.small 2, .small 3, .small 7, .small 239]]]⟩,
  ⟨1613, 1667, [.lucas 1667 2 [.small 2, .small 7, .small 17], .lucas 2688869 2 [.small 2, .small 7, .small 13, .small 83, .small 89]]⟩,
  ⟨1619, 1619, [.lucas 1619 2 [.small 2, .small 809], .lucas 2621159 7 [.small 2, .lucas 1310579 2 [.small 2, .lucas 655289 3 [.small 2, .small 101, .small 811]]]]⟩,
  ⟨1621, 1669, [.lucas 1669 2 [.small 2, .small 3, .small 139], .lucas 2705447 5 [.small 2, .small 113, .lucas 11971 10 [.small 2, .small 3, .small 5, .small 7, .small 19]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence16 : Evidence 1543 84 15 group16 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group17 : List Row := [
  ⟨1627, 1699, [.lucas 1699 3 [.small 2, .small 3, .small 283], .lucas 2764271 11 [.small 2, .small 5, .small 31, .small 37, .small 241]]⟩,
  ⟨1637, 1667, [.lucas 1667 2 [.small 2, .small 7, .small 17], .lucas 2728877 2 [.small 2, .lucas 682219 10 [.small 2, .small 3, .small 151, .small 251]]]⟩,
  ⟨1657, 1669, [.lucas 1669 2 [.small 2, .small 3, .small 139], .lucas 2765531 2 [.small 2, .small 5, .lucas 276553 5 [.small 2, .small 3, .small 23, .small 167]]]⟩,
  ⟨1663, 1693, [.lucas 1693 2 [.small 2, .small 3, .small 47], .lucas 2815457 3 [.small 2, .small 7, .lucas 12569 3 [.small 2, .lucas 1571 2 [.small 2, .small 5, .small 157]]]]⟩,
  ⟨1667, 1697, [.lucas 1697 3 [.small 2, .small 53], .lucas 2828897 3 [.small 2, .small 7, .small 73, .small 173]]⟩,
  ⟨1669, 1759, [.lucas 1759 6 [.small 2, .small 3, .small 293], .lucas 2935769 3 [.small 2, .small 11, .small 73, .small 457]]⟩,
  ⟨1693, 1693, [.lucas 1693 2 [.small 2, .small 3, .small 47], .lucas 2866247 5 [.small 2, .lucas 1433123 2 [.small 2, .small 29, .lucas 24709 2 [.small 2, .small 3, .small 29, .small 71]]]]⟩,
  ⟨1697, 1787, [.lucas 1787 2 [.small 2, .small 19, .small 47], .lucas 3032537 3 [.small 2, .small 13, .lucas 2243 2 [.small 2, .small 19, .small 59]]]⟩,
  ⟨1699, 1759, [.lucas 1759 6 [.small 2, .small 3, .small 293], .lucas 2988539 2 [.small 2, .small 7, .lucas 213467 2 [.small 2, .small 11, .small 31, .small 313]]]⟩,
  ⟨1709, 1877, [.lucas 1877 2 [.small 2, .small 7, .small 67], .lucas 3207791 11 [.small 2, .small 5, .small 97, .lucas 3307 2 [.small 2, .small 3, .small 19, .small 29]]]⟩,
  ⟨1721, 1721, [.lucas 1721 3 [.small 2, .small 5, .small 43], .lucas 2961839 11 [.small 2, .small 11, .lucas 12239 13 [.small 2, .small 29, .small 211]]]⟩,
  ⟨1723, 1783, [.lucas 1783 10 [.small 2, .small 3, .small 11], .lucas 3072107 2 [.small 2, .small 239, .lucas 6427 3 [.small 2, .small 3, .small 7, .small 17]]]⟩,
  ⟨1733, 1877, [.lucas 1877 2 [.small 2, .small 7, .small 67], .lucas 3252839 7 [.small 2, .small 19, .lucas 85601 3 [.small 2, .small 5, .small 107]]]⟩,
  ⟨1741, 1741, [.lucas 1741 2 [.small 2, .small 3, .small 5, .small 29], .lucas 3031079 7 [.small 2, .small 23, .small 131, .small 503]]⟩,
  ⟨1747, 1777, [.lucas 1777 5 [.small 2, .small 3, .small 37], .lucas 3104417 3 [.small 2, .small 7, .lucas 13859 2 [.small 2, .small 13, .small 41]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence17 : Evidence 1627 126 15 group17 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group18 : List Row := [
  ⟨1753, 1801, [.lucas 1801 11 [.small 2, .small 3, .small 5], .lucas 3157151 7 [.small 2, .small 5, .small 233, .small 271]]⟩,
  ⟨1759, 1831, [.lucas 1831 3 [.small 2, .small 3, .small 5, .small 61], .lucas 3220727 5 [.small 2, .small 113, .lucas 14251 3 [.small 2, .small 3, .small 5, .small 19]]]⟩,
  ⟨1777, 1873, [.lucas 1873 10 [.small 2, .small 3, .small 13], .lucas 3328319 7 [.small 2, .small 7, .lucas 237737 3 [.small 2, .lucas 29717 2 [.small 2, .small 17, .small 19, .small 23]]]]⟩,
  ⟨1783, 1783, [.lucas 1783 10 [.small 2, .small 3, .small 11], .lucas 3179087 5 [.small 2, .small 433, .lucas 3671 13 [.small 2, .small 5, .small 367]]]⟩,
  ⟨1787, 1823, [.lucas 1823 5 [.small 2, .small 911], .lucas 3257699 2 [.small 2, .small 53, .small 73, .small 421]]⟩,
  ⟨1789, 1861, [.lucas 1861 2 [.small 2, .small 3, .small 5, .small 31], .lucas 3329327 5 [.small 2, .small 7, .small 11, .small 13, .lucas 1663 3 [.small 2, .small 3, .small 277]]]⟩,
  ⟨1801, 2029, [.lucas 2029 2 [.small 2, .small 3, .small 13], .lucas 3654227 2 [.small 2, .small 43, .lucas 42491 2 [.small 2, .small 5, .small 7, .small 607]]]⟩,
  ⟨1811, 1871, [.lucas 1871 14 [.small 2, .small 5, .small 11, .small 17], .lucas 3388379 2 [.small 2, .small 7, .small 173, .lucas 1399 13 [.small 2, .small 3, .small 233]]]⟩,
  ⟨1823, 1847, [.lucas 1847 5 [.small 2, .small 13, .small 71], .lucas 3367079 7 [.small 2, .small 11, .small 13, .small 61, .small 193]]⟩,
  ⟨1831, 1933, [.lucas 1933 5 [.small 2, .small 3, .small 7, .small 23], .lucas 3539321 3 [.small 2, .small 5, .small 19, .lucas 4657 15 [.small 2, .small 3, .small 97]]]⟩,
  ⟨1847, 1973, [.lucas 1973 2 [.small 2, .small 17, .small 29], .lucas 3644129 3 [.small 2, .small 263, .small 433]]⟩,
  ⟨1861, 1861, [.lucas 1861 2 [.small 2, .small 3, .small 5, .small 31], .lucas 3463319 13 [.small 2, .lucas 1731659 2 [.small 2, .lucas 865829 2 [.small 2, .small 233, .small 929]]]]⟩,
  ⟨1867, 1867, [.lucas 1867 2 [.small 2, .small 3, .small 311], .lucas 3485687 5 [.small 2, .lucas 1742843 2 [.small 2, .small 29, .small 151, .small 199]]]⟩,
  ⟨1871, 1901, [.lucas 1901 2 [.small 2, .small 5, .small 19], .lucas 3556769 3 [.small 2, .lucas 111149 2 [.small 2, .small 37, .small 751]]]⟩,
  ⟨1873, 1993, [.lucas 1993 5 [.small 2, .small 3, .small 83], .lucas 3732887 5 [.small 2, .small 41, .lucas 45523 2 [.small 2, .small 3, .small 281]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence18 : Evidence 1753 124 15 group18 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group19 : List Row := [
  ⟨1877, 1973, [.lucas 1973 2 [.small 2, .small 17, .small 29], .lucas 3703319 7 [.small 2, .small 47, .lucas 39397 2 [.small 2, .small 3, .small 7, .small 67]]]⟩,
  ⟨1879, 1999, [.lucas 1999 3 [.small 2, .small 3, .small 37], .lucas 3756119 11 [.small 2, .lucas 1878059 2 [.small 2, .small 7, .small 13, .small 17, .small 607]]]⟩,
  ⟨1889, 1997, [.lucas 1997 2 [.small 2, .small 499], .lucas 3772331 2 [.small 2, .small 5, .small 97, .lucas 3889 11 [.small 2, .small 3]]]⟩,
  ⟨1901, 2003, [.lucas 2003 5 [.small 2, .small 7, .small 11, .small 13], .lucas 3807701 3 [.small 2, .small 5, .small 13, .small 29, .small 101]]⟩,
  ⟨1907, 2213, [.lucas 2213 2 [.small 2, .small 7, .small 79], .lucas 4220189 2 [.small 2, .small 7, .lucas 150721 31 [.small 2, .small 3, .small 5, .small 157]]]⟩,
  ⟨1913, 1913, [.lucas 1913 3 [.small 2, .small 239], .lucas 3659567 5 [.small 2, .small 109, .lucas 16787 2 [.small 2, .small 7, .small 11, .small 109]]]⟩,
  ⟨1931, 1931, [.lucas 1931 2 [.small 2, .small 5, .small 193], .lucas 3728759 11 [.small 2, .small 11, .lucas 169489 14 [.small 2, .small 3, .small 11, .small 107]]]⟩,
  ⟨1933, 1951, [.lucas 1951 3 [.small 2, .small 3, .small 5, .small 13], .lucas 3771281 6 [.small 2, .small 5, .small 17, .small 47, .small 59]]⟩,
  ⟨1949, 1997, [.lucas 1997 2 [.small 2, .small 499], .lucas 3892151 19 [.small 2, .small 5, .small 17, .small 19, .small 241]]⟩,
  ⟨1951, 1993, [.lucas 1993 5 [.small 2, .small 3, .small 83], .lucas 3888341 2 [.small 2, .small 5, .small 433, .small 449]]⟩,
  ⟨1973, 2081, [.lucas 2081 3 [.small 2, .small 5, .small 13], .lucas 4105811 2 [.small 2, .small 5, .small 59, .lucas 6959 7 [.small 2, .small 7, .small 71]]]⟩,
  ⟨1979, 1979, [.lucas 1979 2 [.small 2, .small 23, .small 43], .lucas 3916439 7 [.small 2, .small 83, .lucas 23593 5 [.small 2, .small 3, .small 983]]]⟩,
  ⟨1987, 1999, [.lucas 1999 3 [.small 2, .small 3, .small 37], .lucas 3972011 2 [.small 2, .small 5, .small 7, .small 179, .small 317]]⟩,
  ⟨1993, 2011, [.lucas 2011 3 [.small 2, .small 3, .small 5, .small 67], .lucas 4007921 3 [.small 2, .small 5, .small 7, .small 17, .small 421]]⟩,
  ⟨1997, 1997, [.lucas 1997 2 [.small 2, .small 499], .lucas 3988007 5 [.small 2, .small 11, .lucas 181273 10 [.small 2, .small 3, .small 7, .small 13, .small 83]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence19 : Evidence 1877 122 15 group19 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group20 : List Row := [
  ⟨1999, 2221, [.lucas 2221 2 [.small 2, .small 3, .small 5, .small 37], .lucas 4439777 3 [.small 2, .small 11, .lucas 12613 2 [.small 2, .small 3, .lucas 1051 7 [.small 2, .small 3, .small 5, .small 7]]]]⟩,
  ⟨2003, 2243, [.lucas 2243 2 [.small 2, .small 19, .small 59], .lucas 4492727 7 [.small 2, .small 7, .small 17, .small 43, .small 439]]⟩,
  ⟨2011, 2053, [.lucas 2053 2 [.small 2, .small 3, .small 19], .lucas 4128581 2 [.small 2, .small 5, .small 31, .lucas 6659 2 [.small 2, .lucas 3329 3 [.small 2, .small 13]]]]⟩,
  ⟨2017, 2083, [.lucas 2083 2 [.small 2, .small 3, .small 347], .lucas 4201409 3 [.small 2, .lucas 65647 3 [.small 2, .small 3, .small 7, .small 521]]]⟩,
  ⟨2027, 2099, [.lucas 2099 2 [.small 2, .lucas 1049 3 [.small 2, .small 131]], .lucas 4254671 7 [.small 2, .small 5, .small 7, .small 19, .small 457]]⟩,
  ⟨2029, 2089, [.lucas 2089 7 [.small 2, .small 3, .small 29], .lucas 4238579 2 [.small 2, .small 23, .lucas 92143 5 [.small 2, .small 3, .lucas 5119 3 [.small 2, .small 3, .small 853]]]]⟩,
  ⟨2039, 2111, [.lucas 2111 7 [.small 2, .small 5, .small 211], .lucas 4304327 5 [.small 2, .small 13, .lucas 165551 7 [.small 2, .small 5, .small 7, .small 11, .small 43]]]⟩,
  ⟨2053, 2053, [.lucas 2053 2 [.small 2, .small 3, .small 19], .lucas 4214807 5 [.small 2, .lucas 2107403 5 [.small 2, .small 11, .lucas 95791 3 [.small 2, .small 3, .small 5, .small 31, .small 103]]]]⟩,
  ⟨2063, 2081, [.lucas 2081 3 [.small 2, .small 5, .small 13], .lucas 4293101 2 [.small 2, .small 5, .small 7, .lucas 6133 5 [.small 2, .small 3, .small 7, .small 73]]]⟩,
  ⟨2069, 2099, [.lucas 2099 2 [.small 2, .lucas 1049 3 [.small 2, .small 131]], .lucas 4342829 2 [.small 2, .small 7, .small 43, .lucas 3607 5 [.small 2, .small 3, .small 601]]]⟩,
  ⟨2081, 2081, [.lucas 2081 3 [.small 2, .small 5, .small 13], .lucas 4330559 7 [.small 2, .small 263, .lucas 8233 10 [.small 2, .small 3, .small 7]]]⟩,
  ⟨2083, 2131, [.lucas 2131 2 [.small 2, .small 3, .small 5, .small 71], .lucas 4438871 13 [.small 2, .small 5, .small 17, .lucas 26111 7 [.small 2, .small 5, .small 7, .small 373]]]⟩,
  ⟨2087, 2087, [.lucas 2087 5 [.small 2, .small 7, .small 149], .lucas 4355567 5 [.small 2, .small 37, .small 71, .small 829]]⟩,
  ⟨2089, 2161, [.lucas 2161 23 [.small 2, .small 3, .small 5], .lucas 4514327 5 [.small 2, .small 59, .small 67, .small 571]]⟩,
  ⟨2099, 2351, [.lucas 2351 13 [.small 2, .small 5, .small 47], .lucas 4934747 2 [.small 2, .lucas 2467373 2 [.small 2, .lucas 616843 5 [.small 2, .small 3, .lucas 11423 5 [.small 2, .lucas 5711 19 [.small 2, .small 5, .small 571]]]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence20 : Evidence 1999 112 15 group20 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group21 : List Row := [
  ⟨2111, 2309, [.lucas 2309 2 [.small 2, .small 577], .lucas 4874297 3 [.small 2, .small 7, .lucas 87041 3 [.small 2, .small 5, .small 17]]]⟩,
  ⟨2113, 2113, [.lucas 2113 5 [.small 2, .small 3, .small 11], .lucas 4464767 5 [.small 2, .small 59, .small 157, .small 241]]⟩,
  ⟨2129, 2129, [.lucas 2129 3 [.small 2, .small 7, .small 19], .lucas 4532639 11 [.small 2, .small 11, .small 179, .lucas 1151 17 [.small 2, .small 5, .small 23]]]⟩,
  ⟨2131, 2239, [.lucas 2239 3 [.small 2, .small 3, .small 373], .lucas 4771307 2 [.small 2, .lucas 2385653 2 [.small 2, .small 23, .lucas 25931 2 [.small 2, .small 5, .lucas 2593 7 [.small 2, .small 3]]]]]⟩,
  ⟨2137, 2137, [.lucas 2137 10 [.small 2, .small 3, .small 89], .lucas 4566767 5 [.small 2, .small 193, .lucas 11831 7 [.small 2, .small 5, .small 7, .small 13]]]⟩,
  ⟨2141, 2213, [.lucas 2213 2 [.small 2, .small 7, .small 79], .lucas 4738031 7 [.small 2, .small 5, .small 11, .small 19, .lucas 2267 2 [.small 2, .small 11, .small 103]]]⟩,
  ⟨2143, 2371, [.lucas 2371 2 [.small 2, .small 3, .small 5, .small 79], .lucas 5081051 2 [.small 2, .small 5, .small 13, .lucas 7817 3 [.small 2, .small 977]]]⟩,
  ⟨2153, 2243, [.lucas 2243 2 [.small 2, .small 19, .small 59], .lucas 4829177 3 [.small 2, .small 11, .lucas 54877 2 [.small 2, .small 3, .small 17, .small 269]]]⟩,
  ⟨2161, 2389, [.lucas 2389 2 [.small 2, .small 3, .small 199], .lucas 5162627 2 [.small 2, .small 7, .small 23, .lucas 16033 5 [.small 2, .small 3, .small 167]]]⟩,
  ⟨2179, 2179, [.lucas 2179 7 [.small 2, .small 3, .small 11], .lucas 4748039 7 [.small 2, .small 421, .lucas 5639 7 [.small 2, .lucas 2819 2 [.small 2, .lucas 1409 3 [.small 2, .small 11]]]]]⟩,
  ⟨2203, 2503, [.lucas 2503 3 [.small 2, .small 3, .small 139], .lucas 5514107 2 [.small 2, .small 13, .lucas 212081 3 [.small 2, .small 5, .small 11, .small 241]]]⟩,
  ⟨2207, 2267, [.lucas 2267 2 [.small 2, .small 11, .small 103], .lucas 5003267 2 [.small 2, .lucas 1259 2 [.small 2, .small 17, .small 37], .lucas 1987 2 [.small 2, .small 3, .small 331]]]⟩,
  ⟨2213, 2237, [.lucas 2237 2 [.small 2, .small 13, .small 43], .lucas 4950479 7 [.small 2, .small 13, .lucas 190403 2 [.small 2, .small 31, .small 37, .small 83]]]⟩,
  ⟨2221, 2251, [.lucas 2251 7 [.small 2, .small 3, .small 5], .lucas 4999469 2 [.small 2, .small 107, .lucas 11681 3 [.small 2, .small 5, .small 73]]]⟩,
  ⟨2237, 2243, [.lucas 2243 2 [.small 2, .small 19, .small 59], .lucas 5017589 2 [.small 2, .small 23, .lucas 54539 2 [.small 2, .small 11, .small 37, .small 67]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence21 : Evidence 2111 128 15 group21 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group22 : List Row := [
  ⟨2239, 2239, [.lucas 2239 3 [.small 2, .small 3, .small 373], .lucas 5013119 11 [.small 2, .small 11, .lucas 227869 2 [.small 2, .small 3, .small 17, .lucas 1117 2 [.small 2, .small 3, .small 31]]]]⟩,
  ⟨2243, 2273, [.lucas 2273 3 [.small 2, .small 71], .lucas 5098337 3 [.small 2, .small 107, .lucas 1489 14 [.small 2, .small 3, .small 31]]]⟩,
  ⟨2251, 2389, [.lucas 2389 2 [.small 2, .small 3, .small 199], .lucas 5377637 2 [.small 2, .small 11, .lucas 122219 2 [.small 2, .small 53, .lucas 1153 5 [.small 2, .small 3]]]]⟩,
  ⟨2267, 2333, [.lucas 2333 2 [.small 2, .small 11, .small 53], .lucas 5288909 2 [.small 2, .lucas 1322227 2 [.small 2, .small 3, .small 17, .small 29, .small 149]]]⟩,
  ⟨2269, 2269, [.lucas 2269 2 [.small 2, .small 3, .small 7], .lucas 5148359 13 [.small 2, .lucas 2574179 2 [.small 2, .small 31, .lucas 41519 7 [.small 2, .lucas 20759 7 [.small 2, .small 97, .small 107]]]]]⟩,
  ⟨2273, 2273, [.lucas 2273 3 [.small 2, .small 71], .lucas 5166527 5 [.small 2, .lucas 1559 19 [.small 2, .small 19, .small 41], .lucas 1657 11 [.small 2, .small 3, .small 23]]]⟩,
  ⟨2281, 2383, [.lucas 2383 5 [.small 2, .small 3, .small 397], .lucas 5435621 2 [.small 2, .small 5, .small 463, .small 587]]⟩,
  ⟨2287, 2287, [.lucas 2287 19 [.small 2, .small 3, .small 127], .lucas 5230367 5 [.small 2, .lucas 2615183 5 [.small 2, .lucas 1307591 19 [.small 2, .small 5, .small 229, .small 571]]]]⟩,
  ⟨2293, 2341, [.lucas 2341 7 [.small 2, .small 3, .small 5, .small 13], .lucas 5367911 29 [.small 2, .small 5, .lucas 536791 15 [.small 2, .small 3, .small 5, .small 29, .small 617]]]⟩,
  ⟨2297, 2297, [.lucas 2297 5 [.small 2, .small 7, .small 41], .lucas 5276207 5 [.small 2, .small 13, .lucas 202931 6 [.small 2, .small 5, .small 7, .small 13, .small 223]]]⟩,
  ⟨2309, 2309, [.lucas 2309 2 [.small 2, .small 577], .lucas 5331479 17 [.small 2, .small 37, .lucas 72047 5 [.small 2, .small 13, .small 17, .small 163]]]⟩,
  ⟨2311, 2371, [.lucas 2371 2 [.small 2, .small 3, .small 5, .small 79], .lucas 5479379 2 [.small 2, .small 313, .lucas 8753 3 [.small 2, .small 547]]]⟩,
  ⟨2333, 2393, [.lucas 2393 3 [.small 2, .small 13, .small 23], .lucas 5582867 2 [.small 2, .small 449, .lucas 6217 5 [.small 2, .small 3, .small 7, .small 37]]]⟩,
  ⟨2339, 2399, [.lucas 2399 11 [.small 2, .small 11, .small 109], .lucas 5611259 2 [.small 2, .small 17, .lucas 165037 2 [.small 2, .small 3, .small 17, .small 809]]]⟩,
  ⟨2341, 2473, [.lucas 2473 5 [.small 2, .small 3, .small 103], .lucas 5789291 6 [.small 2, .small 5, .small 13, .lucas 44533 2 [.small 2, .small 3, .lucas 1237 2 [.small 2, .small 3, .small 103]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence22 : Evidence 2239 108 15 group22 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group23 : List Row := [
  ⟨2347, 2473, [.lucas 2473 5 [.small 2, .small 3, .small 103], .lucas 5804129 3 [.small 2, .small 11, .lucas 1499 2 [.small 2, .small 7, .small 107]]]⟩,
  ⟨2351, 2393, [.lucas 2393 3 [.small 2, .small 13, .small 23], .lucas 5625941 2 [.small 2, .small 5, .lucas 281297 3 [.small 2, .lucas 17581 10 [.small 2, .small 3, .small 5, .small 293]]]]⟩,
  ⟨2357, 2447, [.lucas 2447 5 [.small 2, .lucas 1223 5 [.small 2, .small 13, .small 47]], .lucas 5767577 3 [.small 2, .lucas 720947 2 [.small 2, .small 547, .small 659]]]⟩,
  ⟨2371, 2503, [.lucas 2503 3 [.small 2, .small 3, .small 139], .lucas 5934611 2 [.small 2, .small 5, .small 11, .lucas 53951 7 [.small 2, .small 5, .small 13, .small 83]]]⟩,
  ⟨2377, 2437, [.lucas 2437 2 [.small 2, .small 3, .small 7, .small 29], .lucas 5792747 2 [.small 2, .lucas 2896373 2 [.small 2, .lucas 724093 2 [.small 2, .small 3, .small 83, .small 727]]]]⟩,
  ⟨2381, 2381, [.lucas 2381 3 [.small 2, .small 5, .small 7, .small 17], .lucas 5669159 11 [.small 2, .small 11, .lucas 257689 7 [.small 2, .small 3, .lucas 1193 3 [.small 2, .small 149]]]]⟩,
  ⟨2383, 2521, [.lucas 2521 17 [.small 2, .small 3, .small 5, .small 7], .lucas 6007541 3 [.small 2, .small 5, .small 7, .small 11, .small 47, .small 83]]⟩,
  ⟨2389, 2389, [.lucas 2389 2 [.small 2, .small 3, .small 199], .lucas 5707319 7 [.small 2, .lucas 2853659 2 [.small 2, .small 29, .lucas 49201 7 [.small 2, .small 3, .small 5, .small 41]]]]⟩,
  ⟨2393, 2393, [.lucas 2393 3 [.small 2, .small 13, .small 23], .lucas 5726447 5 [.small 2, .small 11, .lucas 23663 5 [.small 2, .lucas 11831 7 [.small 2, .small 5, .small 7, .small 13]]]]⟩,
  ⟨2399, 2441, [.lucas 2441 6 [.small 2, .small 5, .small 61], .lucas 5855957 2 [.small 2, .small 17, .lucas 86117 2 [.small 2, .lucas 21529 11 [.small 2, .small 3, .small 13, .small 23]]]]⟩,
  ⟨2411, 2441, [.lucas 2441 6 [.small 2, .small 5, .small 61], .lucas 5885249 3 [.small 2, .lucas 91957 7 [.small 2, .small 3, .small 79, .small 97]]]⟩,
  ⟨2417, 2657, [.lucas 2657 3 [.small 2, .small 83], .lucas 6421967 5 [.small 2, .lucas 1543 5 [.small 2, .small 3, .small 257], .lucas 2081 3 [.small 2, .small 5, .small 13]]]⟩,
  ⟨2423, 2423, [.lucas 2423 5 [.small 2, .small 7, .small 173], .lucas 5870927 5 [.small 2, .lucas 2935463 5 [.small 2, .small 19, .lucas 77249 3 [.small 2, .small 17, .small 71]]]]⟩,
  ⟨2437, 2647, [.lucas 2647 3 [.small 2, .small 3, .small 7], .lucas 6450737 3 [.small 2, .small 53, .lucas 7607 5 [.small 2, .lucas 3803 2 [.small 2, .lucas 1901 2 [.small 2, .small 5, .small 19]]]]]⟩,
  ⟨2441, 2579, [.lucas 2579 2 [.small 2, .lucas 1289 6 [.small 2, .small 7, .small 23]], .lucas 6295337 3 [.small 2, .small 131, .lucas 6007 3 [.small 2, .small 3, .small 7, .small 11, .small 13]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence23 : Evidence 2347 100 15 group23 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group24 : List Row := [
  ⟨2447, 2477, [.lucas 2477 2 [.small 2, .small 619], .lucas 6061217 3 [.small 2, .small 7, .lucas 27059 2 [.small 2, .small 83, .small 163]]]⟩,
  ⟨2459, 2477, [.lucas 2477 2 [.small 2, .small 619], .lucas 6090941 2 [.small 2, .small 5, .small 37, .lucas 8231 11 [.small 2, .small 5, .small 823]]]⟩,
  ⟨2467, 2473, [.lucas 2473 5 [.small 2, .small 3, .small 103], .lucas 6100889 3 [.small 2, .small 23, .small 71, .small 467]]⟩,
  ⟨2473, 2503, [.lucas 2503 3 [.small 2, .small 3, .small 139], .lucas 6189917 2 [.small 2, .lucas 1547479 6 [.small 2, .small 3, .lucas 28657 5 [.small 2, .small 3, .small 199]]]]⟩,
  ⟨2477, 2657, [.lucas 2657 3 [.small 2, .small 83], .lucas 6581387 2 [.small 2, .small 7, .lucas 67157 2 [.small 2, .small 103, .small 163]]]⟩,
  ⟨2503, 2521, [.lucas 2521 17 [.small 2, .small 3, .small 5, .small 7], .lucas 6310061 2 [.small 2, .small 5, .small 17, .small 67, .small 277]]⟩,
  ⟨2521, 2659, [.lucas 2659 2 [.small 2, .small 3, .small 443], .lucas 6703337 3 [.small 2, .small 41, .small 107, .small 191]]⟩,
  ⟨2531, 2579, [.lucas 2579 2 [.small 2, .lucas 1289 6 [.small 2, .small 7, .small 23]], .lucas 6527447 5 [.small 2, .small 23, .small 41, .lucas 3461 2 [.small 2, .small 5, .small 173]]]⟩,
  ⟨2539, 2647, [.lucas 2647 3 [.small 2, .small 3, .small 7], .lucas 6720731 2 [.small 2, .small 5, .lucas 672073 5 [.small 2, .small 3, .small 41, .small 683]]]⟩,
  ⟨2543, 2543, [.lucas 2543 5 [.small 2, .small 31, .small 41], .lucas 6466847 5 [.small 2, .small 419, .lucas 7717 2 [.small 2, .small 3, .small 643]]]⟩,
  ⟨2549, 2549, [.lucas 2549 2 [.small 2, .small 7, .small 13], .lucas 6497399 19 [.small 2, .lucas 3248699 2 [.small 2, .lucas 1624349 2 [.small 2, .small 11, .small 19, .small 29, .small 67]]]]⟩,
  ⟨2551, 2659, [.lucas 2659 2 [.small 2, .small 3, .small 443], .lucas 6783107 2 [.small 2, .small 11, .lucas 308323 5 [.small 2, .small 3, .small 7, .lucas 2447 5 [.small 2, .lucas 1223 5 [.small 2, .small 13, .small 47]]]]]⟩,
  ⟨2557, 2677, [.lucas 2677 2 [.small 2, .small 3, .small 223], .lucas 6845087 5 [.small 2, .lucas 3422543 5 [.small 2, .small 17, .small 43, .lucas 2341 7 [.small 2, .small 3, .small 5, .small 13]]]]⟩,
  ⟨2579, 2657, [.lucas 2657 3 [.small 2, .small 83], .lucas 6852401 3 [.small 2, .small 5, .small 37, .small 463]]⟩,
  ⟨2591, 2591, [.lucas 2591 7 [.small 2, .small 5, .small 7, .small 37], .lucas 6713279 11 [.small 2, .small 11, .small 13, .lucas 23473 5 [.small 2, .small 3, .small 163]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence24 : Evidence 2447 146 15 group24 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group25 : List Row := [
  ⟨2593, 2647, [.lucas 2647 3 [.small 2, .small 3, .small 7], .lucas 6863669 2 [.small 2, .small 7, .lucas 245131 2 [.small 2, .small 3, .small 5, .lucas 8171 2 [.small 2, .small 5, .small 19, .small 43]]]]⟩,
  ⟨2609, 2621, [.lucas 2621 2 [.small 2, .small 5, .small 131], .lucas 6838187 2 [.small 2, .small 151, .lucas 22643 2 [.small 2, .lucas 11321 3 [.small 2, .small 5, .small 283]]]]⟩,
  ⟨2617, 2857, [.lucas 2857 11 [.small 2, .small 3, .small 7, .small 17], .lucas 7476767 5 [.small 2, .small 11, .small 19, .small 31, .small 577]]⟩,
  ⟨2621, 2633, [.lucas 2633 3 [.small 2, .small 7, .small 47], .lucas 6901091 6 [.small 2, .small 5, .small 7, .small 311, .small 317]]⟩,
  ⟨2633, 2663, [.lucas 2663 5 [.small 2, .small 11], .lucas 7011677 2 [.small 2, .small 7, .small 71, .lucas 3527 5 [.small 2, .small 41, .small 43]]]⟩,
  ⟨2647, 2647, [.lucas 2647 3 [.small 2, .small 3, .small 7], .lucas 7006607 5 [.small 2, .lucas 3503303 5 [.small 2, .small 11, .small 59, .lucas 2699 2 [.small 2, .small 19, .small 71]]]]⟩,
  ⟨2657, 2687, [.lucas 2687 5 [.small 2, .small 17, .small 79], .lucas 7139357 2 [.small 2, .small 7, .lucas 254977 5 [.small 2, .small 3, .small 83]]]⟩,
  ⟨2659, 2887, [.lucas 2887 5 [.small 2, .small 3, .small 13, .small 37], .lucas 7676531 2 [.small 2, .small 5, .small 31, .lucas 24763 2 [.small 2, .small 3, .lucas 4127 5 [.small 2, .lucas 2063 5 [.small 2, .lucas 1031 14 [.small 2, .small 5, .small 103]]]]]]⟩,
  ⟨2663, 2687, [.lucas 2687 5 [.small 2, .small 17, .small 79], .lucas 7155479 11 [.small 2, .small 11, .lucas 325249 39 [.small 2, .small 3, .small 7, .small 11]]]⟩,
  ⟨2671, 2689, [.lucas 2689 19 [.small 2, .small 3, .small 7], .lucas 7182317 2 [.small 2, .small 541, .lucas 3319 6 [.small 2, .small 3, .small 7, .small 79]]]⟩,
  ⟨2677, 2953, [.lucas 2953 13 [.small 2, .small 3, .small 41], .lucas 7905179 2 [.small 2, .small 19, .lucas 10949 2 [.small 2, .small 7, .small 17, .small 23]]]⟩,
  ⟨2683, 2767, [.lucas 2767 3 [.small 2, .small 3, .small 461], .lucas 7423859 2 [.small 2, .small 13, .lucas 285533 2 [.small 2, .small 13, .small 17, .small 19]]]⟩,
  ⟨2687, 2729, [.lucas 2729 3 [.small 2, .small 11, .small 31], .lucas 7332821 7 [.small 2, .small 5, .small 11, .lucas 33331 3 [.small 2, .small 3, .small 5, .small 11, .small 101]]]⟩,
  ⟨2689, 2857, [.lucas 2857 11 [.small 2, .small 3, .small 7, .small 17], .lucas 7682471 19 [.small 2, .small 5, .small 17, .lucas 45191 11 [.small 2, .small 5, .lucas 4519 3 [.small 2, .small 3, .small 251]]]]⟩,
  ⟨2693, 2741, [.lucas 2741 2 [.small 2, .small 5, .small 137], .lucas 7381511 7 [.small 2, .small 5, .lucas 738151 6 [.small 2, .small 3, .small 5, .small 7, .small 19, .small 37]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence25 : Evidence 2593 106 15 group25 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group26 : List Row := [
  ⟨2699, 2777, [.lucas 2777 3 [.small 2, .small 347], .lucas 7495121 3 [.small 2, .small 5, .small 19, .lucas 4931 6 [.small 2, .small 5, .small 17, .small 29]]]⟩,
  ⟨2707, 2707, [.lucas 2707 2 [.small 2, .small 3, .small 11, .small 41], .lucas 7327847 5 [.small 2, .small 23, .small 241, .small 661]]⟩,
  ⟨2711, 2789, [.lucas 2789 2 [.small 2, .small 17, .small 41], .lucas 7560977 3 [.small 2, .lucas 472561 7 [.small 2, .small 3, .small 5, .small 11, .small 179]]]⟩,
  ⟨2713, 2851, [.lucas 2851 2 [.small 2, .small 3, .small 5, .small 19], .lucas 7734761 3 [.small 2, .small 5, .small 11, .lucas 17579 2 [.small 2, .small 11, .small 17, .small 47]]]⟩,
  ⟨2719, 2767, [.lucas 2767 3 [.small 2, .small 3, .small 461], .lucas 7523471 7 [.small 2, .small 5, .small 29, .lucas 25943 5 [.small 2, .small 7, .small 17, .small 109]]]⟩,
  ⟨2729, 2729, [.lucas 2729 3 [.small 2, .small 11, .small 31], .lucas 7447439 17 [.small 2, .lucas 3723719 17 [.small 2, .lucas 1861859 2 [.small 2, .small 29, .small 47, .small 683]]]]⟩,
  ⟨2731, 2749, [.lucas 2749 6 [.small 2, .small 3, .small 229], .lucas 7507517 2 [.small 2, .small 83, .lucas 22613 2 [.small 2, .lucas 5653 5 [.small 2, .small 3, .small 157]]]]⟩,
  ⟨2741, 3011, [.lucas 3011 2 [.small 2, .small 5, .small 7, .small 43], .lucas 8253149 2 [.small 2, .small 89, .small 97, .small 239]]⟩,
  ⟨2749, 2749, [.lucas 2749 6 [.small 2, .small 3, .small 229], .lucas 7556999 7 [.small 2, .lucas 3778499 2 [.small 2, .lucas 1049 3 [.small 2, .small 131], .lucas 1801 11 [.small 2, .small 3, .small 5]]]]⟩,
  ⟨2753, 2861, [.lucas 2861 2 [.small 2, .small 5, .small 11, .small 13], .lucas 7876331 10 [.small 2, .small 5, .small 7, .small 11, .small 53, .small 193]]⟩,
  ⟨2767, 3049, [.lucas 3049 11 [.small 2, .small 3, .small 127], .lucas 8436581 7 [.small 2, .small 5, .small 113, .lucas 3733 2 [.small 2, .small 3, .small 311]]]⟩,
  ⟨2777, 2789, [.lucas 2789 2 [.small 2, .small 17, .small 41], .lucas 7745051 6 [.small 2, .small 5, .small 191, .small 811]]⟩,
  ⟨2789, 2879, [.lucas 2879 7 [.small 2, .lucas 1439 7 [.small 2, .small 719]], .lucas 8029529 3 [.small 2, .small 13, .lucas 5939 2 [.small 2, .lucas 2969 3 [.small 2, .small 7, .small 53]]]]⟩,
  ⟨2791, 2833, [.lucas 2833 5 [.small 2, .small 3, .small 59], .lucas 7906901 2 [.small 2, .small 5, .small 37, .lucas 2137 10 [.small 2, .small 3, .small 89]]]⟩,
  ⟨2797, 3037, [.lucas 3037 2 [.small 2, .small 3, .small 11, .small 23], .lucas 8494487 5 [.small 2, .small 7, .small 11, .small 13, .lucas 4243 2 [.small 2, .small 3, .small 7, .small 101]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence26 : Evidence 2699 102 15 group26 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group27 : List Row := [
  ⟨2801, 2861, [.lucas 2861 2 [.small 2, .small 5, .small 11, .small 13], .lucas 8013659 2 [.small 2, .small 107, .lucas 37447 3 [.small 2, .small 3, .small 79]]]⟩,
  ⟨2803, 2953, [.lucas 2953 13 [.small 2, .small 3, .small 41], .lucas 8277257 3 [.small 2, .small 13, .lucas 79589 2 [.small 2, .small 101, .small 197]]]⟩,
  ⟨2819, 2957, [.lucas 2957 2 [.small 2, .small 739], .lucas 8335781 2 [.small 2, .small 5, .small 17, .lucas 24517 5 [.small 2, .small 3, .small 227]]]⟩,
  ⟨2833, 2917, [.lucas 2917 5 [.small 2, .small 3], .lucas 8263859 2 [.small 2, .lucas 1621 2 [.small 2, .small 3, .small 5], .lucas 2549 2 [.small 2, .small 7, .small 13]]]⟩,
  ⟨2837, 2837, [.lucas 2837 2 [.small 2, .small 709], .lucas 8048567 5 [.small 2, .small 251, .lucas 16033 5 [.small 2, .small 3, .small 167]]]⟩,
  ⟨2843, 2897, [.lucas 2897 3 [.small 2, .small 181], .lucas 8236169 3 [.small 2, .lucas 1029521 3 [.small 2, .small 5, .small 17, .small 757]]]⟩,
  ⟨2851, 3019, [.lucas 3019 2 [.small 2, .small 3, .small 503], .lucas 8607167 5 [.small 2, .small 683, .lucas 6301 10 [.small 2, .small 3, .small 5, .small 7]]]⟩,
  ⟨2857, 2887, [.lucas 2887 5 [.small 2, .small 3, .small 13, .small 37], .lucas 8248157 3 [.small 2, .small 7, .small 271, .lucas 1087 3 [.small 2, .small 3, .small 181]]]⟩,
  ⟨2861, 2879, [.lucas 2879 7 [.small 2, .lucas 1439 7 [.small 2, .small 719]], .lucas 8236817 3 [.small 2, .small 7, .small 251, .small 293]]⟩,
  ⟨2879, 2909, [.lucas 2909 2 [.small 2, .small 727], .lucas 8375009 3 [.small 2, .small 157, .lucas 1667 2 [.small 2, .small 7, .small 17]]]⟩,
  ⟨2887, 3049, [.lucas 3049 11 [.small 2, .small 3, .small 127], .lucas 8802461 2 [.small 2, .small 5, .small 67, .lucas 6569 3 [.small 2, .small 821]]]⟩,
  ⟨2897, 2897, [.lucas 2897 3 [.small 2, .small 181], .lucas 8392607 5 [.small 2, .lucas 4196303 5 [.small 2, .small 11, .small 19, .lucas 10039 3 [.small 2, .small 3, .small 7, .small 239]]]]⟩,
  ⟨2903, 2963, [.lucas 2963 2 [.small 2, .lucas 1481 3 [.small 2, .small 5, .small 37]], .lucas 8601587 2 [.small 2, .small 7, .small 23, .lucas 26713 10 [.small 2, .small 3, .small 7, .small 53]]]⟩,
  ⟨2909, 2969, [.lucas 2969 3 [.small 2, .small 7, .small 53], .lucas 8636819 2 [.small 2, .lucas 4318409 11 [.small 2, .small 17, .small 113, .small 281]]]⟩,
  ⟨2917, 3217, [.lucas 3217 5 [.small 2, .small 3, .small 67], .lucas 9383987 2 [.small 2, .small 19, .lucas 246947 2 [.small 2, .small 7, .small 31, .small 569]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence27 : Evidence 2801 126 15 group27 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group28 : List Row := [
  ⟨2927, 3167, [.lucas 3167 5 [.small 2, .lucas 1583 5 [.small 2, .small 7, .small 113]], .lucas 9269807 7 [.small 2, .small 7, .small 13, .small 31, .small 53]]⟩,
  ⟨2939, 3137, [.lucas 3137 3 [.small 2, .small 7], .lucas 9219641 6 [.small 2, .small 5, .small 83, .lucas 2777 3 [.small 2, .small 347]]]⟩,
  ⟨2953, 3217, [.lucas 3217 5 [.small 2, .small 3, .small 67], .lucas 9499799 7 [.small 2, .small 7, .small 11, .lucas 61687 6 [.small 2, .small 3, .small 23, .small 149]]]⟩,
  ⟨2957, 3203, [.lucas 3203 2 [.small 2, .lucas 1601 3 [.small 2, .small 5]], .lucas 9471269 2 [.small 2, .lucas 2367817 5 [.small 2, .small 3, .small 11, .lucas 8969 3 [.small 2, .small 19, .small 59]]]]⟩,
  ⟨2963, 3041, [.lucas 3041 3 [.small 2, .small 5, .small 19], .lucas 9010481 3 [.small 2, .small 5, .small 23, .small 59, .small 83]]⟩,
  ⟨2969, 3329, [.lucas 3329 3 [.small 2, .small 13], .lucas 9883799 7 [.small 2, .small 59, .lucas 83761 11 [.small 2, .small 3, .small 5, .small 349]]]⟩,
  ⟨2971, 3061, [.lucas 3061 6 [.small 2, .small 3, .small 5, .small 17], .lucas 9094229 3 [.small 2, .small 11, .small 13, .lucas 1223 5 [.small 2, .small 13, .small 47]]]⟩,
  ⟨2999, 3119, [.lucas 3119 7 [.small 2, .lucas 1559 19 [.small 2, .small 19, .small 41]], .lucas 9353879 13 [.small 2, .small 31, .lucas 150869 2 [.small 2, .lucas 37717 5 [.small 2, .small 3, .small 7, .small 449]]]]⟩,
  ⟨3001, 3061, [.lucas 3061 6 [.small 2, .small 3, .small 5, .small 17], .lucas 9186059 2 [.small 2, .small 7, .lucas 656147 2 [.small 2, .small 19, .small 31, .small 557]]]⟩,
  ⟨3011, 3041, [.lucas 3041 3 [.small 2, .small 5, .small 19], .lucas 9156449 6 [.small 2, .small 7, .small 41, .small 997]]⟩,
  ⟨3019, 3037, [.lucas 3037 2 [.small 2, .small 3, .small 11, .small 23], .lucas 9168701 2 [.small 2, .small 5, .small 277, .small 331]]⟩,
  ⟨3023, 3023, [.lucas 3023 5 [.small 2, .lucas 1511 11 [.small 2, .small 5, .small 151]], .lucas 9138527 5 [.small 2, .small 577, .lucas 7919 7 [.small 2, .small 37, .small 107]]]⟩,
  ⟨3037, 3079, [.lucas 3079 6 [.small 2, .small 3, .small 19], .lucas 9350921 3 [.small 2, .small 5, .small 157, .lucas 1489 14 [.small 2, .small 3, .small 31]]]⟩,
  ⟨3041, 3089, [.lucas 3089 3 [.small 2, .small 193], .lucas 9393647 5 [.small 2, .lucas 4696823 10 [.small 2, .small 13, .lucas 180647 5 [.small 2, .small 41, .lucas 2203 5 [.small 2, .small 3, .small 367]]]]]⟩,
  ⟨3049, 3061, [.lucas 3061 6 [.small 2, .small 3, .small 5, .small 17], .lucas 9332987 5 [.small 2, .small 13, .small 23, .lucas 15607 3 [.small 2, .small 3, .small 17]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence28 : Evidence 2927 134 15 group28 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group29 : List Row := [
  ⟨3061, 3163, [.lucas 3163 3 [.small 2, .small 3, .small 17, .small 31], .lucas 9681941 2 [.small 2, .small 5, .small 29, .lucas 16693 2 [.small 2, .small 3, .small 13, .small 107]]]⟩,
  ⟨3067, 3217, [.lucas 3217 5 [.small 2, .small 3, .small 67], .lucas 9866537 3 [.small 2, .small 173, .lucas 7129 7 [.small 2, .small 3, .small 11]]]⟩,
  ⟨3079, 3079, [.lucas 3079 6 [.small 2, .small 3, .small 19], .lucas 9480239 13 [.small 2, .small 59, .lucas 80341 2 [.small 2, .small 3, .small 5, .small 13, .small 103]]]⟩,
  ⟨3083, 3191, [.lucas 3191 11 [.small 2, .small 5, .small 11, .small 29], .lucas 9837851 2 [.small 2, .small 5, .small 11, .small 31, .small 577]]⟩,
  ⟨3089, 3089, [.lucas 3089 3 [.small 2, .small 193], .lucas 9541919 7 [.small 2, .small 23, .lucas 207433 5 [.small 2, .small 3, .small 43, .small 67]]]⟩,
  ⟨3109, 3169, [.lucas 3169 7 [.small 2, .small 3, .small 11], .lucas 9852419 2 [.small 2, .small 17, .small 23, .small 43, .small 293]]⟩,
  ⟨3119, 3191, [.lucas 3191 11 [.small 2, .small 5, .small 11, .small 29], .lucas 9952727 5 [.small 2, .small 7, .lucas 710909 2 [.small 2, .small 11, .small 107, .small 151]]]⟩,
  ⟨3121, 3121, [.lucas 3121 7 [.small 2, .small 3, .small 5, .small 13], .lucas 9740639 19 [.small 2, .small 23, .small 107, .lucas 1979 2 [.small 2, .small 23, .small 43]]]⟩,
  ⟨3137, 3167, [.lucas 3167 5 [.small 2, .lucas 1583 5 [.small 2, .small 7, .small 113]], .lucas 9934877 2 [.small 2, .small 7, .small 199, .lucas 1783 10 [.small 2, .small 3, .small 11]]]⟩,
  ⟨3163, 3343, [.lucas 3343 5 [.small 2, .small 3, .small 557], .lucas 10573907 5 [.small 2, .small 7, .lucas 107897 3 [.small 2, .lucas 13487 5 [.small 2, .small 11, .small 613]]]]⟩,
  ⟨3167, 3203, [.lucas 3203 2 [.small 2, .lucas 1601 3 [.small 2, .small 5]], .lucas 10143899 2 [.small 2, .lucas 5071949 2 [.small 2, .small 7, .lucas 181141 6 [.small 2, .small 3, .small 5, .lucas 3019 2 [.small 2, .small 3, .small 503]]]]]⟩,
  ⟨3169, 3259, [.lucas 3259 3 [.small 2, .small 3, .small 181], .lucas 10327769 6 [.small 2, .small 11, .lucas 117361 17 [.small 2, .small 3, .small 5, .small 163]]]⟩,
  ⟨3181, 3253, [.lucas 3253 2 [.small 2, .small 3, .small 271], .lucas 10347791 11 [.small 2, .small 5, .small 37, .lucas 27967 3 [.small 2, .small 3, .small 59, .small 79]]]⟩,
  ⟨3187, 3217, [.lucas 3217 5 [.small 2, .small 3, .small 67], .lucas 10252577 3 [.small 2, .small 43, .lucas 7451 2 [.small 2, .small 5, .small 149]]]⟩,
  ⟨3191, 3251, [.lucas 3251 6 [.small 2, .small 5, .small 13], .lucas 10373939 2 [.small 2, .small 29, .small 383, .small 467]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence29 : Evidence 3061 142 15 group29 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group30 : List Row := [
  ⟨3203, 3467, [.lucas 3467 2 [.small 2, .lucas 1733 2 [.small 2, .small 433]], .lucas 11104799 23 [.small 2, .small 241, .lucas 23039 7 [.small 2, .lucas 11519 7 [.small 2, .small 13, .small 443]]]]⟩,
  ⟨3209, 3359, [.lucas 3359 11 [.small 2, .small 23, .small 73], .lucas 10779029 2 [.small 2, .small 13, .small 97, .lucas 2137 10 [.small 2, .small 3, .small 89]]]⟩,
  ⟨3217, 3229, [.lucas 3229 6 [.small 2, .small 3, .small 269], .lucas 10387691 2 [.small 2, .small 5, .small 61, .lucas 17029 10 [.small 2, .small 3, .small 11, .small 43]]]⟩,
  ⟨3221, 3221, [.lucas 3221 10 [.small 2, .small 5, .small 7, .small 23], .lucas 10374839 13 [.small 2, .small 109, .lucas 47591 11 [.small 2, .small 5, .lucas 4759 3 [.small 2, .small 3, .small 13, .small 61]]]]⟩,
  ⟨3229, 3547, [.lucas 3547 2 [.small 2, .small 3, .small 197], .lucas 11453261 3 [.small 2, .small 5, .small 7, .small 13, .small 29, .small 31]]⟩,
  ⟨3251, 3323, [.lucas 3323 2 [.small 2, .small 11, .small 151], .lucas 10803071 11 [.small 2, .small 5, .lucas 1080307 2 [.small 2, .small 3, .lucas 60017 3 [.small 2, .small 11, .small 31]]]]⟩,
  ⟨3253, 3301, [.lucas 3301 6 [.small 2, .small 3, .small 5, .small 11], .lucas 10738151 7 [.small 2, .small 5, .lucas 214763 2 [.small 2, .small 167, .small 643]]]⟩,
  ⟨3257, 3329, [.lucas 3329 3 [.small 2, .small 13], .lucas 10842551 11 [.small 2, .small 5, .lucas 216851 2 [.small 2, .small 5, .lucas 4337 3 [.small 2, .small 271]]]]⟩,
  ⟨3259, 3307, [.lucas 3307 2 [.small 2, .small 3, .small 19, .small 29], .lucas 10777511 31 [.small 2, .small 5, .lucas 1077751 11 [.small 2, .small 3, .small 5, .small 479]]]⟩,
  ⟨3271, 3331, [.lucas 3331 3 [.small 2, .small 3, .small 5, .small 37], .lucas 10895699 2 [.small 2, .small 11, .small 23, .small 61, .small 353]]⟩,
  ⟨3299, 3299, [.lucas 3299 2 [.small 2, .small 17, .small 97], .lucas 10883399 7 [.small 2, .small 107, .lucas 50857 19 [.small 2, .small 3, .small 13, .small 163]]]⟩,
  ⟨3301, 3319, [.lucas 3319 6 [.small 2, .small 3, .small 7, .small 79], .lucas 10956017 3 [.small 2, .lucas 684751 3 [.small 2, .small 3, .small 5, .small 11, .small 83]]]⟩,
  ⟨3307, 3313, [.lucas 3313 10 [.small 2, .small 3, .small 23], .lucas 10956089 3 [.small 2, .small 11, .small 13, .small 61, .small 157]]⟩,
  ⟨3313, 3313, [.lucas 3313 10 [.small 2, .small 3, .small 23], .lucas 10975967 5 [.small 2, .small 131, .lucas 41893 2 [.small 2, .small 3, .lucas 3491 2 [.small 2, .small 5, .small 349]]]]⟩,
  ⟨3319, 3499, [.lucas 3499 2 [.small 2, .small 3, .small 11, .small 53], .lucas 11613179 2 [.small 2, .small 937, .lucas 6197 2 [.small 2, .lucas 1549 2 [.small 2, .small 3, .small 43]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence30 : Evidence 3203 120 15 group30 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group31 : List Row := [
  ⟨3323, 3371, [.lucas 3371 2 [.small 2, .small 5, .small 337], .lucas 11201831 11 [.small 2, .small 5, .small 19, .small 29, .small 107]]⟩,
  ⟨3329, 3359, [.lucas 3359 11 [.small 2, .small 23, .small 73], .lucas 11182109 2 [.small 2, .small 7, .small 19, .lucas 21019 2 [.small 2, .small 3, .small 31, .small 113]]]⟩,
  ⟨3331, 3331, [.lucas 3331 3 [.small 2, .small 3, .small 5, .small 37], .lucas 11095559 13 [.small 2, .lucas 5547779 2 [.small 2, .small 479, .lucas 5791 6 [.small 2, .small 3, .small 5, .small 193]]]]⟩,
  ⟨3343, 3517, [.lucas 3517 2 [.small 2, .small 3, .small 293], .lucas 11757329 3 [.small 2, .small 11, .lucas 6073 10 [.small 2, .small 3, .small 11, .small 23]]]⟩,
  ⟨3347, 3527, [.lucas 3527 5 [.small 2, .small 41, .small 43], .lucas 11804867 2 [.small 2, .lucas 5902433 3 [.small 2, .small 67, .lucas 2753 3 [.small 2, .small 43]]]]⟩,
  ⟨3359, 3359, [.lucas 3359 11 [.small 2, .small 23, .small 73], .lucas 11282879 11 [.small 2, .small 613, .lucas 9203 2 [.small 2, .small 43, .small 107]]]⟩,
  ⟨3361, 3433, [.lucas 3433 5 [.small 2, .small 3, .small 11, .small 13], .lucas 11538311 7 [.small 2, .small 5, .small 7, .small 191, .small 863]]⟩,
  ⟨3371, 3821, [.lucas 3821 3 [.small 2, .small 5, .small 191], .lucas 12880589 2 [.small 2, .small 7, .small 37, .lucas 12433 13 [.small 2, .small 3, .small 7, .small 37]]]⟩,
  ⟨3373, 3373, [.lucas 3373 5 [.small 2, .small 3, .small 281], .lucas 11377127 5 [.small 2, .small 443, .lucas 12841 21 [.small 2, .small 3, .small 5, .small 107]]]⟩,
  ⟨3389, 3539, [.lucas 3539 2 [.small 2, .small 29, .small 61], .lucas 11993669 2 [.small 2, .lucas 2998417 5 [.small 2, .small 3, .lucas 62467 3 [.small 2, .small 3, .small 29, .small 359]]]]⟩,
  ⟨3391, 3469, [.lucas 3469 2 [.small 2, .small 3, .small 17], .lucas 11763377 3 [.small 2, .lucas 735211 10 [.small 2, .small 3, .small 5, .small 7, .small 389]]]⟩,
  ⟨3407, 3449, [.lucas 3449 3 [.small 2, .small 431], .lucas 11750741 11 [.small 2, .small 5, .small 17, .small 19, .small 107]]⟩,
  ⟨3413, 3491, [.lucas 3491 2 [.small 2, .small 5, .small 349], .lucas 11914781 2 [.small 2, .small 5, .small 79, .lucas 7541 2 [.small 2, .small 5, .small 13, .small 29]]]⟩,
  ⟨3433, 3463, [.lucas 3463 3 [.small 2, .small 3, .small 577], .lucas 11888477 2 [.small 2, .lucas 2972119 3 [.small 2, .small 3, .small 379, .lucas 1307 2 [.small 2, .small 653]]]]⟩,
  ⟨3449, 3581, [.lucas 3581 2 [.small 2, .small 5, .small 179], .lucas 12350867 2 [.small 2, .small 11, .small 269, .lucas 2087 5 [.small 2, .small 7, .small 149]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence31 : Evidence 3323 134 15 group31 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group32 : List Row := [
  ⟨3457, 3499, [.lucas 3499 2 [.small 2, .small 3, .small 11, .small 53], .lucas 12096041 3 [.small 2, .small 5, .small 11, .small 37, .small 743]]⟩,
  ⟨3461, 3533, [.lucas 3533 2 [.small 2, .small 883], .lucas 12227711 13 [.small 2, .small 5, .small 11, .small 89, .lucas 1249 7 [.small 2, .small 3, .small 13]]]⟩,
  ⟨3463, 3547, [.lucas 3547 2 [.small 2, .small 3, .small 197], .lucas 12283259 2 [.small 2, .small 13, .lucas 36341 2 [.small 2, .small 5, .small 23, .small 79]]]⟩,
  ⟨3467, 3539, [.lucas 3539 2 [.small 2, .small 29, .small 61], .lucas 12269711 11 [.small 2, .small 5, .small 67, .lucas 18313 10 [.small 2, .small 3, .small 7, .small 109]]]⟩,
  ⟨3469, 3499, [.lucas 3499 2 [.small 2, .small 3, .small 11, .small 53], .lucas 12138029 2 [.small 2, .small 7, .lucas 433501 7 [.small 2, .small 3, .small 5, .small 17]]]⟩,
  ⟨3491, 3833, [.lucas 3833 3 [.small 2, .small 479], .lucas 13381001 3 [.small 2, .small 5, .lucas 13381 10 [.small 2, .small 3, .small 5, .small 223]]]⟩,
  ⟨3499, 3517, [.lucas 3517 2 [.small 2, .small 3, .small 293], .lucas 12305981 2 [.small 2, .small 5, .lucas 615299 2 [.small 2, .small 17, .lucas 18097 5 [.small 2, .small 3, .small 13, .small 29]]]]⟩,
  ⟨3511, 3529, [.lucas 3529 17 [.small 2, .small 3, .small 7], .lucas 12390317 2 [.small 2, .small 631, .lucas 4909 6 [.small 2, .small 3, .small 409]]]⟩,
  ⟨3517, 3529, [.lucas 3529 17 [.small 2, .small 3, .small 7], .lucas 12411491 6 [.small 2, .small 5, .small 7, .small 13, .small 23, .small 593]]⟩,
  ⟨3527, 3527, [.lucas 3527 5 [.small 2, .small 41, .small 43], .lucas 12439727 5 [.small 2, .small 13, .lucas 478451 2 [.small 2, .small 5, .small 7, .lucas 1367 5 [.small 2, .small 683]]]]⟩,
  ⟨3529, 3559, [.lucas 3559 3 [.small 2, .small 3, .small 593], .lucas 12559709 2 [.small 2, .small 7, .lucas 448561 29 [.small 2, .small 3, .small 5, .small 7, .small 89]]]⟩,
  ⟨3533, 3617, [.lucas 3617 3 [.small 2, .small 113], .lucas 12778859 2 [.small 2, .small 157, .lucas 40697 3 [.small 2, .lucas 5087 5 [.small 2, .lucas 2543 5 [.small 2, .small 31, .small 41]]]]]⟩,
  ⟨3539, 3659, [.lucas 3659 2 [.small 2, .small 31, .small 59], .lucas 12949199 7 [.small 2, .lucas 1531 2 [.small 2, .small 3, .small 5, .small 17], .lucas 4229 2 [.small 2, .small 7, .small 151]]]⟩,
  ⟨3541, 3541, [.lucas 3541 7 [.small 2, .small 3, .small 5, .small 59], .lucas 12538679 17 [.small 2, .lucas 6269339 2 [.small 2, .small 89, .lucas 35221 6 [.small 2, .small 3, .small 5, .small 587]]]]⟩,
  ⟨3547, 3607, [.lucas 3607 5 [.small 2, .small 3, .small 601], .lucas 12794027 2 [.small 2, .small 7, .small 23, .lucas 39733 2 [.small 2, .small 3, .small 7, .small 11, .small 43]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence32 : Evidence 3457 100 15 group32 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group33 : List Row := [
  ⟨3557, 3617, [.lucas 3617 3 [.small 2, .small 113], .lucas 12865667 2 [.small 2, .small 11, .small 73, .lucas 8011 14 [.small 2, .small 3, .small 5, .small 89]]]⟩,
  ⟨3559, 3631, [.lucas 3631 15 [.small 2, .small 3, .small 5, .small 11], .lucas 12922727 5 [.small 2, .small 179, .lucas 36097 5 [.small 2, .small 3, .small 47]]]⟩,
  ⟨3571, 3631, [.lucas 3631 15 [.small 2, .small 3, .small 5, .small 11], .lucas 12966299 2 [.small 2, .small 113, .lucas 57373 2 [.small 2, .small 3, .small 7, .small 683]]]⟩,
  ⟨3581, 3659, [.lucas 3659 2 [.small 2, .small 31, .small 59], .lucas 13102877 2 [.small 2, .lucas 3275719 3 [.small 2, .small 3, .small 53, .lucas 10301 2 [.small 2, .small 5, .small 103]]]]⟩,
  ⟨3583, 3613, [.lucas 3613 2 [.small 2, .small 3, .small 7, .small 43], .lucas 12945377 3 [.small 2, .small 397, .small 1019]]⟩,
  ⟨3593, 3623, [.lucas 3623 5 [.small 2, .lucas 1811 6 [.small 2, .small 5, .small 181]], .lucas 13017437 2 [.small 2, .small 53, .lucas 61403 2 [.small 2, .small 11, .lucas 2791 6 [.small 2, .small 3, .small 5, .small 31]]]]⟩,
  ⟨3607, 3607, [.lucas 3607 5 [.small 2, .small 3, .small 601], .lucas 13010447 5 [.small 2, .small 47, .small 61, .lucas 2269 2 [.small 2, .small 3, .small 7]]]⟩,
  ⟨3613, 3673, [.lucas 3673 5 [.small 2, .small 3, .small 17], .lucas 13270547 2 [.small 2, .lucas 1723 3 [.small 2, .small 3, .small 7, .small 41], .lucas 3851 2 [.small 2, .small 5, .small 7, .small 11]]]⟩,
  ⟨3617, 3617, [.lucas 3617 3 [.small 2, .small 113], .lucas 13082687 5 [.small 2, .lucas 6541343 5 [.small 2, .lucas 3270671 17 [.small 2, .small 5, .small 13, .small 139, .small 181]]]]⟩,
  ⟨3623, 3701, [.lucas 3701 2 [.small 2, .small 5, .small 37], .lucas 13408721 6 [.small 2, .small 5, .small 13, .lucas 12893 3 [.small 2, .small 11, .small 293]]]⟩,
  ⟨3631, 3739, [.lucas 3739 7 [.small 2, .small 3, .small 7, .small 89], .lucas 13576307 2 [.small 2, .lucas 6788153 3 [.small 2, .small 7, .small 43, .lucas 2819 2 [.small 2, .lucas 1409 3 [.small 2, .small 11]]]]]⟩,
  ⟨3637, 3709, [.lucas 3709 2 [.small 2, .small 3, .small 103], .lucas 13489631 11 [.small 2, .small 5, .small 7, .small 11, .lucas 17519 13 [.small 2, .small 19, .small 461]]]⟩,
  ⟨3643, 3733, [.lucas 3733 2 [.small 2, .small 3, .small 311], .lucas 13599317 2 [.small 2, .small 73, .lucas 46573 2 [.small 2, .small 3, .lucas 3881 13 [.small 2, .small 5, .small 97]]]]⟩,
  ⟨3659, 3761, [.lucas 3761 3 [.small 2, .small 5, .small 47], .lucas 13761497 5 [.small 2, .small 7, .lucas 245741 2 [.small 2, .small 5, .small 11, .lucas 1117 2 [.small 2, .small 3, .small 31]]]]⟩,
  ⟨3671, 3779, [.lucas 3779 2 [.small 2, .lucas 1889 3 [.small 2, .small 59]], .lucas 13872707 2 [.small 2, .small 37, .lucas 187469 2 [.small 2, .lucas 46867 2 [.small 2, .small 3, .small 73, .small 107]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence33 : Evidence 3557 116 15 group33 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group34 : List Row := [
  ⟨3673, 3697, [.lucas 3697 5 [.small 2, .small 3, .small 7, .small 11], .lucas 13579079 13 [.small 2, .small 337, .lucas 20147 6 [.small 2, .small 7, .lucas 1439 7 [.small 2, .small 719]]]]⟩,
  ⟨3677, 3797, [.lucas 3797 2 [.small 2, .small 13, .small 73], .lucas 13961567 5 [.small 2, .small 41, .lucas 170263 3 [.small 2, .small 3, .lucas 1051 7 [.small 2, .small 3, .small 5, .small 7]]]]⟩,
  ⟨3691, 3793, [.lucas 3793 5 [.small 2, .small 3, .small 79], .lucas 13999961 3 [.small 2, .small 5, .small 13, .small 19, .small 109]]⟩,
  ⟨3697, 3727, [.lucas 3727 3 [.small 2, .small 3, .small 23], .lucas 13778717 2 [.small 2, .small 7, .small 163, .lucas 3019 2 [.small 2, .small 3, .small 503]]]⟩,
  ⟨3701, 3701, [.lucas 3701 2 [.small 2, .small 5, .small 37], .lucas 13697399 7 [.small 2, .small 11, .small 13, .small 47, .small 1019]]⟩,
  ⟨3709, 3709, [.lucas 3709 2 [.small 2, .small 3, .small 103], .lucas 13756679 17 [.small 2, .small 13, .lucas 529103 7 [.small 2, .small 7, .lucas 5399 7 [.small 2, .lucas 2699 2 [.small 2, .small 19, .small 71]]]]]⟩,
  ⟨3719, 3947, [.lucas 3947 2 [.small 2, .lucas 1973 2 [.small 2, .small 17, .small 29]], .lucas 14678891 6 [.small 2, .small 5, .lucas 1467889 7 [.small 2, .small 3, .small 53, .small 577]]]⟩,
  ⟨3727, 3793, [.lucas 3793 5 [.small 2, .small 3, .small 79], .lucas 14136509 2 [.small 2, .small 43, .lucas 82189 10 [.small 2, .small 3, .small 761]]]⟩,
  ⟨3733, 3847, [.lucas 3847 5 [.small 2, .small 3, .small 641], .lucas 14360849 3 [.small 2, .lucas 897553 5 [.small 2, .small 3, .small 23, .small 271]]]⟩,
  ⟨3739, 3907, [.lucas 3907 2 [.small 2, .small 3, .small 7, .small 31], .lucas 14608271 13 [.small 2, .small 5, .small 17, .lucas 85931 2 [.small 2, .small 5, .small 13, .small 661]]]⟩,
  ⟨3761, 3863, [.lucas 3863 5 [.small 2, .lucas 1931 2 [.small 2, .small 5, .small 193]], .lucas 14528741 2 [.small 2, .small 5, .small 739, .small 983]]⟩,
  ⟨3767, 3797, [.lucas 3797 2 [.small 2, .small 13, .small 73], .lucas 14303297 3 [.small 2, .small 7, .lucas 4561 11 [.small 2, .small 3, .small 5, .small 19]]]⟩,
  ⟨3769, 3889, [.lucas 3889 11 [.small 2, .small 3], .lucas 14657639 31 [.small 2, .small 17, .lucas 431107 5 [.small 2, .small 3, .small 13, .lucas 5527 5 [.small 2, .small 3, .small 307]]]]⟩,
  ⟨3779, 3881, [.lucas 3881 13 [.small 2, .small 5, .small 97], .lucas 14666297 3 [.small 2, .small 241, .lucas 7607 5 [.small 2, .lucas 3803 2 [.small 2, .lucas 1901 2 [.small 2, .small 5, .small 19]]]]]⟩,
  ⟨3793, 4057, [.lucas 4057 5 [.small 2, .small 3, .small 13], .lucas 15388199 7 [.small 2, .small 7, .small 157, .lucas 7001 3 [.small 2, .small 5, .small 7]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence34 : Evidence 3673 124 15 group34 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group35 : List Row := [
  ⟨3797, 3989, [.lucas 3989 2 [.small 2, .small 997], .lucas 15146231 11 [.small 2, .small 5, .small 11, .small 19, .lucas 7247 5 [.small 2, .lucas 3623 5 [.small 2, .lucas 1811 6 [.small 2, .small 5, .small 181]]]]]⟩,
  ⟨3803, 3803, [.lucas 3803 2 [.small 2, .lucas 1901 2 [.small 2, .small 5, .small 19]], .lucas 14462807 5 [.small 2, .lucas 7231403 2 [.small 2, .lucas 3615701 2 [.small 2, .small 5, .small 11, .small 19, .small 173]]]]⟩,
  ⟨3821, 3929, [.lucas 3929 3 [.small 2, .small 491], .lucas 15012707 2 [.small 2, .small 281, .lucas 26713 10 [.small 2, .small 3, .small 7, .small 53]]]⟩,
  ⟨3823, 3847, [.lucas 3847 5 [.small 2, .small 3, .small 641], .lucas 14707079 7 [.small 2, .lucas 7353539 2 [.small 2, .small 53, .small 173, .small 401]]]⟩,
  ⟨3833, 3863, [.lucas 3863 5 [.small 2, .lucas 1931 2 [.small 2, .small 5, .small 193]], .lucas 14806877 2 [.small 2, .small 7, .small 59, .lucas 8963 2 [.small 2, .lucas 4481 3 [.small 2, .small 5, .small 7]]]]⟩,
  ⟨3847, 4003, [.lucas 4003 2 [.small 2, .small 3, .small 23, .small 29], .lucas 15399539 2 [.small 2, .small 7, .small 11, .small 19, .small 277]]⟩,
  ⟨3851, 3851, [.lucas 3851 2 [.small 2, .small 5, .small 7, .small 11], .lucas 14830199 13 [.small 2, .small 61, .lucas 121559 7 [.small 2, .lucas 60779 2 [.small 2, .lucas 30389 2 [.small 2, .small 71, .small 107]]]]]⟩,
  ⟨3853, 3907, [.lucas 3907 2 [.small 2, .small 3, .small 7, .small 31], .lucas 15053669 2 [.small 2, .small 7, .small 29, .lucas 18539 6 [.small 2, .small 13, .small 23, .small 31]]]⟩,
  ⟨3863, 3863, [.lucas 3863 5 [.small 2, .lucas 1931 2 [.small 2, .small 5, .small 193]], .lucas 14922767 5 [.small 2, .small 37, .small 421, .small 479]]⟩,
  ⟨3877, 4327, [.lucas 4327 3 [.small 2, .small 3, .small 7, .small 103], .lucas 16775777 3 [.small 2, .lucas 524243 2 [.small 2, .lucas 262121 3 [.small 2, .small 5, .lucas 6553 10 [.small 2, .small 3, .small 7, .small 13]]]]]⟩,
  ⟨3881, 4001, [.lucas 4001 3 [.small 2, .small 5], .lucas 15527879 11 [.small 2, .lucas 7763939 2 [.small 2, .small 7, .small 13, .small 29, .lucas 1471 6 [.small 2, .small 3, .small 5, .small 7]]]]⟩,
  ⟨3889, 4021, [.lucas 4021 2 [.small 2, .small 3, .small 5, .small 67], .lucas 15637667 2 [.small 2, .small 11, .small 67, .small 103]]⟩,
  ⟨3907, 3967, [.lucas 3967 6 [.small 2, .small 3, .small 661], .lucas 15499067 2 [.small 2, .small 11, .small 41, .lucas 17183 5 [.small 2, .small 11, .small 71]]]⟩,
  ⟨3911, 3911, [.lucas 3911 13 [.small 2, .small 5, .small 17, .small 23], .lucas 15295919 7 [.small 2, .small 11, .lucas 695269 2 [.small 2, .small 3, .small 7, .small 31, .small 89]]]⟩,
  ⟨3917, 3923, [.lucas 3923 2 [.small 2, .small 37, .small 53], .lucas 15366389 2 [.small 2, .small 61, .small 71, .small 887]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence35 : Evidence 3797 122 15 group35 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group36 : List Row := [
  ⟨3919, 4027, [.lucas 4027 3 [.small 2, .small 3, .small 11, .small 61], .lucas 15781811 6 [.small 2, .small 5, .small 11, .small 53, .lucas 2707 2 [.small 2, .small 3, .small 11, .small 41]]]⟩,
  ⟨3923, 4001, [.lucas 4001 3 [.small 2, .small 5], .lucas 15695921 3 [.small 2, .small 5, .small 31, .lucas 6329 3 [.small 2, .small 7, .small 113]]]⟩,
  ⟨3929, 3947, [.lucas 3947 2 [.small 2, .lucas 1973 2 [.small 2, .small 17, .small 29]], .lucas 15507761 6 [.small 2, .small 5, .lucas 193847 5 [.small 2, .small 103, .small 941]]]⟩,
  ⟨3931, 4051, [.lucas 4051 10 [.small 2, .small 3, .small 5], .lucas 15924479 7 [.small 2, .small 17, .lucas 27551 17 [.small 2, .small 5, .small 19, .small 29]]]⟩,
  ⟨3943, 3943, [.lucas 3943 3 [.small 2, .small 3, .small 73], .lucas 15547247 5 [.small 2, .small 11, .small 13, .lucas 54361 7 [.small 2, .small 3, .small 5, .small 151]]]⟩,
  ⟨3947, 3947, [.lucas 3947 2 [.small 2, .lucas 1973 2 [.small 2, .small 17, .small 29]], .lucas 15578807 5 [.small 2, .lucas 7789403 2 [.small 2, .lucas 1229 2 [.small 2, .small 307], .lucas 3169 7 [.small 2, .small 3, .small 11]]]]⟩,
  ⟨3967, 4177, [.lucas 4177 5 [.small 2, .small 3, .small 29], .lucas 16570157 2 [.small 2, .lucas 1877 2 [.small 2, .small 7, .small 67], .lucas 2207 5 [.small 2, .lucas 1103 5 [.small 2, .small 19, .small 29]]]]⟩,
  ⟨3989, 4127, [.lucas 4127 5 [.small 2, .lucas 2063 5 [.small 2, .lucas 1031 14 [.small 2, .small 5, .small 103]]], .lucas 16462601 12 [.small 2, .small 5, .small 7, .small 11, .lucas 1069 6 [.small 2, .small 3, .small 89]]]⟩,
  ⟨4001, 4019, [.lucas 4019 2 [.small 2, .small 7, .small 41], .lucas 16080017 3 [.small 2, .small 47, .lucas 21383 5 [.small 2, .lucas 10691 2 [.small 2, .small 5, .lucas 1069 6 [.small 2, .small 3, .small 89]]]]]⟩,
  ⟨4003, 4003, [.lucas 4003 2 [.small 2, .small 3, .small 23, .small 29], .lucas 16024007 5 [.small 2, .lucas 8012003 2 [.small 2, .lucas 4006001 6 [.small 2, .small 5, .lucas 2003 5 [.small 2, .small 7, .small 11, .small 13]]]]]⟩,
  ⟨4007, 4019, [.lucas 4019 2 [.small 2, .small 7, .small 41], .lucas 16104131 2 [.small 2, .small 5, .small 7, .lucas 230059 2 [.small 2, .small 3, .lucas 12781 2 [.small 2, .small 3, .small 5, .small 71]]]]⟩,
  ⟨4013, 4013, [.lucas 4013 2 [.small 2, .small 17, .small 59], .lucas 16104167 5 [.small 2, .small 13, .lucas 619391 13 [.small 2, .small 5, .small 23, .lucas 2693 2 [.small 2, .small 673]]]]⟩,
  ⟨4019, 4079, [.lucas 4079 11 [.small 2, .lucas 2039 7 [.small 2, .small 1019]], .lucas 16393499 2 [.small 2, .small 11, .small 709, .lucas 1051 7 [.small 2, .small 3, .small 5, .small 7]]]⟩,
  ⟨4021, 4093, [.lucas 4093 2 [.small 2, .small 3, .small 11, .small 31], .lucas 16457951 11 [.small 2, .small 5, .small 101, .lucas 3259 3 [.small 2, .small 3, .small 181]]]⟩,
  ⟨4027, 4057, [.lucas 4057 5 [.small 2, .small 3, .small 13], .lucas 16337537 3 [.small 2, .lucas 127637 2 [.small 2, .small 17, .lucas 1877 2 [.small 2, .small 7, .small 67]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence36 : Evidence 3919 130 15 group36 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group37 : List Row := [
  ⟨4049, 4079, [.lucas 4079 11 [.small 2, .lucas 2039 7 [.small 2, .small 1019]], .lucas 16515869 2 [.small 2, .lucas 4128967 3 [.small 2, .small 3, .small 19, .lucas 12073 7 [.small 2, .small 3, .small 503]]]]⟩,
  ⟨4051, 4051, [.lucas 4051 10 [.small 2, .small 3, .small 5], .lucas 16410599 7 [.small 2, .small 229, .lucas 35831 11 [.small 2, .small 5, .lucas 3583 3 [.small 2, .small 3, .small 199]]]]⟩,
  ⟨4057, 4129, [.lucas 4129 13 [.small 2, .small 3, .small 43], .lucas 16751351 7 [.small 2, .small 5, .small 7, .small 11, .small 19, .small 229]]⟩,
  ⟨4073, 4127, [.lucas 4127 5 [.small 2, .lucas 2063 5 [.small 2, .lucas 1031 14 [.small 2, .small 5, .small 103]]], .lucas 16809269 2 [.small 2, .small 7, .small 47, .small 53, .small 241]]⟩,
  ⟨4079, 4139, [.lucas 4139 2 [.small 2, .lucas 2069 2 [.small 2, .small 11, .small 47]], .lucas 16882979 2 [.small 2, .small 7, .small 269, .lucas 4483 2 [.small 2, .small 3, .small 83]]]⟩,
  ⟨4091, 4139, [.lucas 4139 2 [.small 2, .lucas 2069 2 [.small 2, .small 11, .small 47]], .lucas 16932647 5 [.small 2, .small 17, .small 23, .small 59, .small 367]]⟩,
  ⟨4093, 4093, [.lucas 4093 2 [.small 2, .small 3, .small 11, .small 31], .lucas 16752647 5 [.small 2, .small 109, .lucas 76847 5 [.small 2, .small 7, .small 11, .small 499]]]⟩,
  ⟨4099, 4111, [.lucas 4111 12 [.small 2, .small 3, .small 5, .small 137], .lucas 16850987 2 [.small 2, .small 19, .small 197, .lucas 2251 7 [.small 2, .small 3, .small 5]]]⟩,
  ⟨4111, 4231, [.lucas 4231 3 [.small 2, .small 3, .small 5, .small 47], .lucas 17393639 7 [.small 2, .small 113, .lucas 76963 3 [.small 2, .small 3, .small 101, .small 127]]]⟩,
  ⟨4127, 4259, [.lucas 4259 2 [.small 2, .lucas 2129 3 [.small 2, .small 7, .small 19]], .lucas 17576891 2 [.small 2, .small 5, .small 107, .lucas 16427 2 [.small 2, .small 43, .small 191]]]⟩,
  ⟨4129, 4297, [.lucas 4297 5 [.small 2, .small 3, .small 179], .lucas 17742311 11 [.small 2, .small 5, .small 701, .lucas 2531 2 [.small 2, .small 5, .small 11, .small 23]]]⟩,
  ⟨4133, 4157, [.lucas 4157 2 [.small 2, .lucas 1039 3 [.small 2, .small 3, .small 173]], .lucas 17180879 11 [.small 2, .small 11, .small 13, .lucas 4621 2 [.small 2, .small 3, .small 5, .small 7, .small 11]]]⟩,
  ⟨4139, 4157, [.lucas 4157 2 [.small 2, .lucas 1039 3 [.small 2, .small 3, .small 173]], .lucas 17205821 2 [.small 2, .small 5, .lucas 860291 6 [.small 2, .small 5, .lucas 86029 2 [.small 2, .small 3, .small 67, .small 107]]]]⟩,
  ⟨4153, 4153, [.lucas 4153 5 [.small 2, .small 3, .small 173], .lucas 17247407 5 [.small 2, .small 11, .small 241, .lucas 3253 2 [.small 2, .small 3, .small 271]]]⟩,
  ⟨4157, 4217, [.lucas 4217 3 [.small 2, .small 17, .small 31], .lucas 17530067 2 [.small 2, .small 31, .small 337, .small 839]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence37 : Evidence 4049 110 15 group37 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group38 : List Row := [
  ⟨4159, 4201, [.lucas 4201 11 [.small 2, .small 3, .small 5, .small 7], .lucas 17471957 2 [.small 2, .small 79, .lucas 55291 11 [.small 2, .small 3, .small 5, .small 19, .small 97]]]⟩,
  ⟨4177, 4327, [.lucas 4327 3 [.small 2, .small 3, .small 7, .small 103], .lucas 18073877 2 [.small 2, .lucas 4518469 6 [.small 2, .small 3, .small 313, .small 401]]]⟩,
  ⟨4201, 4243, [.lucas 4243 2 [.small 2, .small 3, .small 7, .small 101], .lucas 17824841 3 [.small 2, .small 5, .small 11, .small 17, .lucas 2383 5 [.small 2, .small 3, .small 397]]]⟩,
  ⟨4211, 4229, [.lucas 4229 2 [.small 2, .small 7, .small 151], .lucas 17808317 2 [.small 2, .small 17, .lucas 261887 5 [.small 2, .small 37, .lucas 3539 2 [.small 2, .small 29, .small 61]]]]⟩,
  ⟨4217, 4289, [.lucas 4289 3 [.small 2, .small 67], .lucas 18086711 13 [.small 2, .small 5, .small 37, .lucas 48883 2 [.small 2, .small 3, .lucas 8147 2 [.small 2, .lucas 4073 3 [.small 2, .small 509]]]]]⟩,
  ⟨4219, 4219, [.lucas 4219 2 [.small 2, .small 3, .small 19, .small 37], .lucas 17799959 11 [.small 2, .small 11, .small 419, .lucas 1931 2 [.small 2, .small 5, .small 193]]]⟩,
  ⟨4229, 4229, [.lucas 4229 2 [.small 2, .small 7, .small 151], .lucas 17884439 11 [.small 2, .small 11, .small 13, .lucas 62533 2 [.small 2, .small 3, .small 193]]]⟩,
  ⟨4231, 4423, [.lucas 4423 3 [.small 2, .small 3, .small 11, .small 67], .lucas 18713711 7 [.small 2, .small 5, .small 347, .lucas 5393 3 [.small 2, .small 337]]]⟩,
  ⟨4241, 4241, [.lucas 4241 3 [.small 2, .small 5, .small 53], .lucas 17986079 13 [.small 2, .small 11, .lucas 817549 6 [.small 2, .small 3, .small 193, .small 353]]]⟩,
  ⟨4243, 4327, [.lucas 4327 3 [.small 2, .small 3, .small 7, .small 103], .lucas 18359459 2 [.small 2, .small 13, .lucas 706133 2 [.small 2, .small 7, .lucas 25219 2 [.small 2, .small 3, .small 467]]]]⟩,
  ⟨4253, 4271, [.lucas 4271 7 [.small 2, .small 5, .small 7, .small 61], .lucas 18164561 3 [.small 2, .small 5, .small 47, .lucas 4831 3 [.small 2, .small 3, .small 5, .small 7, .small 23]]]⟩,
  ⟨4259, 4289, [.lucas 4289 3 [.small 2, .small 67], .lucas 18266849 3 [.small 2, .lucas 570839 11 [.small 2, .small 61, .lucas 4679 11 [.small 2, .lucas 2339 2 [.small 2, .small 7, .small 167]]]]]⟩,
  ⟨4261, 4621, [.lucas 4621 2 [.small 2, .small 3, .small 5, .small 7, .small 11], .lucas 19690079 13 [.small 2, .small 409, .lucas 24071 11 [.small 2, .small 5, .small 29, .small 83]]]⟩,
  ⟨4271, 4271, [.lucas 4271 7 [.small 2, .small 5, .small 7, .small 61], .lucas 18241439 13 [.small 2, .small 23, .small 541, .small 733]]⟩,
  ⟨4273, 4513, [.lucas 4513 7 [.small 2, .small 3, .small 47], .lucas 19284047 5 [.small 2, .small 31, .lucas 311033 3 [.small 2, .small 17, .lucas 2287 19 [.small 2, .small 3, .small 127]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence38 : Evidence 4159 124 15 group38 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group39 : List Row := [
  ⟨4283, 4397, [.lucas 4397 2 [.small 2, .small 7, .small 157], .lucas 18832349 2 [.small 2, .lucas 4708087 3 [.small 2, .small 3, .small 19, .lucas 41299 2 [.small 2, .small 3, .lucas 6883 2 [.small 2, .small 3, .small 31, .small 37]]]]]⟩,
  ⟨4289, 4391, [.lucas 4391 14 [.small 2, .small 5, .small 439], .lucas 18832997 2 [.small 2, .small 7, .small 13, .small 31, .lucas 1669 2 [.small 2, .small 3, .small 139]]]⟩,
  ⟨4297, 4363, [.lucas 4363 2 [.small 2, .small 3, .small 727], .lucas 18747809 3 [.small 2, .small 31, .lucas 18899 2 [.small 2, .small 11, .small 859]]]⟩,
  ⟨4327, 4357, [.lucas 4357 2 [.small 2, .small 3, .small 11], .lucas 18852737 3 [.small 2, .small 7, .small 53, .small 397]]⟩,
  ⟨4337, 4409, [.lucas 4409 3 [.small 2, .small 19, .small 29], .lucas 19121831 14 [.small 2, .small 5, .small 7, .small 13, .lucas 21013 2 [.small 2, .small 3, .small 17, .small 103]]]⟩,
  ⟨4339, 4357, [.lucas 4357 2 [.small 2, .small 3, .small 11], .lucas 18905021 2 [.small 2, .small 5, .small 17, .lucas 55603 2 [.small 2, .small 3, .lucas 3089 3 [.small 2, .small 193]]]]⟩,
  ⟨4349, 4349, [.lucas 4349 2 [.small 2, .lucas 1087 3 [.small 2, .small 3, .small 181]], .lucas 18913799 7 [.small 2, .lucas 9456899 2 [.small 2, .small 11, .small 409, .lucas 1051 7 [.small 2, .small 3, .small 5, .small 7]]]]⟩,
  ⟨4357, 4363, [.lucas 4363 2 [.small 2, .small 3, .small 727], .lucas 19009589 2 [.small 2, .small 13, .lucas 365569 11 [.small 2, .small 3, .small 7, .small 17]]]⟩,
  ⟨4363, 4423, [.lucas 4423 3 [.small 2, .small 3, .small 11, .small 67], .lucas 19297547 2 [.small 2, .small 137, .lucas 70429 10 [.small 2, .small 3, .lucas 5869 2 [.small 2, .small 3, .small 163]]]]⟩,
  ⟨4373, 4373, [.lucas 4373 2 [.small 2, .lucas 1093 5 [.small 2, .small 3, .small 7, .small 13]], .lucas 19123127 7 [.small 2, .small 11, .lucas 869233 5 [.small 2, .small 3, .small 7, .small 13, .small 199]]]⟩,
  ⟨4391, 4679, [.lucas 4679 11 [.small 2, .lucas 2339 2 [.small 2, .small 7, .small 167]], .lucas 20545487 5 [.small 2, .small 13, .small 17, .small 23, .small 43, .small 47]]⟩,
  ⟨4397, 4409, [.lucas 4409 3 [.small 2, .small 19, .small 29], .lucas 19386371 2 [.small 2, .small 5, .lucas 1938637 2 [.small 2, .small 3, .small 7, .small 157]]]⟩,
  ⟨4409, 4547, [.lucas 4547 2 [.small 2, .lucas 2273 3 [.small 2, .small 71]], .lucas 20047721 13 [.small 2, .small 5, .small 7, .small 11, .small 23, .small 283]]⟩,
  ⟨4421, 4493, [.lucas 4493 2 [.small 2, .lucas 1123 2 [.small 2, .small 3, .small 11, .small 17]], .lucas 19863551 7 [.small 2, .small 5, .small 7, .small 19, .small 29, .small 103]]⟩,
  ⟨4423, 4423, [.lucas 4423 3 [.small 2, .small 3, .small 11, .small 67], .lucas 19562927 10 [.small 2, .small 23, .lucas 425281 7 [.small 2, .small 3, .small 5, .small 443]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence39 : Evidence 4283 158 15 group39 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group40 : List Row := [
  ⟨4441, 4549, [.lucas 4549 6 [.small 2, .small 3, .small 379], .lucas 20202107 2 [.small 2, .small 421, .lucas 23993 3 [.small 2, .lucas 2999 17 [.small 2, .lucas 1499 2 [.small 2, .small 7, .small 107]]]]]⟩,
  ⟨4447, 4723, [.lucas 4723 2 [.small 2, .small 3, .small 787], .lucas 21003179 2 [.small 2, .small 7, .small 43, .small 139, .small 251]]⟩,
  ⟨4451, 4451, [.lucas 4451 2 [.small 2, .small 5, .small 89], .lucas 19811399 11 [.small 2, .small 1019, .lucas 9721 7 [.small 2, .small 3, .small 5]]]⟩,
  ⟨4457, 4583, [.lucas 4583 5 [.small 2, .small 29, .small 79], .lucas 20426429 2 [.small 2, .small 11, .lucas 464237 2 [.small 2, .small 17, .lucas 6827 2 [.small 2, .lucas 3413 2 [.small 2, .small 853]]]]]⟩,
  ⟨4463, 4481, [.lucas 4481 3 [.small 2, .small 5, .small 7], .lucas 19998701 2 [.small 2, .small 5, .small 227, .small 881]]⟩,
  ⟨4481, 4493, [.lucas 4493 2 [.small 2, .lucas 1123 2 [.small 2, .small 3, .small 11, .small 17]], .lucas 20133131 2 [.small 2, .small 5, .lucas 2013313 5 [.small 2, .small 3, .small 7, .small 107]]]⟩,
  ⟨4483, 4561, [.lucas 4561 11 [.small 2, .small 3, .small 5, .small 19], .lucas 20446961 3 [.small 2, .small 5, .lucas 255587 2 [.small 2, .small 47, .lucas 2719 3 [.small 2, .small 3, .small 151]]]]⟩,
  ⟨4493, 4673, [.lucas 4673 3 [.small 2, .small 73], .lucas 20995787 5 [.small 2, .small 7, .lucas 1499699 2 [.small 2, .small 41, .lucas 18289 13 [.small 2, .small 3, .small 127]]]]⟩,
  ⟨4507, 4507, [.lucas 4507 2 [.small 2, .small 3, .small 751], .lucas 20313047 10 [.small 2, .small 13, .lucas 781271 7 [.small 2, .small 5, .small 7, .lucas 11161 7 [.small 2, .small 3, .small 5, .small 31]]]]⟩,
  ⟨4513, 4663, [.lucas 4663 3 [.small 2, .small 3, .small 7, .small 37], .lucas 21044117 2 [.small 2, .small 71, .lucas 74099 2 [.small 2, .lucas 37049 6 [.small 2, .small 11, .small 421]]]]⟩,
  ⟨4517, 4643, [.lucas 4643 5 [.small 2, .small 11, .small 211], .lucas 20972429 2 [.small 2, .small 19, .small 107, .lucas 2579 2 [.small 2, .lucas 1289 6 [.small 2, .small 7, .small 23]]]]⟩,
  ⟨4519, 4639, [.lucas 4639 3 [.small 2, .small 3, .small 773], .lucas 20963639 7 [.small 2, .lucas 10481819 2 [.small 2, .small 29, .small 127, .lucas 1423 3 [.small 2, .small 3, .small 79]]]]⟩,
  ⟨4523, 4547, [.lucas 4547 2 [.small 2, .lucas 2273 3 [.small 2, .small 71]], .lucas 20566079 7 [.small 2, .small 13, .lucas 791003 2 [.small 2, .small 67, .lucas 5903 5 [.small 2, .small 13, .small 227]]]]⟩,
  ⟨4547, 4733, [.lucas 4733 5 [.small 2, .small 7, .small 13], .lucas 21520949 2 [.small 2, .lucas 5380237 5 [.small 2, .small 3, .small 31, .lucas 1607 5 [.small 2, .small 11, .small 73]]]]⟩,
  ⟨4549, 4621, [.lucas 4621 2 [.small 2, .small 3, .small 5, .small 7, .small 11], .lucas 21020927 5 [.small 2, .lucas 10510463 5 [.small 2, .lucas 1223 5 [.small 2, .small 13, .small 47], .lucas 4297 5 [.small 2, .small 3, .small 179]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence40 : Evidence 4441 120 15 group40 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group41 : List Row := [
  ⟨4561, 4663, [.lucas 4663 3 [.small 2, .small 3, .small 7, .small 37], .lucas 21267941 10 [.small 2, .small 5, .lucas 1063397 2 [.small 2, .small 83, .lucas 3203 2 [.small 2, .lucas 1601 3 [.small 2, .small 5]]]]]⟩,
  ⟨4567, 4603, [.lucas 4603 2 [.small 2, .small 3, .small 13, .small 59], .lucas 21021899 2 [.small 2, .lucas 10510949 2 [.small 2, .small 7, .lucas 375391 6 [.small 2, .small 3, .small 5, .small 43, .small 97]]]]⟩,
  ⟨4583, 4583, [.lucas 4583 5 [.small 2, .small 29, .small 79], .lucas 21003887 5 [.small 2, .small 61, .small 107, .lucas 1609 7 [.small 2, .small 3, .small 67]]]⟩,
  ⟨4591, 4621, [.lucas 4621 2 [.small 2, .small 3, .small 5, .small 7, .small 11], .lucas 21215009 3 [.small 2, .small 29, .lucas 22861 2 [.small 2, .small 3, .small 5, .small 127]]]⟩,
  ⟨4597, 4657, [.lucas 4657 15 [.small 2, .small 3, .small 97], .lucas 21408227 5 [.small 2, .small 7, .small 389, .lucas 3931 2 [.small 2, .small 3, .small 5, .small 131]]]⟩,
  ⟨4603, 4657, [.lucas 4657 15 [.small 2, .small 3, .small 97], .lucas 21436169 3 [.small 2, .small 13, .small 53, .lucas 3889 11 [.small 2, .small 3]]]⟩,
  ⟨4621, 4621, [.lucas 4621 2 [.small 2, .small 3, .small 5, .small 7, .small 11], .lucas 21353639 13 [.small 2, .small 887, .lucas 12037 5 [.small 2, .small 3, .small 17, .small 59]]]⟩,
  ⟨4637, 4703, [.lucas 4703 5 [.small 2, .lucas 2351 13 [.small 2, .small 5, .small 47]], .lucas 21807809 3 [.small 2, .small 11, .lucas 30977 3 [.small 2, .small 11]]]⟩,
  ⟨4639, 4651, [.lucas 4651 3 [.small 2, .small 3, .small 5, .small 31], .lucas 21575987 2 [.small 2, .small 419, .lucas 25747 2 [.small 2, .small 3, .small 7, .small 613]]]⟩,
  ⟨4643, 4643, [.lucas 4643 5 [.small 2, .small 11, .small 211], .lucas 21557447 5 [.small 2, .small 71, .lucas 151813 2 [.small 2, .small 3, .lucas 4217 3 [.small 2, .small 17, .small 31]]]]⟩,
  ⟨4649, 4649, [.lucas 4649 3 [.small 2, .small 7, .small 83], .lucas 21613199 11 [.small 2, .lucas 10806599 11 [.small 2, .small 11, .small 409, .lucas 1201 11 [.small 2, .small 3, .small 5]]]]⟩,
  ⟨4651, 4783, [.lucas 4783 6 [.small 2, .small 3, .small 797], .lucas 22245731 2 [.small 2, .small 5, .small 13, .small 211, .small 811]]⟩,
  ⟨4657, 4729, [.lucas 4729 17 [.small 2, .small 3, .small 197], .lucas 22022951 11 [.small 2, .small 5, .small 337, .lucas 1307 2 [.small 2, .small 653]]]⟩,
  ⟨4663, 4861, [.lucas 4861 11 [.small 2, .small 3, .small 5], .lucas 22666841 11 [.small 2, .small 5, .small 7, .lucas 80953 7 [.small 2, .small 3, .lucas 3373 5 [.small 2, .small 3, .small 281]]]]⟩,
  ⟨4673, 4931, [.lucas 4931 6 [.small 2, .small 5, .small 17, .small 29], .lucas 23042561 3 [.small 2, .small 5, .lucas 9001 7 [.small 2, .small 3, .small 5]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence41 : Evidence 4561 118 15 group41 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group42 : List Row := [
  ⟨4679, 4751, [.lucas 4751 19 [.small 2, .small 5, .small 19], .lucas 22229927 5 [.small 2, .lucas 11114963 5 [.small 2, .small 19, .small 367, .small 797]]]⟩,
  ⟨4691, 4703, [.lucas 4703 5 [.small 2, .lucas 2351 13 [.small 2, .small 5, .small 47]], .lucas 22061771 2 [.small 2, .small 5, .small 31, .lucas 71167 3 [.small 2, .small 3, .small 29, .small 409]]]⟩,
  ⟨4703, 4787, [.lucas 4787 2 [.small 2, .lucas 2393 3 [.small 2, .small 13, .small 23]], .lucas 22513259 2 [.small 2, .lucas 11256629 2 [.small 2, .small 241, .lucas 11677 2 [.small 2, .small 3, .small 7, .small 139]]]]⟩,
  ⟨4721, 4793, [.lucas 4793 3 [.small 2, .small 599], .lucas 22627751 11 [.small 2, .small 5, .lucas 90511 3 [.small 2, .small 3, .small 5, .small 7, .small 431]]]⟩,
  ⟨4723, 4723, [.lucas 4723 2 [.small 2, .small 3, .small 787], .lucas 22306727 5 [.small 2, .small 13, .lucas 857951 17 [.small 2, .small 5, .lucas 17159 7 [.small 2, .small 23, .small 373]]]]⟩,
  ⟨4729, 4957, [.lucas 4957 2 [.small 2, .small 3, .small 7, .small 59], .lucas 23441651 6 [.small 2, .small 5, .small 631, .small 743]]⟩,
  ⟨4733, 4931, [.lucas 4931 6 [.small 2, .small 5, .small 17, .small 29], .lucas 23338421 2 [.small 2, .small 5, .small 7, .lucas 166703 5 [.small 2, .small 17, .lucas 4903 3 [.small 2, .small 3, .small 19, .small 43]]]]⟩,
  ⟨4751, 4919, [.lucas 4919 13 [.small 2, .lucas 2459 2 [.small 2, .lucas 1229 2 [.small 2, .small 307]]], .lucas 23370167 5 [.small 2, .small 499, .lucas 23417 3 [.small 2, .lucas 2927 5 [.small 2, .small 7, .small 11, .small 19]]]]⟩,
  ⟨4759, 4861, [.lucas 4861 11 [.small 2, .small 3, .small 5], .lucas 23133497 3 [.small 2, .lucas 2891687 5 [.small 2, .small 7, .small 19, .lucas 1553 3 [.small 2, .small 97]]]]⟩,
  ⟨4783, 4903, [.lucas 4903 3 [.small 2, .small 3, .small 19, .small 43], .lucas 23451047 5 [.small 2, .lucas 1237 2 [.small 2, .small 3, .small 103], .lucas 9479 7 [.small 2, .small 7, .small 677]]]⟩,
  ⟨4787, 4943, [.lucas 4943 7 [.small 2, .small 7, .small 353], .lucas 23662139 2 [.small 2, .small 83, .lucas 142543 3 [.small 2, .small 3, .lucas 7919 7 [.small 2, .small 37, .small 107]]]]⟩,
  ⟨4789, 5107, [.lucas 5107 2 [.small 2, .small 3, .small 23, .small 37], .lucas 24457421 10 [.small 2, .small 5, .small 13, .small 109, .small 863]]⟩,
  ⟨4793, 4793, [.lucas 4793 3 [.small 2, .small 599], .lucas 22972847 5 [.small 2, .small 13, .lucas 67967 5 [.small 2, .small 17, .lucas 1999 3 [.small 2, .small 3, .small 37]]]]⟩,
  ⟨4799, 4817, [.lucas 4817 3 [.small 2, .small 7, .small 43], .lucas 23116781 2 [.small 2, .small 5, .small 563, .lucas 2053 2 [.small 2, .small 3, .small 19]]]⟩,
  ⟨4801, 4861, [.lucas 4861 11 [.small 2, .small 3, .small 5], .lucas 23337659 2 [.small 2, .small 541, .lucas 21569 3 [.small 2, .small 337]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence42 : Evidence 4679 134 15 group42 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group43 : List Row := [
  ⟨4813, 4933, [.lucas 4933 2 [.small 2, .small 3, .small 137], .lucas 23742527 5 [.small 2, .small 41, .lucas 289543 5 [.small 2, .small 3, .small 11, .small 41, .small 107]]]⟩,
  ⟨4817, 4877, [.lucas 4877 2 [.small 2, .small 23, .small 53], .lucas 23492507 2 [.small 2, .lucas 11746253 2 [.small 2, .small 7, .small 17, .lucas 24677 2 [.small 2, .small 31, .small 199]]]]⟩,
  ⟨4831, 4861, [.lucas 4861 11 [.small 2, .small 3, .small 5], .lucas 23483489 3 [.small 2, .small 7, .small 41, .lucas 2557 2 [.small 2, .small 3, .small 71]]]⟩,
  ⟨4861, 4969, [.lucas 4969 11 [.small 2, .small 3, .small 23], .lucas 24154307 2 [.small 2, .small 11, .lucas 1097923 5 [.small 2, .small 3, .small 7, .lucas 26141 2 [.small 2, .small 5, .lucas 1307 2 [.small 2, .small 653]]]]]⟩,
  ⟨4871, 4931, [.lucas 4931 6 [.small 2, .small 5, .small 17, .small 29], .lucas 24018899 2 [.small 2, .small 73, .lucas 164513 3 [.small 2, .small 53, .small 97]]]⟩,
  ⟨4877, 4973, [.lucas 4973 2 [.small 2, .small 11, .small 113], .lucas 24253319 17 [.small 2, .small 151, .lucas 80309 2 [.small 2, .small 17, .lucas 1181 7 [.small 2, .small 5, .small 59]]]]⟩,
  ⟨4889, 5021, [.lucas 5021 3 [.small 2, .small 5, .small 251], .lucas 24547667 2 [.small 2, .small 11, .small 13, .lucas 85831 3 [.small 2, .small 3, .small 5, .lucas 2861 2 [.small 2, .small 5, .small 11, .small 13]]]]⟩,
  ⟨4903, 5023, [.lucas 5023 3 [.small 2, .small 3, .small 31], .lucas 24627767 5 [.small 2, .lucas 3221 10 [.small 2, .small 5, .small 7, .small 23], .lucas 3823 3 [.small 2, .small 3, .small 7, .small 13]]]⟩,
  ⟨4909, 5011, [.lucas 5011 2 [.small 2, .small 3, .small 5, .small 167], .lucas 24598997 2 [.small 2, .small 19, .small 31, .small 53, .small 197]]⟩,
  ⟨4919, 4931, [.lucas 4931 6 [.small 2, .small 5, .small 17, .small 29], .lucas 24255587 2 [.small 2, .lucas 12127793 3 [.small 2, .small 271, .lucas 2797 2 [.small 2, .small 3, .small 233]]]]⟩,
  ⟨4931, 4943, [.lucas 4943 7 [.small 2, .small 7, .small 353], .lucas 24373931 2 [.small 2, .small 5, .small 7, .small 67, .lucas 5197 7 [.small 2, .small 3, .small 433]]]⟩,
  ⟨4933, 4951, [.lucas 4951 6 [.small 2, .small 3, .small 5, .small 11], .lucas 24423281 3 [.small 2, .small 5, .small 7, .lucas 43613 2 [.small 2, .lucas 10903 3 [.small 2, .small 3, .small 23, .small 79]]]]⟩,
  ⟨4937, 5087, [.lucas 5087 5 [.small 2, .lucas 2543 5 [.small 2, .small 31, .small 41]], .lucas 25114517 3 [.small 2, .small 7, .lucas 896947 2 [.small 2, .small 3, .lucas 149491 2 [.small 2, .small 3, .small 5, .small 11, .small 151]]]]⟩,
  ⟨4943, 5051, [.lucas 5051 2 [.small 2, .small 5, .small 101], .lucas 24967091 2 [.small 2, .small 5, .small 31, .small 43, .lucas 1873 10 [.small 2, .small 3, .small 13]]]⟩,
  ⟨4951, 4951, [.lucas 4951 6 [.small 2, .small 3, .small 5, .small 11], .lucas 24512399 7 [.small 2, .small 311, .lucas 39409 7 [.small 2, .small 3, .small 821]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence43 : Evidence 4813 144 15 group43 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group44 : List Row := [
  ⟨4957, 4957, [.lucas 4957 2 [.small 2, .small 3, .small 7, .small 59], .lucas 24571847 5 [.small 2, .small 13, .small 97, .lucas 9743 5 [.small 2, .lucas 4871 11 [.small 2, .small 5, .small 487]]]]⟩,
  ⟨4967, 5087, [.lucas 5087 5 [.small 2, .lucas 2543 5 [.small 2, .small 31, .small 41]], .lucas 25267127 5 [.small 2, .lucas 12633563 2 [.small 2, .small 1019, .lucas 6199 3 [.small 2, .small 3, .lucas 1033 5 [.small 2, .small 3, .small 43]]]]]⟩,
  ⟨4969, 4999, [.lucas 4999 3 [.small 2, .small 3, .small 7, .small 17], .lucas 24840029 2 [.small 2, .small 367, .lucas 16921 17 [.small 2, .small 3, .small 5, .small 47]]]⟩,
  ⟨4973, 5171, [.lucas 5171 2 [.small 2, .small 5, .small 11, .small 47], .lucas 25715381 2 [.small 2, .small 5, .small 23, .lucas 55903 11 [.small 2, .small 3, .small 7, .small 11]]]⟩,
  ⟨4987, 5023, [.lucas 5023 3 [.small 2, .small 3, .small 31], .lucas 25049699 2 [.small 2, .small 263, .lucas 47623 3 [.small 2, .small 3, .lucas 7937 3 [.small 2, .small 31]]]]⟩,
  ⟨4993, 4993, [.lucas 4993 5 [.small 2, .small 3, .small 13], .lucas 24930047 5 [.small 2, .small 83, .small 179, .small 839]]⟩,
  ⟨4999, 5107, [.lucas 5107 2 [.small 2, .small 3, .small 23, .small 37], .lucas 25529891 2 [.small 2, .small 5, .small 59, .lucas 43271 13 [.small 2, .small 5, .lucas 4327 3 [.small 2, .small 3, .small 7, .small 103]]]]⟩,
  ⟨5003, 5051, [.lucas 5051 2 [.small 2, .small 5, .small 101], .lucas 25270151 7 [.small 2, .small 5, .small 229, .lucas 2207 5 [.small 2, .lucas 1103 5 [.small 2, .small 19, .small 29]]]]⟩,
  ⟨5009, 5087, [.lucas 5087 5 [.small 2, .lucas 2543 5 [.small 2, .small 31, .small 41]], .lucas 25480781 2 [.small 2, .small 5, .small 13, .small 23, .lucas 4261 2 [.small 2, .small 3, .small 5, .small 71]]]⟩,
  ⟨5011, 5011, [.lucas 5011 2 [.small 2, .small 3, .small 5, .small 167], .lucas 25110119 11 [.small 2, .small 11, .small 107, .lucas 10667 2 [.small 2, .lucas 5333 2 [.small 2, .small 31, .small 43]]]]⟩,
  ⟨5021, 5381, [.lucas 5381 3 [.small 2, .small 5, .small 269], .lucas 27017999 7 [.small 2, .small 7, .small 17, .small 61, .lucas 1861 2 [.small 2, .small 3, .small 5, .small 31]]]⟩,
  ⟨5023, 5101, [.lucas 5101 6 [.small 2, .small 3, .small 5, .small 17], .lucas 25622321 3 [.small 2, .small 5, .small 53, .lucas 6043 5 [.small 2, .small 3, .small 19, .small 53]]]⟩,
  ⟨5039, 5081, [.lucas 5081 3 [.small 2, .small 5, .small 127], .lucas 25603157 2 [.small 2, .small 17, .small 47, .lucas 8011 14 [.small 2, .small 3, .small 5, .small 89]]]⟩,
  ⟨5051, 5519, [.lucas 5519 13 [.small 2, .small 31, .small 89], .lucas 27876467 2 [.small 2, .small 37, .lucas 376709 2 [.small 2, .small 41, .lucas 2297 5 [.small 2, .small 7, .small 41]]]]⟩,
  ⟨5059, 5101, [.lucas 5101 6 [.small 2, .small 3, .small 5, .small 17], .lucas 25805957 3 [.small 2, .small 11, .lucas 586499 2 [.small 2, .small 11, .small 53, .small 503]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence44 : Evidence 4957 120 15 group44 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group45 : List Row := [
  ⟨5077, 5323, [.lucas 5323 5 [.small 2, .small 3, .small 887], .lucas 27024869 3 [.small 2, .small 13, .small 29, .lucas 17921 3 [.small 2, .small 5, .small 7]]]⟩,
  ⟨5081, 5153, [.lucas 5153 5 [.small 2, .small 7, .small 23], .lucas 26182391 11 [.small 2, .small 5, .small 13, .lucas 201403 3 [.small 2, .small 3, .small 67, .small 167]]]⟩,
  ⟨5087, 5087, [.lucas 5087 5 [.small 2, .lucas 2543 5 [.small 2, .small 31, .small 41]], .lucas 25877567 5 [.small 2, .small 11, .small 13, .lucas 90481 14 [.small 2, .small 3, .small 5, .small 13, .small 29]]]⟩,
  ⟨5099, 5279, [.lucas 5279 7 [.small 2, .small 7, .small 13, .small 29], .lucas 26917619 2 [.small 2, .small 7, .small 13, .small 131, .lucas 1129 11 [.small 2, .small 3, .small 47]]]⟩,
  ⟨5101, 5419, [.lucas 5419 3 [.small 2, .small 3, .small 7, .small 43], .lucas 27642317 3 [.small 2, .small 13, .small 103, .small 397]]⟩,
  ⟨5107, 5119, [.lucas 5119 3 [.small 2, .small 3, .small 853], .lucas 26142731 2 [.small 2, .small 5, .small 67, .lucas 39019 2 [.small 2, .small 3, .small 7, .small 929]]]⟩,
  ⟨5113, 5443, [.lucas 5443 2 [.small 2, .small 3, .small 907], .lucas 27830057 3 [.small 2, .small 211, .lucas 16487 5 [.small 2, .lucas 8243 2 [.small 2, .small 13, .small 317]]]]⟩,
  ⟨5119, 5119, [.lucas 5119 3 [.small 2, .small 3, .small 853], .lucas 26204159 7 [.small 2, .lucas 13102079 7 [.small 2, .small 11, .lucas 595549 2 [.small 2, .small 3, .small 71, .small 233]]]]⟩,
  ⟨5147, 5189, [.lucas 5189 2 [.small 2, .lucas 1297 10 [.small 2, .small 3]], .lucas 26707781 2 [.small 2, .small 5, .small 11, .small 73, .lucas 1663 3 [.small 2, .small 3, .small 277]]]⟩,
  ⟨5153, 5153, [.lucas 5153 5 [.small 2, .small 7, .small 23], .lucas 26553407 5 [.small 2, .small 11, .lucas 1206973 2 [.small 2, .small 3, .small 13, .lucas 2579 2 [.small 2, .lucas 1289 6 [.small 2, .small 7, .small 23]]]]]⟩,
  ⟨5167, 5197, [.lucas 5197 7 [.small 2, .small 3, .small 433], .lucas 26852897 3 [.small 2, .small 7, .small 313, .small 383]]⟩,
  ⟨5171, 5189, [.lucas 5189 2 [.small 2, .lucas 1297 10 [.small 2, .small 3]], .lucas 26832317 2 [.small 2, .small 7, .small 967, .small 991]]⟩,
  ⟨5179, 5347, [.lucas 5347 3 [.small 2, .small 3, .small 11], .lucas 27692111 13 [.small 2, .small 5, .small 173, .lucas 16007 5 [.small 2, .small 53, .small 151]]]⟩,
  ⟨5189, 5297, [.lucas 5297 3 [.small 2, .small 331], .lucas 27486131 7 [.small 2, .small 5, .small 7, .small 263, .lucas 1493 2 [.small 2, .small 373]]]⟩,
  ⟨5197, 5227, [.lucas 5227 2 [.small 2, .small 3, .small 13, .small 67], .lucas 27164717 2 [.small 2, .lucas 1831 3 [.small 2, .small 3, .small 5, .small 61], .lucas 3709 2 [.small 2, .small 3, .small 103]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence45 : Evidence 5077 132 15 group45 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group46 : List Row := [
  ⟨5209, 5209, [.lucas 5209 17 [.small 2, .small 3, .small 7, .small 31], .lucas 27133679 11 [.small 2, .small 11, .small 13, .lucas 94873 5 [.small 2, .small 3, .small 59, .small 67]]]⟩,
  ⟨5227, 5233, [.lucas 5233 10 [.small 2, .small 3, .small 109], .lucas 27352889 3 [.small 2, .small 23, .small 61, .lucas 2437 2 [.small 2, .small 3, .small 7, .small 29]]]⟩,
  ⟨5231, 5261, [.lucas 5261 2 [.small 2, .small 5, .small 263], .lucas 27520289 3 [.small 2, .lucas 860009 3 [.small 2, .small 193, .small 557]]]⟩,
  ⟨5233, 5281, [.lucas 5281 7 [.small 2, .small 3, .small 5, .small 11], .lucas 27635471 13 [.small 2, .small 5, .small 241, .lucas 11467 5 [.small 2, .small 3, .small 7, .small 13]]]⟩,
  ⟨5237, 5387, [.lucas 5387 2 [.small 2, .lucas 2693 2 [.small 2, .small 673]], .lucas 28211717 3 [.small 2, .small 13, .lucas 542533 2 [.small 2, .small 3, .small 29, .lucas 1559 19 [.small 2, .small 19, .small 41]]]]⟩,
  ⟨5261, 5273, [.lucas 5273 3 [.small 2, .small 659], .lucas 27741251 2 [.small 2, .small 5, .lucas 22193 3 [.small 2, .small 19, .small 73]]]⟩,
  ⟨5273, 5441, [.lucas 5441 3 [.small 2, .small 5, .small 17], .lucas 28690391 7 [.small 2, .small 5, .small 17, .small 71, .lucas 2377 5 [.small 2, .small 3, .small 11]]]⟩,
  ⟨5279, 5279, [.lucas 5279 7 [.small 2, .small 7, .small 13, .small 29], .lucas 27867839 17 [.small 2, .lucas 13933919 17 [.small 2, .lucas 1361 3 [.small 2, .small 5, .small 17], .lucas 5119 3 [.small 2, .small 3, .small 853]]]]⟩,
  ⟨5281, 5563, [.lucas 5563 2 [.small 2, .small 3, .small 103], .lucas 29378201 3 [.small 2, .small 5, .lucas 146891 2 [.small 2, .small 5, .small 37, .small 397]]]⟩,
  ⟨5297, 5309, [.lucas 5309 2 [.small 2, .lucas 1327 3 [.small 2, .small 3, .small 13, .small 17]], .lucas 28121771 2 [.small 2, .small 5, .small 131, .lucas 21467 2 [.small 2, .lucas 10733 2 [.small 2, .lucas 2683 2 [.small 2, .small 3, .small 149]]]]]⟩,
  ⟨5303, 5441, [.lucas 5441 3 [.small 2, .small 5, .small 17], .lucas 28853621 3 [.small 2, .small 5, .small 97, .small 107, .small 139]]⟩,
  ⟨5309, 5399, [.lucas 5399 7 [.small 2, .lucas 2699 2 [.small 2, .small 19, .small 71]], .lucas 28663289 3 [.small 2, .small 313, .lucas 11447 5 [.small 2, .small 59, .small 97]]]⟩,
  ⟨5323, 5527, [.lucas 5527 5 [.small 2, .small 3, .small 307], .lucas 29420219 2 [.small 2, .lucas 14710109 2 [.small 2, .small 7, .lucas 525361 13 [.small 2, .small 3, .small 5, .small 11, .small 199]]]]⟩,
  ⟨5333, 5333, [.lucas 5333 2 [.small 2, .small 31, .small 43], .lucas 28440887 5 [.small 2, .small 131, .lucas 108553 5 [.small 2, .small 3, .lucas 4523 5 [.small 2, .small 7, .small 17, .small 19]]]]⟩,
  ⟨5347, 5419, [.lucas 5419 3 [.small 2, .small 3, .small 7, .small 43], .lucas 28975391 7 [.small 2, .small 5, .small 31, .small 151, .small 619]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence46 : Evidence 5209 142 15 group46 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group47 : List Row := [
  ⟨5351, 5381, [.lucas 5381 3 [.small 2, .small 5, .small 269], .lucas 28793729 3 [.small 2, .lucas 224951 17 [.small 2, .small 5, .small 11, .small 409]]]⟩,
  ⟨5381, 5483, [.lucas 5483 2 [.small 2, .lucas 2741 2 [.small 2, .small 5, .small 137]], .lucas 29504021 2 [.small 2, .small 5, .small 7, .small 13, .small 29, .small 43]]⟩,
  ⟨5387, 5417, [.lucas 5417 3 [.small 2, .small 677], .lucas 29181377 3 [.small 2, .small 7, .small 53, .lucas 1229 2 [.small 2, .small 307]]]⟩,
  ⟨5393, 5441, [.lucas 5441 3 [.small 2, .small 5, .small 17], .lucas 29343311 7 [.small 2, .small 5, .small 911, .lucas 3221 10 [.small 2, .small 5, .small 7, .small 23]]]⟩,
  ⟨5399, 5399, [.lucas 5399 7 [.small 2, .lucas 2699 2 [.small 2, .small 19, .small 71]], .lucas 29149199 7 [.small 2, .small 13, .small 421, .lucas 2663 5 [.small 2, .small 11]]]⟩,
  ⟨5407, 5413, [.lucas 5413 5 [.small 2, .small 3, .small 11, .small 41], .lucas 29268089 3 [.small 2, .lucas 1753 7 [.small 2, .small 3, .small 73], .lucas 2087 5 [.small 2, .small 7, .small 149]]]⟩,
  ⟨5413, 5431, [.lucas 5431 3 [.small 2, .small 3, .small 5, .small 181], .lucas 29398001 6 [.small 2, .small 5, .lucas 14699 2 [.small 2, .lucas 7349 2 [.small 2, .small 11, .small 167]]]]⟩,
  ⟨5417, 5483, [.lucas 5483 2 [.small 2, .lucas 2741 2 [.small 2, .small 5, .small 137]], .lucas 29701409 3 [.small 2, .small 11, .small 19, .lucas 4441 21 [.small 2, .small 3, .small 5, .small 37]]]⟩,
  ⟨5419, 5449, [.lucas 5449 7 [.small 2, .small 3, .small 227], .lucas 29528129 3 [.small 2, .small 7, .small 19, .lucas 3469 2 [.small 2, .small 3, .small 17]]]⟩,
  ⟨5431, 5581, [.lucas 5581 6 [.small 2, .small 3, .small 5, .small 31], .lucas 30310409 3 [.small 2, .lucas 1409 3 [.small 2, .small 11], .lucas 2689 19 [.small 2, .small 3, .small 7]]]⟩,
  ⟨5437, 5449, [.lucas 5449 7 [.small 2, .small 3, .small 227], .lucas 29626211 2 [.small 2, .small 5, .lucas 2962621 10 [.small 2, .small 3, .small 5, .small 109, .small 151]]]⟩,
  ⟨5441, 5501, [.lucas 5501 2 [.small 2, .small 5, .small 11], .lucas 29930939 2 [.small 2, .small 137, .small 313, .small 349]]⟩,
  ⟨5443, 5581, [.lucas 5581 6 [.small 2, .small 3, .small 5, .small 31], .lucas 30377381 2 [.small 2, .small 5, .small 11, .lucas 138079 3 [.small 2, .small 3, .lucas 2557 2 [.small 2, .small 3, .small 71]]]]⟩,
  ⟨5449, 5479, [.lucas 5479 3 [.small 2, .small 3, .small 11, .small 83], .lucas 29855069 2 [.small 2, .lucas 2393 3 [.small 2, .small 13, .small 23], .lucas 3119 7 [.small 2, .lucas 1559 19 [.small 2, .small 19, .small 41]]]]⟩,
  ⟨5471, 5501, [.lucas 5501 2 [.small 2, .small 5, .small 11], .lucas 30095969 3 [.small 2, .small 7, .small 29, .small 41, .small 113]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence47 : Evidence 5351 126 15 group47 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group48 : List Row := [
  ⟨5477, 5483, [.lucas 5483 2 [.small 2, .lucas 2741 2 [.small 2, .small 5, .small 137]], .lucas 30030389 2 [.small 2, .lucas 7507597 2 [.small 2, .small 3, .small 37, .small 457]]]⟩,
  ⟨5479, 5527, [.lucas 5527 5 [.small 2, .small 3, .small 307], .lucas 30282431 7 [.small 2, .small 5, .small 97, .lucas 31219 10 [.small 2, .small 3, .small 11, .small 43]]]⟩,
  ⟨5483, 5483, [.lucas 5483 2 [.small 2, .lucas 2741 2 [.small 2, .small 5, .small 137]], .lucas 30063287 5 [.small 2, .small 11, .small 769, .lucas 1777 5 [.small 2, .small 3, .small 37]]]⟩,
  ⟨5501, 5501, [.lucas 5501 2 [.small 2, .small 5, .small 11], .lucas 30260999 13 [.small 2, .small 683, .lucas 22153 5 [.small 2, .small 3, .small 13, .small 71]]]⟩,
  ⟨5503, 5521, [.lucas 5521 11 [.small 2, .small 3, .small 5, .small 23], .lucas 30382061 2 [.small 2, .small 5, .small 17, .small 193, .small 463]]⟩,
  ⟨5507, 5903, [.lucas 5903 5 [.small 2, .small 13, .small 227], .lucas 32507819 2 [.small 2, .small 7, .small 191, .lucas 12157 2 [.small 2, .small 3, .small 1013]]]⟩,
  ⟨5519, 5531, [.lucas 5531 10 [.small 2, .small 5, .small 7, .small 79], .lucas 30525587 2 [.small 2, .small 7, .small 13, .small 179, .small 937]]⟩,
  ⟨5521, 5749, [.lucas 5749 2 [.small 2, .small 3, .small 479], .lucas 31740227 2 [.small 2, .small 7, .lucas 2267159 11 [.small 2, .lucas 1133579 2 [.small 2, .small 19, .small 23, .lucas 1297 10 [.small 2, .small 3]]]]]⟩,
  ⟨5527, 5659, [.lucas 5659 2 [.small 2, .small 3, .small 23, .small 41], .lucas 31277291 2 [.small 2, .small 5, .small 11, .lucas 25849 7 [.small 2, .small 3, .small 359]]]⟩,
  ⟨5531, 5783, [.lucas 5783 7 [.small 2, .small 7, .small 59], .lucas 31985771 2 [.small 2, .small 5, .small 503, .lucas 6359 13 [.small 2, .small 11, .small 17]]]⟩,
  ⟨5557, 5749, [.lucas 5749 2 [.small 2, .small 3, .small 479], .lucas 31947191 22 [.small 2, .small 5, .small 11, .lucas 290429 2 [.small 2, .small 17, .lucas 4271 7 [.small 2, .small 5, .small 7, .small 61]]]]⟩,
  ⟨5563, 5581, [.lucas 5581 6 [.small 2, .small 3, .small 5, .small 31], .lucas 31047101 2 [.small 2, .small 5, .small 7, .small 17, .lucas 2609 3 [.small 2, .small 163]]]⟩,
  ⟨5569, 5647, [.lucas 5647 3 [.small 2, .small 3, .small 941], .lucas 31448141 2 [.small 2, .small 5, .lucas 1572407 5 [.small 2, .small 11, .lucas 71473 5 [.small 2, .small 3, .lucas 1489 14 [.small 2, .small 3, .small 31]]]]]⟩,
  ⟨5573, 5573, [.lucas 5573 2 [.small 2, .small 7, .small 199], .lucas 31058327 5 [.small 2, .small 13, .small 23, .small 167, .small 311]]⟩,
  ⟨5581, 5581, [.lucas 5581 6 [.small 2, .small 3, .small 5, .small 31], .lucas 31147559 7 [.small 2, .small 13, .small 47, .small 71, .small 359]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence48 : Evidence 5477 114 15 group48 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group49 : List Row := [
  ⟨5591, 5903, [.lucas 5903 5 [.small 2, .small 13, .small 227], .lucas 33003671 7 [.small 2, .small 5, .small 7, .lucas 471481 7 [.small 2, .small 3, .small 5, .lucas 3929 3 [.small 2, .small 491]]]]⟩,
  ⟨5623, 5623, [.lucas 5623 5 [.small 2, .small 3, .small 937], .lucas 31618127 5 [.small 2, .small 311, .lucas 50833 7 [.small 2, .small 3, .small 353]]]⟩,
  ⟨5639, 5651, [.lucas 5651 2 [.small 2, .small 5, .small 113], .lucas 31865987 2 [.small 2, .small 307, .lucas 51899 2 [.small 2, .small 7, .small 11, .small 337]]]⟩,
  ⟨5641, 5743, [.lucas 5743 10 [.small 2, .small 3, .small 11, .small 29], .lucas 32396261 10 [.small 2, .small 5, .small 13, .lucas 124601 3 [.small 2, .small 5, .small 7, .small 89]]]⟩,
  ⟨5647, 5689, [.lucas 5689 11 [.small 2, .small 3, .small 79], .lucas 32125781 2 [.small 2, .small 5, .lucas 1606289 3 [.small 2, .lucas 100393 5 [.small 2, .small 3, .small 47, .small 89]]]]⟩,
  ⟨5651, 5651, [.lucas 5651 2 [.small 2, .small 5, .small 113], .lucas 31933799 7 [.small 2, .small 13, .small 23, .lucas 53401 7 [.small 2, .small 3, .small 5, .small 89]]]⟩,
  ⟨5653, 5743, [.lucas 5743 10 [.small 2, .small 3, .small 11, .small 29], .lucas 32465177 3 [.small 2, .small 61, .small 71, .small 937]]⟩,
  ⟨5657, 5843, [.lucas 5843 2 [.small 2, .small 23, .small 127], .lucas 33053849 3 [.small 2, .small 17, .small 359, .small 677]]⟩,
  ⟨5659, 5689, [.lucas 5689 11 [.small 2, .small 3, .small 79], .lucas 32194049 3 [.small 2, .small 227, .small 277]]⟩,
  ⟨5669, 5879, [.lucas 5879 11 [.small 2, .lucas 2939 2 [.small 2, .small 13, .small 113]], .lucas 33328049 3 [.small 2, .small 13, .lucas 160231 11 [.small 2, .small 3, .small 5, .small 7, .small 109]]]⟩,
  ⟨5683, 5683, [.lucas 5683 2 [.small 2, .small 3, .small 947], .lucas 32296487 5 [.small 2, .small 37, .lucas 436439 11 [.small 2, .small 67, .lucas 3257 3 [.small 2, .small 11, .small 37]]]]⟩,
  ⟨5689, 5701, [.lucas 5701 2 [.small 2, .small 3, .small 5, .small 19], .lucas 32432987 2 [.small 2, .lucas 16216493 2 [.small 2, .small 107, .lucas 37889 3 [.small 2, .small 37]]]]⟩,
  ⟨5693, 5693, [.lucas 5693 2 [.small 2, .lucas 1423 3 [.small 2, .small 3, .small 79]], .lucas 32410247 7 [.small 2, .small 11, .lucas 1473193 11 [.small 2, .small 3, .small 7, .small 37, .small 79]]]⟩,
  ⟨5701, 5779, [.lucas 5779 2 [.small 2, .small 3, .small 107], .lucas 32946077 2 [.small 2, .small 19, .lucas 433501 7 [.small 2, .small 3, .small 5, .small 17]]]⟩,
  ⟨5711, 5711, [.lucas 5711 19 [.small 2, .small 5, .small 571], .lucas 32615519 19 [.small 2, .small 13, .small 23, .lucas 54541 2 [.small 2, .small 3, .small 5, .small 101]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence49 : Evidence 5591 126 15 group49 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group50 : List Row := [
  ⟨5717, 5849, [.lucas 5849 3 [.small 2, .small 17, .small 43], .lucas 33438731 2 [.small 2, .small 5, .small 13, .lucas 257221 2 [.small 2, .small 3, .small 5, .lucas 1429 6 [.small 2, .small 3, .small 7, .small 17]]]]⟩,
  ⟨5737, 5749, [.lucas 5749 2 [.small 2, .small 3, .small 479], .lucas 32982011 2 [.small 2, .small 5, .lucas 3298201 19 [.small 2, .small 3, .small 5, .small 23, .small 239]]]⟩,
  ⟨5741, 5801, [.lucas 5801 3 [.small 2, .small 5, .small 29], .lucas 33303539 2 [.small 2, .small 101, .small 173, .small 953]]⟩,
  ⟨5743, 5851, [.lucas 5851 2 [.small 2, .small 3, .small 5, .small 13], .lucas 33602291 2 [.small 2, .small 5, .small 37, .small 197, .small 461]]⟩,
  ⟨5749, 5749, [.lucas 5749 2 [.small 2, .small 3, .small 479], .lucas 33050999 7 [.small 2, .small 349, .lucas 47351 13 [.small 2, .small 5, .small 947]]]⟩,
  ⟨5779, 5791, [.lucas 5791 6 [.small 2, .small 3, .small 5, .small 193], .lucas 33466187 2 [.small 2, .small 13, .small 61, .lucas 21101 2 [.small 2, .small 5, .small 211]]]⟩,
  ⟨5783, 6101, [.lucas 6101 2 [.small 2, .small 5, .small 61], .lucas 35282081 6 [.small 2, .small 5, .lucas 220513 5 [.small 2, .small 3, .lucas 2297 5 [.small 2, .small 7, .small 41]]]]⟩,
  ⟨5791, 5821, [.lucas 5821 6 [.small 2, .small 3, .small 5, .small 97], .lucas 33709409 3 [.small 2, .small 883, .lucas 1193 3 [.small 2, .small 149]]]⟩,
  ⟨5801, 5849, [.lucas 5849 3 [.small 2, .small 17, .small 43], .lucas 33930047 5 [.small 2, .small 269, .lucas 63067 2 [.small 2, .small 3, .small 23, .small 457]]]⟩,
  ⟨5807, 5813, [.lucas 5813 2 [.small 2, .lucas 1453 2 [.small 2, .small 3, .small 11]], .lucas 33756089 3 [.small 2, .small 23, .small 383, .small 479]]⟩,
  ⟨5813, 5843, [.lucas 5843 2 [.small 2, .small 23, .small 127], .lucas 33965357 2 [.small 2, .small 43, .small 59, .lucas 3347 2 [.small 2, .small 7, .small 239]]]⟩,
  ⟨5821, 5839, [.lucas 5839 6 [.small 2, .small 3, .small 7, .small 139], .lucas 33988817 3 [.small 2, .small 109, .lucas 19489 19 [.small 2, .small 3, .small 7, .small 29]]]⟩,
  ⟨5827, 5923, [.lucas 5923 2 [.small 2, .small 3, .small 7, .small 47], .lucas 34513319 7 [.small 2, .small 7, .small 191, .lucas 12907 2 [.small 2, .small 3, .small 239]]]⟩,
  ⟨5839, 6037, [.lucas 6037 5 [.small 2, .small 3, .small 503], .lucas 35250041 3 [.small 2, .small 5, .small 7, .small 67, .lucas 1879 6 [.small 2, .small 3, .small 313]]]⟩,
  ⟨5843, 5861, [.lucas 5861 3 [.small 2, .small 5, .small 293], .lucas 34245821 3 [.small 2, .small 5, .small 7, .small 17, .lucas 14389 2 [.small 2, .small 3, .small 11, .small 109]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence50 : Evidence 5717 132 15 group50 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group51 : List Row := [
  ⟨5849, 5981, [.lucas 5981 3 [.small 2, .small 5, .small 13, .small 23], .lucas 34982867 2 [.small 2, .small 197, .lucas 88789 2 [.small 2, .small 3, .small 7, .small 151]]]⟩,
  ⟨5851, 6043, [.lucas 6043 5 [.small 2, .small 3, .small 19, .small 53], .lucas 35357591 11 [.small 2, .small 5, .small 311, .lucas 11369 3 [.small 2, .small 7, .small 29]]]⟩,
  ⟨5857, 5857, [.lucas 5857 7 [.small 2, .small 3, .small 61], .lucas 34304447 5 [.small 2, .small 11, .small 131, .lucas 11903 5 [.small 2, .small 11, .small 541]]]⟩,
  ⟨5861, 6011, [.lucas 6011 2 [.small 2, .small 5, .small 601], .lucas 35230469 3 [.small 2, .small 7, .small 13, .lucas 96787 2 [.small 2, .small 3, .small 19, .small 283]]]⟩,
  ⟨5867, 5879, [.lucas 5879 11 [.small 2, .lucas 2939 2 [.small 2, .small 13, .small 113]], .lucas 34492091 2 [.small 2, .small 5, .lucas 3449209 17 [.small 2, .small 3, .small 7, .small 419]]]⟩,
  ⟨5869, 6007, [.lucas 6007 3 [.small 2, .small 3, .small 7, .small 11, .small 13], .lucas 35255081 6 [.small 2, .small 5, .small 7, .small 37, .small 41, .small 83]]⟩,
  ⟨5879, 6029, [.lucas 6029 2 [.small 2, .small 11, .small 137], .lucas 35444489 3 [.small 2, .lucas 4430561 3 [.small 2, .small 5, .lucas 27691 3 [.small 2, .small 3, .small 5, .small 13, .small 71]]]]⟩,
  ⟨5881, 5953, [.lucas 5953 7 [.small 2, .small 3, .small 31], .lucas 35009591 7 [.small 2, .small 5, .small 7, .small 11, .small 19, .lucas 2393 3 [.small 2, .small 13, .small 23]]]⟩,
  ⟨5897, 6053, [.lucas 6053 2 [.small 2, .small 17, .small 89], .lucas 35694539 2 [.small 2, .small 11, .lucas 1622479 3 [.small 2, .small 3, .small 11, .small 13, .small 31, .small 61]]]⟩,
  ⟨5903, 5987, [.lucas 5987 2 [.small 2, .small 41, .small 73], .lucas 35341259 2 [.small 2, .lucas 2087 5 [.small 2, .small 7, .small 149], .lucas 8467 2 [.small 2, .small 3, .small 17, .small 83]]]⟩,
  ⟨5923, 5923, [.lucas 5923 2 [.small 2, .small 3, .small 7, .small 47], .lucas 35081927 5 [.small 2, .small 11, .lucas 1594633 7 [.small 2, .small 3, .small 13, .small 19, .small 269]]]⟩,
  ⟨5927, 5987, [.lucas 5987 2 [.small 2, .small 41, .small 73], .lucas 35484947 2 [.small 2, .small 7, .small 149, .lucas 17011 2 [.small 2, .small 3, .small 5, .small 7]]]⟩,
  ⟨5939, 5987, [.lucas 5987 2 [.small 2, .small 41, .small 73], .lucas 35556791 7 [.small 2, .small 5, .small 19, .lucas 187141 2 [.small 2, .small 3, .small 5, .lucas 3119 7 [.small 2, .lucas 1559 19 [.small 2, .small 19, .small 41]]]]]⟩,
  ⟨5953, 6091, [.lucas 6091 7 [.small 2, .small 3, .small 5, .small 7, .small 29], .lucas 36259721 3 [.small 2, .small 5, .small 7, .lucas 129499 2 [.small 2, .small 3, .small 113, .small 191]]]⟩,
  ⟨5981, 6029, [.lucas 6029 2 [.small 2, .small 11, .small 137], .lucas 36059447 5 [.small 2, .small 23, .small 157, .lucas 4993 5 [.small 2, .small 3, .small 13]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence51 : Evidence 5849 138 15 group51 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group52 : List Row := [
  ⟨5987, 5987, [.lucas 5987 2 [.small 2, .small 41, .small 73], .lucas 35844167 5 [.small 2, .small 23, .lucas 779221 2 [.small 2, .small 3, .small 5, .small 13, .small 37]]]⟩,
  ⟨6007, 6037, [.lucas 6037 5 [.small 2, .small 3, .small 503], .lucas 36264257 3 [.small 2, .small 7, .small 61, .lucas 1327 3 [.small 2, .small 3, .small 13, .small 17]]]⟩,
  ⟨6011, 6011, [.lucas 6011 2 [.small 2, .small 5, .small 601], .lucas 36132119 7 [.small 2, .small 11, .small 433, .lucas 3793 5 [.small 2, .small 3, .small 79]]]⟩,
  ⟨6029, 6089, [.lucas 6089 3 [.small 2, .small 761], .lucas 36710579 2 [.small 2, .small 29, .lucas 632941 2 [.small 2, .small 3, .small 5, .small 7, .small 11, .small 137]]]⟩,
  ⟨6037, 6067, [.lucas 6067 2 [.small 2, .small 3, .small 337], .lucas 36626477 2 [.small 2, .lucas 9156619 2 [.small 2, .small 3, .lucas 169567 6 [.small 2, .small 3, .small 59, .small 479]]]]⟩,
  ⟨6043, 6043, [.lucas 6043 5 [.small 2, .small 3, .small 19, .small 53], .lucas 36517847 5 [.small 2, .lucas 18258923 2 [.small 2, .small 11, .small 29, .lucas 28619 2 [.small 2, .small 41, .small 349]]]]⟩,
  ⟨6047, 6113, [.lucas 6113 3 [.small 2, .small 191], .lucas 36965309 2 [.small 2, .lucas 9241327 3 [.small 2, .small 3, .lucas 513407 5 [.small 2, .small 23, .lucas 11161 7 [.small 2, .small 3, .small 5, .small 31]]]]]⟩,
  ⟨6053, 6203, [.lucas 6203 2 [.small 2, .small 7, .small 443], .lucas 37546757 2 [.small 2, .small 13, .small 499, .lucas 1447 3 [.small 2, .small 3, .small 241]]]⟩,
  ⟨6067, 6079, [.lucas 6079 17 [.small 2, .small 3, .small 1013], .lucas 36881291 2 [.small 2, .small 5, .lucas 3688129 23 [.small 2, .small 3, .small 19, .small 337]]]⟩,
  ⟨6073, 6091, [.lucas 6091 7 [.small 2, .small 3, .small 5, .small 7, .small 29], .lucas 36990641 3 [.small 2, .small 5, .small 17, .small 59, .small 461]]⟩,
  ⟨6079, 6091, [.lucas 6091 7 [.small 2, .small 3, .small 5, .small 7, .small 29], .lucas 37027187 2 [.small 2, .small 7, .lucas 2644799 11 [.small 2, .small 13, .lucas 101723 2 [.small 2, .small 181, .small 281]]]]⟩,
  ⟨6089, 6101, [.lucas 6101 2 [.small 2, .small 5, .small 61], .lucas 37148987 2 [.small 2, .small 7, .lucas 2653499 2 [.small 2, .small 53, .lucas 25033 5 [.small 2, .small 3, .small 7, .small 149]]]]⟩,
  ⟨6091, 6199, [.lucas 6199 3 [.small 2, .small 3, .lucas 1033 5 [.small 2, .small 3, .small 43]], .lucas 37758107 2 [.small 2, .lucas 18879053 2 [.small 2, .lucas 4719763 2 [.small 2, .small 3, .lucas 87403 2 [.small 2, .small 3, .small 7, .lucas 2081 3 [.small 2, .small 5, .small 13]]]]]]⟩,
  ⟨6101, 6173, [.lucas 6173 2 [.small 2, .lucas 1543 5 [.small 2, .small 3, .small 257]], .lucas 37661471 7 [.small 2, .small 5, .small 7, .small 11, .small 59, .small 829]]⟩,
  ⟨6113, 6131, [.lucas 6131 2 [.small 2, .small 5, .small 613], .lucas 37478801 3 [.small 2, .small 5, .small 43, .lucas 2179 7 [.small 2, .small 3, .small 11]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence52 : Evidence 5987 134 15 group52 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group53 : List Row := [
  ⟨6121, 6229, [.lucas 6229 2 [.small 2, .small 3, .small 173], .lucas 38127707 2 [.small 2, .small 31, .lucas 614963 2 [.small 2, .lucas 307481 3 [.small 2, .small 5, .lucas 7687 6 [.small 2, .small 3, .small 7, .small 61]]]]]⟩,
  ⟨6131, 6299, [.lucas 6299 2 [.small 2, .small 47, .small 67], .lucas 38619167 5 [.small 2, .lucas 19309583 5 [.small 2, .lucas 9654791 11 [.small 2, .small 5, .small 43, .lucas 22453 5 [.small 2, .small 3, .lucas 1871 14 [.small 2, .small 5, .small 11, .small 17]]]]]]⟩,
  ⟨6133, 6361, [.lucas 6361 19 [.small 2, .small 3, .small 5, .small 53], .lucas 39012011 6 [.small 2, .small 5, .lucas 3901201 11 [.small 2, .small 3, .small 5, .lucas 3251 6 [.small 2, .small 5, .small 13]]]]⟩,
  ⟨6143, 6197, [.lucas 6197 2 [.small 2, .lucas 1549 2 [.small 2, .small 3, .small 43]], .lucas 38068169 3 [.small 2, .small 17, .lucas 279913 5 [.small 2, .small 3, .small 107, .small 109]]]⟩,
  ⟨6151, 6211, [.lucas 6211 2 [.small 2, .small 3, .small 5, .small 23], .lucas 38203859 2 [.small 2, .small 7, .small 11, .lucas 248077 2 [.small 2, .small 3, .lucas 2297 5 [.small 2, .small 7, .small 41]]]]⟩,
  ⟨6163, 6217, [.lucas 6217 5 [.small 2, .small 3, .small 7, .small 37], .lucas 38315369 6 [.small 2, .small 7, .small 13, .lucas 52631 13 [.small 2, .small 5, .small 19, .small 277]]]⟩,
  ⟨6173, 6197, [.lucas 6197 2 [.small 2, .lucas 1549 2 [.small 2, .small 3, .small 43]], .lucas 38254079 13 [.small 2, .small 37, .lucas 516947 2 [.small 2, .small 43, .lucas 6011 2 [.small 2, .small 5, .small 601]]]]⟩,
  ⟨6197, 6257, [.lucas 6257 3 [.small 2, .small 17, .small 23], .lucas 38774627 2 [.small 2, .small 11, .small 211, .lucas 8353 5 [.small 2, .small 3, .small 29]]]⟩,
  ⟨6199, 6271, [.lucas 6271 11 [.small 2, .small 3, .small 5, .small 11, .small 19], .lucas 38873927 7 [.small 2, .small 7, .small 13, .small 167, .lucas 1279 3 [.small 2, .small 3, .small 71]]]⟩,
  ⟨6203, 6263, [.lucas 6263 5 [.small 2, .small 31, .small 101], .lucas 38849387 2 [.small 2, .small 17, .small 29, .small 31, .small 41]]⟩,
  ⟨6211, 6229, [.lucas 6229 2 [.small 2, .small 3, .small 173], .lucas 38688317 2 [.small 2, .lucas 9672079 6 [.small 2, .small 3, .small 13, .lucas 124001 3 [.small 2, .small 5, .small 31]]]]⟩,
  ⟨6217, 6217, [.lucas 6217 5 [.small 2, .small 3, .small 7, .small 37], .lucas 38651087 5 [.small 2, .small 23, .lucas 840241 14 [.small 2, .small 3, .small 5, .small 389]]]⟩,
  ⟨6221, 6221, [.lucas 6221 3 [.small 2, .small 5, .small 311], .lucas 38700839 7 [.small 2, .small 11, .lucas 1759129 13 [.small 2, .small 3, .small 7, .small 37, .small 283]]]⟩,
  ⟨6229, 6247, [.lucas 6247 5 [.small 2, .small 3, .small 347], .lucas 38912561 6 [.small 2, .small 5, .lucas 486407 5 [.small 2, .lucas 243203 2 [.small 2, .small 17, .small 23, .small 311]]]]⟩,
  ⟨6247, 6379, [.lucas 6379 2 [.small 2, .small 3, .lucas 1063 3 [.small 2, .small 3, .small 59]], .lucas 39849611 2 [.small 2, .small 5, .small 509, .lucas 7829 2 [.small 2, .small 19, .small 103]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence53 : Evidence 6121 136 15 group53 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group54 : List Row := [
  ⟨6257, 6659, [.lucas 6659 2 [.small 2, .lucas 3329 3 [.small 2, .small 13]], .lucas 41665361 3 [.small 2, .small 5, .small 11, .small 113, .small 419]]⟩,
  ⟨6263, 6491, [.lucas 6491 2 [.small 2, .small 5, .small 11, .small 59], .lucas 40653131 7 [.small 2, .small 5, .small 7, .lucas 580759 3 [.small 2, .small 3, .small 43, .lucas 2251 7 [.small 2, .small 3, .small 5]]]]⟩,
  ⟨6269, 6299, [.lucas 6299 2 [.small 2, .small 47, .small 67], .lucas 39488429 2 [.small 2, .small 7, .lucas 1410301 10 [.small 2, .small 3, .small 5, .lucas 1567 3 [.small 2, .small 3, .small 29]]]]⟩,
  ⟨6271, 6301, [.lucas 6301 10 [.small 2, .small 3, .small 5, .small 7], .lucas 39513569 3 [.small 2, .lucas 1234799 11 [.small 2, .small 167, .lucas 3697 5 [.small 2, .small 3, .small 7, .small 11]]]]⟩,
  ⟨6277, 6373, [.lucas 6373 2 [.small 2, .small 3, .small 59], .lucas 40003319 11 [.small 2, .lucas 20001659 2 [.small 2, .lucas 2113 5 [.small 2, .small 3, .small 11], .lucas 4733 5 [.small 2, .small 7, .small 13]]]]⟩,
  ⟨6287, 6287, [.lucas 6287 7 [.small 2, .small 7, .small 449], .lucas 39526367 5 [.small 2, .small 11, .small 383, .lucas 4691 2 [.small 2, .small 5, .small 7, .small 67]]]⟩,
  ⟨6299, 6299, [.lucas 6299 2 [.small 2, .small 47, .small 67], .lucas 39677399 11 [.small 2, .small 73, .small 359, .small 757]]⟩,
  ⟨6301, 6361, [.lucas 6361 19 [.small 2, .small 3, .small 5, .small 53], .lucas 40080659 2 [.small 2, .lucas 20040329 3 [.small 2, .small 7, .small 11, .lucas 32533 2 [.small 2, .small 3, .lucas 2711 7 [.small 2, .small 5, .small 271]]]]]⟩,
  ⟨6311, 6323, [.lucas 6323 2 [.small 2, .small 29, .small 109], .lucas 39904451 2 [.small 2, .small 5, .lucas 798089 3 [.small 2, .lucas 99761 3 [.small 2, .small 5, .small 29, .small 43]]]]⟩,
  ⟨6317, 6659, [.lucas 6659 2 [.small 2, .lucas 3329 3 [.small 2, .small 13]], .lucas 42064901 2 [.small 2, .small 5, .small 401, .lucas 1049 3 [.small 2, .small 131]]]⟩,
  ⟨6323, 6323, [.lucas 6323 2 [.small 2, .small 29, .small 109], .lucas 39980327 5 [.small 2, .lucas 19990163 2 [.small 2, .lucas 1741 2 [.small 2, .small 3, .small 5, .small 29], .lucas 5741 2 [.small 2, .small 5, .small 7, .small 41]]]]⟩,
  ⟨6329, 6569, [.lucas 6569 3 [.small 2, .small 821], .lucas 41575199 7 [.small 2, .small 7, .small 37, .small 83, .small 967]]⟩,
  ⟨6337, 6337, [.lucas 6337 10 [.small 2, .small 3, .small 11], .lucas 40157567 5 [.small 2, .lucas 20078783 5 [.small 2, .small 19, .small 311, .lucas 1699 3 [.small 2, .small 3, .small 283]]]]⟩,
  ⟨6343, 6607, [.lucas 6607 3 [.small 2, .small 3, .small 367], .lucas 41908199 7 [.small 2, .small 37, .small 521, .lucas 1087 3 [.small 2, .small 3, .small 181]]]⟩,
  ⟨6353, 6737, [.lucas 6737 3 [.small 2, .small 421], .lucas 42800159 17 [.small 2, .small 109, .lucas 196331 2 [.small 2, .small 5, .small 29, .small 677]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence54 : Evidence 6257 102 15 group54 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group55 : List Row := [
  ⟨6359, 6389, [.lucas 6389 2 [.small 2, .lucas 1597 11 [.small 2, .small 3, .small 7, .small 19]], .lucas 40627649 3 [.small 2, .lucas 634807 3 [.small 2, .small 3, .lucas 35267 2 [.small 2, .small 7, .small 11, .small 229]]]]⟩,
  ⟨6361, 6361, [.lucas 6361 19 [.small 2, .small 3, .small 5, .small 53], .lucas 40462319 7 [.small 2, .small 13, .small 59, .lucas 2029 2 [.small 2, .small 3, .small 13]]]⟩,
  ⟨6367, 6553, [.lucas 6553 10 [.small 2, .small 3, .small 7, .small 13], .lucas 41722949 2 [.small 2, .lucas 1873 10 [.small 2, .small 3, .small 13], .lucas 5569 13 [.small 2, .small 3, .small 29]]]⟩,
  ⟨6373, 6421, [.lucas 6421 6 [.small 2, .small 3, .small 5, .small 107], .lucas 40921031 7 [.small 2, .small 5, .small 29, .lucas 141107 2 [.small 2, .small 7, .lucas 10079 11 [.small 2, .lucas 5039 11 [.small 2, .small 11, .small 229]]]]]⟩,
  ⟨6379, 6397, [.lucas 6397 2 [.small 2, .small 3, .small 13, .small 41], .lucas 40806461 3 [.small 2, .small 5, .small 17, .small 257, .small 467]]⟩,
  ⟨6389, 6569, [.lucas 6569 3 [.small 2, .small 821], .lucas 41969339 2 [.small 2, .small 101, .lucas 207769 23 [.small 2, .small 3, .small 11, .small 787]]]⟩,
  ⟨6397, 6547, [.lucas 6547 2 [.small 2, .small 3, .lucas 1091 2 [.small 2, .small 5, .small 109]], .lucas 41881157 2 [.small 2, .lucas 10470289 17 [.small 2, .small 3, .lucas 218131 2 [.small 2, .small 3, .small 5, .small 11, .small 661]]]]⟩,
  ⟨6421, 6661, [.lucas 6661 6 [.small 2, .small 3, .small 5, .small 37], .lucas 42770279 13 [.small 2, .lucas 21385139 2 [.small 2, .small 197, .lucas 54277 5 [.small 2, .small 3, .lucas 4523 5 [.small 2, .small 7, .small 17, .small 19]]]]]⟩,
  ⟨6427, 6427, [.lucas 6427 3 [.small 2, .small 3, .small 7, .small 17], .lucas 41306327 5 [.small 2, .small 47, .lucas 439429 2 [.small 2, .small 3, .small 11, .lucas 3329 3 [.small 2, .small 13]]]]⟩,
  ⟨6449, 6521, [.lucas 6521 6 [.small 2, .small 5, .small 163], .lucas 42053927 5 [.small 2, .lucas 3821 3 [.small 2, .small 5, .small 191], .lucas 5503 3 [.small 2, .small 3, .small 7, .small 131]]]⟩,
  ⟨6451, 6529, [.lucas 6529 7 [.small 2, .small 3, .small 17], .lucas 42118577 3 [.small 2, .lucas 2632411 2 [.small 2, .small 3, .small 5, .small 11, .lucas 2659 2 [.small 2, .small 3, .small 443]]]]⟩,
  ⟨6469, 6607, [.lucas 6607 3 [.small 2, .small 3, .small 367], .lucas 42740681 3 [.small 2, .small 5, .lucas 1068517 2 [.small 2, .small 3, .small 67, .small 443]]]⟩,
  ⟨6473, 6491, [.lucas 6491 2 [.small 2, .small 5, .small 11, .small 59], .lucas 42016241 3 [.small 2, .small 5, .small 7, .lucas 75029 2 [.small 2, .lucas 18757 2 [.small 2, .small 3, .small 521]]]]⟩,
  ⟨6481, 6553, [.lucas 6553 10 [.small 2, .small 3, .small 7, .small 13], .lucas 42469991 11 [.small 2, .small 5, .small 103, .lucas 41233 5 [.small 2, .small 3, .small 859]]]⟩,
  ⟨6491, 6653, [.lucas 6653 2 [.small 2, .lucas 1663 3 [.small 2, .small 3, .small 277]], .lucas 43184621 2 [.small 2, .small 5, .lucas 2159231 7 [.small 2, .small 5, .small 263, .small 821]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence55 : Evidence 6359 162 15 group55 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group56 : List Row := [
  ⟨6521, 6551, [.lucas 6551 17 [.small 2, .small 5, .small 131], .lucas 42719069 3 [.small 2, .small 7, .small 19, .small 59, .lucas 1361 3 [.small 2, .small 5, .small 17]]]⟩,
  ⟨6529, 6679, [.lucas 6679 7 [.small 2, .small 3, .small 7, .small 53], .lucas 43607189 2 [.small 2, .lucas 10901797 2 [.small 2, .small 3, .small 29, .lucas 31327 6 [.small 2, .small 3, .small 23, .small 227]]]]⟩,
  ⟨6547, 6577, [.lucas 6577 5 [.small 2, .small 3, .small 137], .lucas 43059617 3 [.small 2, .small 59, .lucas 22807 3 [.small 2, .small 3, .small 7, .small 181]]]⟩,
  ⟨6551, 6569, [.lucas 6569 3 [.small 2, .small 821], .lucas 43033517 2 [.small 2, .small 37, .lucas 290767 3 [.small 2, .small 3, .small 7, .small 23, .small 43]]]⟩,
  ⟨6553, 6661, [.lucas 6661 6 [.small 2, .small 3, .small 5, .small 37], .lucas 43649531 6 [.small 2, .small 5, .lucas 1259 2 [.small 2, .small 17, .small 37], .lucas 3467 2 [.small 2, .lucas 1733 2 [.small 2, .small 433]]]]⟩,
  ⟨6563, 6701, [.lucas 6701 2 [.small 2, .small 5, .small 67], .lucas 43978661 2 [.small 2, .small 5, .small 11, .small 17, .lucas 1069 6 [.small 2, .small 3, .small 89]]]⟩,
  ⟨6569, 6659, [.lucas 6659 2 [.small 2, .lucas 3329 3 [.small 2, .small 13]], .lucas 43742969 3 [.small 2, .lucas 5467871 13 [.small 2, .small 5, .small 67, .lucas 8161 7 [.small 2, .small 3, .small 5, .small 17]]]]⟩,
  ⟨6571, 6571, [.lucas 6571 3 [.small 2, .small 3, .small 5, .small 73], .lucas 43178039 7 [.small 2, .small 23, .small 37, .lucas 1103 5 [.small 2, .small 19, .small 29]]]⟩,
  ⟨6577, 6679, [.lucas 6679 7 [.small 2, .small 3, .small 7, .small 53], .lucas 43927781 2 [.small 2, .small 5, .small 13, .small 107, .lucas 1579 3 [.small 2, .small 3, .small 263]]]⟩,
  ⟨6581, 6761, [.lucas 6761 3 [.small 2, .small 5, .small 13], .lucas 44494139 2 [.small 2, .small 13, .small 71, .lucas 24103 5 [.small 2, .small 3, .small 13, .small 103]]]⟩,
  ⟨6599, 6599, [.lucas 6599 13 [.small 2, .lucas 3299 2 [.small 2, .small 17, .small 97]], .lucas 43546799 7 [.small 2, .lucas 21773399 7 [.small 2, .small 269, .lucas 40471 3 [.small 2, .small 3, .small 5, .small 19, .small 71]]]]⟩,
  ⟨6607, 6637, [.lucas 6637 2 [.small 2, .small 3, .small 7, .small 79], .lucas 43850657 3 [.small 2, .small 89, .small 173]]⟩,
  ⟨6619, 6637, [.lucas 6637 2 [.small 2, .small 3, .small 7, .small 79], .lucas 43930301 2 [.small 2, .small 5, .lucas 439303 3 [.small 2, .small 3, .small 211, .small 347]]]⟩,
  ⟨6637, 6637, [.lucas 6637 2 [.small 2, .small 3, .small 7, .small 79], .lucas 44049767 5 [.small 2, .lucas 22024883 2 [.small 2, .small 11, .small 149, .lucas 6719 11 [.small 2, .lucas 3359 11 [.small 2, .small 23, .small 73]]]]]⟩,
  ⟨6653, 6761, [.lucas 6761 3 [.small 2, .small 5, .small 13], .lucas 44980931 2 [.small 2, .small 5, .lucas 4498093 2 [.small 2, .small 3, .lucas 13883 2 [.small 2, .small 11, .small 631]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence56 : Evidence 6521 138 15 group56 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group57 : List Row := [
  ⟨6659, 6689, [.lucas 6689 3 [.small 2, .small 11, .small 19], .lucas 44542049 3 [.small 2, .small 53, .lucas 26263 3 [.small 2, .small 3, .lucas 1459 3 [.small 2, .small 3]]]]⟩,
  ⟨6661, 6691, [.lucas 6691 2 [.small 2, .small 3, .small 5, .small 223], .lucas 44568749 2 [.small 2, .small 7, .lucas 1069 6 [.small 2, .small 3, .small 89], .lucas 1489 14 [.small 2, .small 3, .small 31]]]⟩,
  ⟨6673, 6733, [.lucas 6733 2 [.small 2, .small 3, .small 11, .small 17], .lucas 44929307 2 [.small 2, .small 61, .lucas 368273 3 [.small 2, .lucas 23017 5 [.small 2, .small 3, .small 7, .small 137]]]]⟩,
  ⟨6679, 6961, [.lucas 6961 13 [.small 2, .small 3, .small 5, .small 29], .lucas 46492517 2 [.small 2, .small 7, .small 859, .lucas 1933 5 [.small 2, .small 3, .small 7, .small 23]]]⟩,
  ⟨6689, 6761, [.lucas 6761 3 [.small 2, .small 5, .small 13], .lucas 45224327 5 [.small 2, .small 7, .small 59, .lucas 54751 6 [.small 2, .small 3, .small 5, .small 73]]]⟩,
  ⟨6691, 6691, [.lucas 6691 2 [.small 2, .small 3, .small 5, .small 223], .lucas 44769479 19 [.small 2, .small 13, .lucas 1721903 7 [.small 2, .small 7, .small 13, .lucas 9461 3 [.small 2, .small 5, .small 11, .small 43]]]]⟩,
  ⟨6701, 6803, [.lucas 6803 2 [.small 2, .small 19, .small 179], .lucas 45586901 2 [.small 2, .small 5, .small 151, .lucas 3019 2 [.small 2, .small 3, .small 503]]]⟩,
  ⟨6703, 7237, [.lucas 7237 2 [.small 2, .small 3, .small 67], .lucas 48509609 3 [.small 2, .small 7, .small 67, .lucas 1847 5 [.small 2, .small 13, .small 71]]]⟩,
  ⟨6709, 6871, [.lucas 6871 3 [.small 2, .small 3, .small 5, .small 229], .lucas 46097537 3 [.small 2, .small 83, .lucas 4339 10 [.small 2, .small 3, .small 241]]]⟩,
  ⟨6719, 6737, [.lucas 6737 3 [.small 2, .small 421], .lucas 45265901 2 [.small 2, .small 5, .small 17, .lucas 26627 2 [.small 2, .lucas 13313 3 [.small 2, .small 13]]]]⟩,
  ⟨6733, 6883, [.lucas 6883 2 [.small 2, .small 3, .small 31, .small 37], .lucas 46343237 2 [.small 2, .small 607, .lucas 19087 19 [.small 2, .small 3, .lucas 3181 7 [.small 2, .small 3, .small 5, .small 53]]]]⟩,
  ⟨6737, 6917, [.lucas 6917 2 [.small 2, .small 7, .small 13, .small 19], .lucas 46599827 2 [.small 2, .small 7, .small 13, .small 53, .lucas 4831 3 [.small 2, .small 3, .small 5, .small 7, .small 23]]]⟩,
  ⟨6761, 6899, [.lucas 6899 2 [.small 2, .lucas 3449 3 [.small 2, .small 431]], .lucas 46644137 3 [.small 2, .small 7, .small 11, .lucas 75721 11 [.small 2, .small 3, .small 5, .small 631]]]⟩,
  ⟨6763, 6763, [.lucas 6763 2 [.small 2, .small 3, .small 7, .small 23], .lucas 45738167 5 [.small 2, .small 61, .lucas 374903 7 [.small 2, .small 11, .lucas 17041 7 [.small 2, .small 3, .small 5, .small 71]]]]⟩,
  ⟨6779, 6827, [.lucas 6827 2 [.small 2, .lucas 3413 2 [.small 2, .small 853]], .lucas 46280231 14 [.small 2, .small 5, .small 29, .lucas 5503 3 [.small 2, .small 3, .small 7, .small 131]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence57 : Evidence 6659 122 15 group57 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group58 : List Row := [
  ⟨6781, 6793, [.lucas 6793 10 [.small 2, .small 3, .small 283], .lucas 46063331 2 [.small 2, .small 5, .small 761, .lucas 6053 2 [.small 2, .small 17, .small 89]]]⟩,
  ⟨6791, 6899, [.lucas 6899 2 [.small 2, .lucas 3449 3 [.small 2, .small 431]], .lucas 46851107 2 [.small 2, .small 31, .lucas 755663 5 [.small 2, .lucas 377831 11 [.small 2, .small 5, .lucas 37783 3 [.small 2, .small 3, .lucas 2099 2 [.small 2, .lucas 1049 3 [.small 2, .small 131]]]]]]]⟩,
  ⟨6793, 6997, [.lucas 6997 5 [.small 2, .small 3, .small 11, .small 53], .lucas 47530619 2 [.small 2, .lucas 23765309 2 [.small 2, .small 7, .lucas 848761 19 [.small 2, .small 3, .small 5, .small 11, .small 643]]]]⟩,
  ⟨6803, 6857, [.lucas 6857 3 [.small 2, .small 857], .lucas 46648169 6 [.small 2, .small 7, .small 73, .lucas 11411 7 [.small 2, .small 5, .small 7, .small 163]]]⟩,
  ⟨6823, 6907, [.lucas 6907 2 [.small 2, .small 3, .lucas 1151 17 [.small 2, .small 5, .small 23]], .lucas 47126459 2 [.small 2, .small 859, .lucas 27431 17 [.small 2, .small 5, .small 13, .small 211]]]⟩,
  ⟨6827, 6857, [.lucas 6857 3 [.small 2, .small 857], .lucas 46812737 3 [.small 2, .small 113, .lucas 6473 3 [.small 2, .small 809]]]⟩,
  ⟨6829, 7069, [.lucas 7069 2 [.small 2, .small 3, .small 19, .small 31], .lucas 48274199 14 [.small 2, .small 7, .lucas 3448157 2 [.small 2, .small 97, .lucas 8887 3 [.small 2, .small 3, .lucas 1481 3 [.small 2, .small 5, .small 37]]]]]⟩,
  ⟨6833, 6971, [.lucas 6971 2 [.small 2, .small 5, .small 17, .small 41], .lucas 47632841 3 [.small 2, .small 5, .lucas 1190821 17 [.small 2, .small 3, .small 5, .small 89, .small 223]]]⟩,
  ⟨6841, 6871, [.lucas 6871 3 [.small 2, .small 3, .small 5, .small 229], .lucas 47004509 2 [.small 2, .lucas 11751127 5 [.small 2, .small 3, .small 37, .small 43, .lucas 1231 3 [.small 2, .small 3, .small 5, .small 41]]]]⟩,
  ⟨6857, 6917, [.lucas 6917 2 [.small 2, .small 7, .small 13, .small 19], .lucas 47429867 2 [.small 2, .small 11, .small 41, .lucas 52583 5 [.small 2, .small 61, .small 431]]]⟩,
  ⟨6863, 6971, [.lucas 6971 2 [.small 2, .small 5, .small 17, .small 41], .lucas 47841971 2 [.small 2, .small 5, .small 11, .lucas 434927 5 [.small 2, .lucas 217463 5 [.small 2, .small 7, .small 317]]]]⟩,
  ⟨6869, 6899, [.lucas 6899 2 [.small 2, .lucas 3449 3 [.small 2, .small 431]], .lucas 47389229 2 [.small 2, .small 271, .lucas 43717 5 [.small 2, .small 3, .lucas 3643 2 [.small 2, .small 3, .small 607]]]]⟩,
  ⟨6871, 6883, [.lucas 6883 2 [.small 2, .small 3, .small 31, .small 37], .lucas 47293091 2 [.small 2, .small 5, .small 13, .small 19, .small 41, .small 467]]⟩,
  ⟨6883, 6883, [.lucas 6883 2 [.small 2, .small 3, .small 31, .small 37], .lucas 47375687 5 [.small 2, .small 73, .lucas 324491 2 [.small 2, .small 5, .small 37, .small 877]]]⟩,
  ⟨6899, 6977, [.lucas 6977 3 [.small 2, .small 109], .lucas 48134321 12 [.small 2, .small 5, .small 13, .small 31, .lucas 1493 2 [.small 2, .small 373]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence58 : Evidence 6781 126 15 group58 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group59 : List Row := [
  ⟨6907, 6997, [.lucas 6997 5 [.small 2, .small 3, .small 11, .small 53], .lucas 48328277 2 [.small 2, .small 709, .lucas 17041 7 [.small 2, .small 3, .small 5, .small 71]]]⟩,
  ⟨6911, 6911, [.lucas 6911 7 [.small 2, .small 5, .small 691], .lucas 47761919 7 [.small 2, .small 181, .lucas 131939 2 [.small 2, .small 41, .lucas 1609 7 [.small 2, .small 3, .small 67]]]]⟩,
  ⟨6917, 7043, [.lucas 7043 2 [.small 2, .small 7, .small 503], .lucas 48716429 2 [.small 2, .lucas 12179107 2 [.small 2, .small 3, .small 17, .lucas 13267 3 [.small 2, .small 3, .small 11, .small 67]]]]⟩,
  ⟨6947, 6959, [.lucas 6959 7 [.small 2, .small 7, .small 71], .lucas 48344171 19 [.small 2, .small 5, .small 7, .small 19, .small 163, .small 223]]⟩,
  ⟨6949, 6991, [.lucas 6991 6 [.small 2, .small 3, .small 5, .small 233], .lucas 48580457 3 [.small 2, .lucas 6072557 2 [.small 2, .small 7, .lucas 216877 2 [.small 2, .small 3, .small 11, .small 31, .small 53]]]]⟩,
  ⟨6959, 6977, [.lucas 6977 3 [.small 2, .small 109], .lucas 48552941 3 [.small 2, .small 5, .lucas 2427647 5 [.small 2, .small 13, .lucas 93371 2 [.small 2, .small 5, .lucas 9337 5 [.small 2, .small 3, .small 389]]]]]⟩,
  ⟨6961, 7069, [.lucas 7069 2 [.small 2, .small 3, .small 19, .small 31], .lucas 49207307 2 [.small 2, .lucas 24603653 2 [.small 2, .small 23, .lucas 267431 19 [.small 2, .small 5, .small 47, .small 569]]]]⟩,
  ⟨6967, 7219, [.lucas 7219 2 [.small 2, .small 3, .small 401], .lucas 50294771 2 [.small 2, .small 5, .lucas 5029477 2 [.small 2, .small 3, .small 283, .lucas 1481 3 [.small 2, .small 5, .small 37]]]]⟩,
  ⟨6971, 6983, [.lucas 6983 5 [.small 2, .lucas 3491 2 [.small 2, .small 5, .small 349]], .lucas 48678491 2 [.small 2, .small 5, .small 7, .lucas 695407 3 [.small 2, .small 3, .lucas 115901 2 [.small 2, .small 5, .small 19, .small 61]]]]⟩,
  ⟨6977, 7019, [.lucas 7019 2 [.small 2, .small 11, .small 29], .lucas 48971561 3 [.small 2, .small 5, .small 11, .small 17, .lucas 6547 2 [.small 2, .small 3, .lucas 1091 2 [.small 2, .small 5, .small 109]]]]⟩,
  ⟨6983, 7013, [.lucas 7013 2 [.small 2, .lucas 1753 7 [.small 2, .small 3, .small 73]], .lucas 48971777 3 [.small 2, .small 7, .small 61]]⟩,
  ⟨6991, 7129, [.lucas 7129 7 [.small 2, .small 3, .small 11], .lucas 49838837 2 [.small 2, .lucas 12459709 2 [.small 2, .small 3, .small 17, .lucas 20359 11 [.small 2, .small 3, .small 13, .small 29]]]]⟩,
  ⟨6997, 7393, [.lucas 7393 5 [.small 2, .small 3, .small 7, .small 11], .lucas 51728819 2 [.small 2, .lucas 25864409 3 [.small 2, .lucas 3233051 2 [.small 2, .small 5, .lucas 64661 2 [.small 2, .small 5, .small 53, .small 61]]]]]⟩,
  ⟨7001, 7013, [.lucas 7013 2 [.small 2, .lucas 1753 7 [.small 2, .small 3, .small 73]], .lucas 49098011 2 [.small 2, .small 5, .small 13, .small 293, .lucas 1289 6 [.small 2, .small 7, .small 23]]]⟩,
  ⟨7013, 7043, [.lucas 7043 2 [.small 2, .small 7, .small 503], .lucas 49392557 2 [.small 2, .small 283, .lucas 43633 5 [.small 2, .small 3, .small 101]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence59 : Evidence 6907 112 15 group59 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group60 : List Row := [
  ⟨7019, 7331, [.lucas 7331 2 [.small 2, .small 5, .small 733], .lucas 51456287 7 [.small 2, .small 7, .lucas 3675449 3 [.small 2, .small 7, .lucas 65633 3 [.small 2, .small 7, .small 293]]]]⟩,
  ⟨7027, 7057, [.lucas 7057 5 [.small 2, .small 3, .small 7], .lucas 49589537 3 [.small 2, .small 29, .lucas 53437 2 [.small 2, .small 3, .small 61, .small 73]]]⟩,
  ⟨7039, 7129, [.lucas 7129 7 [.small 2, .small 3, .small 11], .lucas 50181029 2 [.small 2, .small 37, .small 409, .small 829]]⟩,
  ⟨7043, 7187, [.lucas 7187 2 [.small 2, .lucas 3593 3 [.small 2, .small 449]], .lucas 50618039 17 [.small 2, .small 89, .small 199, .lucas 1429 6 [.small 2, .small 3, .small 7, .small 17]]]⟩,
  ⟨7057, 7309, [.lucas 7309 6 [.small 2, .small 3, .small 7, .small 29], .lucas 51579611 6 [.small 2, .small 5, .small 73, .lucas 70657 7 [.small 2, .small 3, .small 23]]]⟩,
  ⟨7069, 7219, [.lucas 7219 2 [.small 2, .small 3, .small 401], .lucas 51031109 2 [.small 2, .small 71, .lucas 179687 5 [.small 2, .small 13, .lucas 6911 7 [.small 2, .small 5, .small 691]]]]⟩,
  ⟨7079, 7109, [.lucas 7109 2 [.small 2, .lucas 1777 5 [.small 2, .small 3, .small 37]], .lucas 50324609 3 [.small 2, .lucas 393161 3 [.small 2, .small 5, .lucas 9829 10 [.small 2, .small 3, .small 7, .small 13]]]]⟩,
  ⟨7103, 7193, [.lucas 7193 3 [.small 2, .small 29, .small 31], .lucas 51091877 2 [.small 2, .small 11, .small 59, .lucas 19681 11 [.small 2, .small 3, .small 5, .small 41]]]⟩,
  ⟨7109, 7127, [.lucas 7127 5 [.small 2, .small 7, .small 509], .lucas 50665841 3 [.small 2, .small 5, .small 739, .small 857]]⟩,
  ⟨7121, 7481, [.lucas 7481 6 [.small 2, .small 5, .small 11, .small 17], .lucas 53272199 7 [.small 2, .small 7, .small 31, .small 131, .small 937]]⟩,
  ⟨7127, 7127, [.lucas 7127 5 [.small 2, .small 7, .small 509], .lucas 50794127 5 [.small 2, .small 193, .lucas 131591 11 [.small 2, .small 5, .lucas 13159 3 [.small 2, .small 3, .small 17, .small 43]]]]⟩,
  ⟨7129, 7177, [.lucas 7177 10 [.small 2, .small 3, .small 13, .small 23], .lucas 51164831 11 [.small 2, .small 5, .lucas 5116483 3 [.small 2, .small 3, .small 7, .lucas 5801 3 [.small 2, .small 5, .small 29]]]]⟩,
  ⟨7151, 7331, [.lucas 7331 2 [.small 2, .small 5, .small 733], .lucas 52423979 2 [.small 2, .small 59, .lucas 444271 3 [.small 2, .small 3, .small 5, .small 59, .small 251]]]⟩,
  ⟨7159, 7459, [.lucas 7459 2 [.small 2, .small 3, .small 11, .small 113], .lucas 53398979 2 [.small 2, .lucas 26699489 3 [.small 2, .small 29, .lucas 28771 2 [.small 2, .small 3, .small 5, .small 7, .small 137]]]]⟩,
  ⟨7177, 7177, [.lucas 7177 10 [.small 2, .small 3, .small 13, .small 23], .lucas 51509327 5 [.small 2, .small 11, .lucas 2341333 2 [.small 2, .small 3, .small 7, .small 19, .small 163]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence60 : Evidence 7019 168 15 group60 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group61 : List Row := [
  ⟨7187, 7187, [.lucas 7187 2 [.small 2, .lucas 3593 3 [.small 2, .small 449]], .lucas 51652967 5 [.small 2, .small 59, .small 107, .lucas 4091 2 [.small 2, .small 5, .small 409]]]⟩,
  ⟨7193, 7433, [.lucas 7433 3 [.small 2, .small 929], .lucas 53465567 5 [.small 2, .small 7, .small 11, .lucas 49597 5 [.small 2, .small 3, .lucas 4133 2 [.small 2, .lucas 1033 5 [.small 2, .small 3, .small 43]]]]]⟩,
  ⟨7207, 7213, [.lucas 7213 5 [.small 2, .small 3, .small 601], .lucas 51984089 3 [.small 2, .small 13, .small 191, .lucas 2617 5 [.small 2, .small 3, .small 109]]]⟩,
  ⟨7211, 7283, [.lucas 7283 2 [.small 2, .small 11, .small 331], .lucas 52517711 7 [.small 2, .small 5, .small 7, .small 19, .lucas 5641 14 [.small 2, .small 3, .small 5, .small 47]]]⟩,
  ⟨7213, 7573, [.lucas 7573 2 [.small 2, .small 3, .small 631], .lucas 54624047 5 [.small 2, .small 31, .small 347, .lucas 2539 2 [.small 2, .small 3, .small 47]]]⟩,
  ⟨7219, 7297, [.lucas 7297 5 [.small 2, .small 3, .small 19], .lucas 52677041 11 [.small 2, .small 5, .small 13, .lucas 50651 2 [.small 2, .small 5, .small 1013]]]⟩,
  ⟨7229, 7229, [.lucas 7229 2 [.small 2, .small 13, .small 139], .lucas 52258439 7 [.small 2, .small 23, .lucas 1136053 2 [.small 2, .small 3, .small 67, .small 157]]]⟩,
  ⟨7237, 7237, [.lucas 7237 2 [.small 2, .small 3, .small 67], .lucas 52374167 5 [.small 2, .small 13, .small 37, .lucas 54443 2 [.small 2, .small 163, .small 167]]]⟩,
  ⟨7243, 8011, [.lucas 8011 14 [.small 2, .small 3, .small 5, .small 89], .lucas 58023671 31 [.small 2, .small 5, .small 251, .lucas 23117 2 [.small 2, .lucas 5779 2 [.small 2, .small 3, .small 107]]]]⟩,
  ⟨7247, 7247, [.lucas 7247 5 [.small 2, .lucas 3623 5 [.small 2, .lucas 1811 6 [.small 2, .small 5, .small 181]]], .lucas 52519007 5 [.small 2, .lucas 1741 2 [.small 2, .small 3, .small 5, .small 29], .lucas 15083 2 [.small 2, .lucas 7541 2 [.small 2, .small 5, .small 13, .small 29]]]]⟩,
  ⟨7253, 7487, [.lucas 7487 5 [.small 2, .small 19, .small 197], .lucas 54303209 3 [.small 2, .lucas 6787901 2 [.small 2, .small 5, .small 7, .lucas 9697 10 [.small 2, .small 3, .small 101]]]]⟩,
  ⟨7283, 7487, [.lucas 7487 5 [.small 2, .small 19, .small 197], .lucas 54527819 2 [.small 2, .lucas 2999 17 [.small 2, .lucas 1499 2 [.small 2, .small 7, .small 107]], .lucas 9091 3 [.small 2, .small 3, .small 5, .small 101]]]⟩,
  ⟨7297, 7309, [.lucas 7309 6 [.small 2, .small 3, .small 7, .small 29], .lucas 53333771 2 [.small 2, .small 5, .small 7, .small 263, .lucas 2897 3 [.small 2, .small 181]]]⟩,
  ⟨7307, 7517, [.lucas 7517 2 [.small 2, .lucas 1879 6 [.small 2, .small 3, .small 313]], .lucas 54926717 2 [.small 2, .small 13, .small 41, .lucas 25763 5 [.small 2, .small 11, .lucas 1171 2 [.small 2, .small 3, .small 5, .small 13]]]]⟩,
  ⟨7309, 7417, [.lucas 7417 5 [.small 2, .small 3, .small 103], .lucas 54210851 6 [.small 2, .small 5, .lucas 1084217 5 [.small 2, .small 7, .small 19, .small 1019]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence61 : Evidence 7187 134 15 group61 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group62 : List Row := [
  ⟨7321, 7351, [.lucas 7351 6 [.small 2, .small 3, .small 5, .small 7], .lucas 53816669 2 [.small 2, .small 277, .lucas 48571 2 [.small 2, .small 3, .small 5, .lucas 1619 2 [.small 2, .small 809]]]]⟩,
  ⟨7331, 7643, [.lucas 7643 2 [.small 2, .lucas 3821 3 [.small 2, .small 5, .small 191]], .lucas 56030831 23 [.small 2, .small 5, .lucas 5603083 2 [.small 2, .small 3, .lucas 933847 3 [.small 2, .small 3, .small 23, .small 67, .small 101]]]]⟩,
  ⟨7333, 7561, [.lucas 7561 13 [.small 2, .small 3, .small 5, .small 7], .lucas 55444811 2 [.small 2, .small 5, .small 29, .lucas 191189 2 [.small 2, .lucas 47797 5 [.small 2, .small 3, .small 7, .small 569]]]]⟩,
  ⟨7349, 7349, [.lucas 7349 2 [.small 2, .small 11, .small 167], .lucas 54007799 17 [.small 2, .small 13, .small 277, .lucas 7499 2 [.small 2, .small 23, .small 163]]]⟩,
  ⟨7351, 7489, [.lucas 7489 7 [.small 2, .small 3, .small 13], .lucas 55051637 2 [.small 2, .small 73, .lucas 188533 2 [.small 2, .small 3, .lucas 5237 3 [.small 2, .small 7, .small 11, .small 17]]]]⟩,
  ⟨7369, 7477, [.lucas 7477 2 [.small 2, .small 3, .small 7, .small 89], .lucas 55098011 2 [.small 2, .small 5, .small 11, .lucas 500891 2 [.small 2, .small 5, .small 13, .lucas 3853 2 [.small 2, .small 3, .small 107]]]]⟩,
  ⟨7393, 7477, [.lucas 7477 2 [.small 2, .small 3, .small 7, .small 89], .lucas 55277459 2 [.small 2, .lucas 27638729 3 [.small 2, .small 13, .lucas 265757 2 [.small 2, .small 29, .small 79]]]]⟩,
  ⟨7411, 7561, [.lucas 7561 13 [.small 2, .small 3, .small 5, .small 7], .lucas 56034569 3 [.small 2, .small 53, .lucas 132157 2 [.small 2, .small 3, .lucas 3671 13 [.small 2, .small 5, .small 367]]]]⟩,
  ⟨7417, 7537, [.lucas 7537 7 [.small 2, .small 3, .small 157], .lucas 55901927 5 [.small 2, .lucas 27950963 2 [.small 2, .small 13, .small 277, .lucas 3881 13 [.small 2, .small 5, .small 97]]]]⟩,
  ⟨7433, 7541, [.lucas 7541 2 [.small 2, .small 5, .small 13, .small 29], .lucas 56052251 2 [.small 2, .small 5, .lucas 224209 7 [.small 2, .small 3, .small 173]]]⟩,
  ⟨7451, 7559, [.lucas 7559 13 [.small 2, .lucas 3779 2 [.small 2, .lucas 1889 3 [.small 2, .small 59]]], .lucas 56322107 2 [.small 2, .small 641, .lucas 43933 2 [.small 2, .small 3, .small 7, .small 523]]]⟩,
  ⟨7457, 7487, [.lucas 7487 5 [.small 2, .small 19, .small 197], .lucas 55830557 2 [.small 2, .small 853, .lucas 16363 2 [.small 2, .small 3, .small 101]]]⟩,
  ⟨7459, 7477, [.lucas 7477 2 [.small 2, .small 3, .small 7, .small 89], .lucas 55770941 2 [.small 2, .small 5, .small 109, .lucas 25583 5 [.small 2, .lucas 12791 7 [.small 2, .small 5, .lucas 1279 3 [.small 2, .small 3, .small 71]]]]]⟩,
  ⟨7477, 7507, [.lucas 7507 2 [.small 2, .small 3, .small 139], .lucas 56129837 2 [.small 2, .small 7, .small 227, .lucas 8831 7 [.small 2, .small 5, .small 883]]]⟩,
  ⟨7481, 7583, [.lucas 7583 5 [.small 2, .small 17, .small 223], .lucas 56728421 2 [.small 2, .small 5, .small 7, .small 41, .lucas 9883 2 [.small 2, .small 3, .small 61]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence62 : Evidence 7321 166 15 group62 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group63 : List Row := [
  ⟨7487, 7517, [.lucas 7517 2 [.small 2, .lucas 1879 6 [.small 2, .small 3, .small 313]], .lucas 56279777 3 [.small 2, .small 7, .small 43, .lucas 5843 2 [.small 2, .small 23, .small 127]]]⟩,
  ⟨7489, 7489, [.lucas 7489 7 [.small 2, .small 3, .small 13], .lucas 56085119 17 [.small 2, .small 37, .small 311, .lucas 2437 2 [.small 2, .small 3, .small 7, .small 29]]]⟩,
  ⟨7499, 7541, [.lucas 7541 2 [.small 2, .small 5, .small 13, .small 29], .lucas 56549957 2 [.small 2, .small 17, .lucas 831617 3 [.small 2, .small 73, .small 89]]]⟩,
  ⟨7507, 7537, [.lucas 7537 7 [.small 2, .small 3, .small 157], .lucas 56580257 5 [.small 2, .small 53, .small 73, .small 457]]⟩,
  ⟨7517, 7703, [.lucas 7703 5 [.small 2, .lucas 3851 2 [.small 2, .small 5, .small 7, .small 11]], .lucas 57903449 3 [.small 2, .lucas 1193 3 [.small 2, .small 149], .lucas 6067 2 [.small 2, .small 3, .small 337]]]⟩,
  ⟨7523, 7583, [.lucas 7583 5 [.small 2, .small 17, .small 223], .lucas 57046907 5 [.small 2, .small 7, .small 461, .lucas 8839 3 [.small 2, .small 3, .small 491]]]⟩,
  ⟨7529, 7559, [.lucas 7559 13 [.small 2, .lucas 3779 2 [.small 2, .lucas 1889 3 [.small 2, .small 59]]], .lucas 56911709 2 [.small 2, .small 7, .lucas 2032561 14 [.small 2, .small 3, .small 5, .small 941]]]⟩,
  ⟨7537, 7879, [.lucas 7879 3 [.small 2, .small 3, .small 13, .small 101], .lucas 59384021 10 [.small 2, .small 5, .small 137, .lucas 21673 10 [.small 2, .small 3, .small 7, .small 43]]]⟩,
  ⟨7541, 7559, [.lucas 7559 13 [.small 2, .lucas 3779 2 [.small 2, .lucas 1889 3 [.small 2, .small 59]]], .lucas 57002417 3 [.small 2, .lucas 3562651 2 [.small 2, .small 3, .small 5, .small 7, .small 13, .small 29]]]⟩,
  ⟨7547, 7547, [.lucas 7547 2 [.small 2, .small 7, .small 11], .lucas 56957207 5 [.small 2, .lucas 28478603 2 [.small 2, .lucas 14239301 2 [.small 2, .small 5, .small 23, .small 41, .small 151]]]]⟩,
  ⟨7549, 7621, [.lucas 7621 2 [.small 2, .small 3, .small 5, .small 127], .lucas 57530927 5 [.small 2, .lucas 1481 3 [.small 2, .small 5, .small 37], .lucas 19423 3 [.small 2, .small 3, .small 13, .small 83]]]⟩,
  ⟨7559, 7727, [.lucas 7727 5 [.small 2, .lucas 3863 5 [.small 2, .lucas 1931 2 [.small 2, .small 5, .small 193]]], .lucas 58408391 13 [.small 2, .small 5, .small 257, .lucas 22727 5 [.small 2, .small 11, .lucas 1033 5 [.small 2, .small 3, .small 43]]]]⟩,
  ⟨7561, 7603, [.lucas 7603 2 [.small 2, .small 3, .small 7, .small 181], .lucas 57486281 3 [.small 2, .small 5, .small 491, .lucas 2927 5 [.small 2, .small 7, .small 11, .small 19]]]⟩,
  ⟨7573, 7573, [.lucas 7573 2 [.small 2, .small 3, .small 631], .lucas 57350327 5 [.small 2, .small 11, .lucas 2606833 10 [.small 2, .small 3, .small 43, .small 421]]]⟩,
  ⟨7577, 7583, [.lucas 7583 5 [.small 2, .small 17, .small 223], .lucas 57456389 2 [.small 2, .small 11, .small 61, .lucas 21407 5 [.small 2, .small 7, .small 11, .small 139]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence63 : Evidence 7487 96 15 group63 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group64 : List Row := [
  ⟨7583, 7793, [.lucas 7793 3 [.small 2, .small 487], .lucas 59094317 2 [.small 2, .lucas 14773579 2 [.small 2, .small 3, .small 17, .lucas 144839 7 [.small 2, .small 139, .small 521]]]]⟩,
  ⟨7589, 7589, [.lucas 7589 2 [.small 2, .small 7, .small 271], .lucas 57592919 13 [.small 2, .small 587, .lucas 49057 5 [.small 2, .small 3, .small 7, .small 73]]]⟩,
  ⟨7591, 7621, [.lucas 7621 2 [.small 2, .small 3, .small 5, .small 127], .lucas 57851009 3 [.small 2, .lucas 451961 3 [.small 2, .small 5, .lucas 11299 3 [.small 2, .small 3, .small 7, .small 269]]]]⟩,
  ⟨7603, 7753, [.lucas 7753 10 [.small 2, .small 3, .small 17, .small 19], .lucas 58946057 3 [.small 2, .small 13, .small 19, .small 23, .lucas 1297 10 [.small 2, .small 3]]]⟩,
  ⟨7607, 7703, [.lucas 7703 5 [.small 2, .lucas 3851 2 [.small 2, .small 5, .small 7, .small 11]], .lucas 58596719 11 [.small 2, .lucas 29298359 19 [.small 2, .lucas 1811 6 [.small 2, .small 5, .small 181], .lucas 8089 17 [.small 2, .small 3, .small 337]]]]⟩,
  ⟨7621, 7759, [.lucas 7759 3 [.small 2, .small 3, .small 431], .lucas 59131337 3 [.small 2, .small 11, .lucas 671947 3 [.small 2, .small 3, .small 11, .lucas 10181 2 [.small 2, .small 5, .small 509]]]]⟩,
  ⟨7639, 7759, [.lucas 7759 3 [.small 2, .small 3, .small 431], .lucas 59270999 7 [.small 2, .lucas 29635499 2 [.small 2, .small 197, .lucas 75217 5 [.small 2, .small 3, .lucas 1567 3 [.small 2, .small 3, .small 29]]]]]⟩,
  ⟨7643, 7757, [.lucas 7757 2 [.small 2, .small 7, .small 277], .lucas 59286749 2 [.small 2, .lucas 14821687 3 [.small 2, .small 3, .small 11, .lucas 74857 5 [.small 2, .small 3, .lucas 3119 7 [.small 2, .lucas 1559 19 [.small 2, .small 19, .small 41]]]]]]⟩,
  ⟨7649, 7877, [.lucas 7877 2 [.small 2, .small 11, .small 179], .lucas 60251171 6 [.small 2, .small 5, .small 7, .small 37, .small 43, .small 541]]⟩,
  ⟨7669, 7687, [.lucas 7687 6 [.small 2, .small 3, .small 7, .small 61], .lucas 58951601 3 [.small 2, .small 5, .small 293, .small 503]]⟩,
  ⟨7673, 7691, [.lucas 7691 2 [.small 2, .small 5, .small 769], .lucas 59013041 3 [.small 2, .small 5, .lucas 737663 5 [.small 2, .small 271, .lucas 1361 3 [.small 2, .small 5, .small 17]]]]⟩,
  ⟨7681, 7681, [.lucas 7681 17 [.small 2, .small 3, .small 5], .lucas 58997759 7 [.small 2, .small 37, .small 59, .lucas 13513 5 [.small 2, .small 3, .small 563]]]⟩,
  ⟨7687, 7759, [.lucas 7759 3 [.small 2, .small 3, .small 431], .lucas 59643431 21 [.small 2, .small 5, .small 7, .small 11, .small 29, .lucas 2671 7 [.small 2, .small 3, .small 5, .small 89]]]⟩,
  ⟨7691, 8039, [.lucas 8039 11 [.small 2, .lucas 4019 2 [.small 2, .small 7, .small 41]], .lucas 61827947 2 [.small 2, .small 17, .lucas 1818469 2 [.small 2, .small 3, .lucas 50513 3 [.small 2, .small 7, .small 11, .small 41]]]]⟩,
  ⟨7699, 8011, [.lucas 8011 14 [.small 2, .small 3, .small 5, .small 89], .lucas 61676687 5 [.small 2, .lucas 30838343 5 [.small 2, .small 577, .lucas 26723 2 [.small 2, .small 31, .small 431]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence64 : Evidence 7583 120 15 group64 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group65 : List Row := [
  ⟨7703, 7823, [.lucas 7823 5 [.small 2, .lucas 3911 13 [.small 2, .small 5, .small 17, .small 23]], .lucas 60260567 5 [.small 2, .lucas 30130283 2 [.small 2, .small 7, .small 13, .lucas 165551 7 [.small 2, .small 5, .small 7, .small 11, .small 43]]]]⟩,
  ⟨7717, 7723, [.lucas 7723 3 [.small 2, .small 3, .small 11, .small 13], .lucas 59598389 2 [.small 2, .lucas 14899597 2 [.small 2, .small 3, .small 643, .lucas 1931 2 [.small 2, .small 5, .small 193]]]]⟩,
  ⟨7723, 7741, [.lucas 7741 7 [.small 2, .small 3, .small 5, .small 43], .lucas 59783741 2 [.small 2, .small 5, .small 41, .lucas 72907 2 [.small 2, .small 3, .small 29, .small 419]]]⟩,
  ⟨7727, 7793, [.lucas 7793 3 [.small 2, .small 487], .lucas 60216509 2 [.small 2, .small 11, .small 31, .small 131, .small 337]]⟩,
  ⟨7741, 7753, [.lucas 7753 10 [.small 2, .small 3, .small 17, .small 19], .lucas 60015971 2 [.small 2, .small 5, .small 7, .small 23, .lucas 37277 2 [.small 2, .lucas 9319 3 [.small 2, .small 3, .lucas 1553 3 [.small 2, .small 97]]]]]⟩,
  ⟨7753, 7927, [.lucas 7927 3 [.small 2, .small 3, .lucas 1321 13 [.small 2, .small 3, .small 5, .small 11]], .lucas 61458029 2 [.small 2, .small 67, .lucas 229321 23 [.small 2, .small 3, .small 5, .small 7, .small 13]]]⟩,
  ⟨7757, 7757, [.lucas 7757 2 [.small 2, .small 7, .small 277], .lucas 60171047 5 [.small 2, .small 13, .lucas 2314271 7 [.small 2, .small 5, .small 7, .lucas 4723 2 [.small 2, .small 3, .small 787]]]]⟩,
  ⟨7759, 7789, [.lucas 7789 2 [.small 2, .small 3, .small 11, .small 59], .lucas 60434849 3 [.small 2, .small 839, .lucas 2251 7 [.small 2, .small 3, .small 5]]]⟩,
  ⟨7789, 7927, [.lucas 7927 3 [.small 2, .small 3, .lucas 1321 13 [.small 2, .small 3, .small 5, .small 11]], .lucas 61743401 6 [.small 2, .small 5, .small 73, .lucas 4229 2 [.small 2, .small 7, .small 151]]]⟩,
  ⟨7793, 7937, [.lucas 7937 3 [.small 2, .small 31], .lucas 61853039 23 [.small 2, .small 13, .small 17, .lucas 139939 7 [.small 2, .small 3, .small 83, .small 281]]]⟩,
  ⟨7817, 7817, [.lucas 7817 3 [.small 2, .small 977], .lucas 61105487 5 [.small 2, .small 13, .lucas 2350211 2 [.small 2, .small 5, .small 197, .lucas 1193 3 [.small 2, .small 149]]]]⟩,
  ⟨7823, 7853, [.lucas 7853 2 [.small 2, .small 13, .small 151], .lucas 61434017 3 [.small 2, .small 7, .lucas 274259 2 [.small 2, .small 241, .small 569]]]⟩,
  ⟨7829, 7937, [.lucas 7937 3 [.small 2, .small 31], .lucas 62138771 2 [.small 2, .small 5, .small 233, .lucas 26669 2 [.small 2, .small 59, .small 113]]]⟩,
  ⟨7841, 7883, [.lucas 7883 2 [.small 2, .small 7, .small 563], .lucas 61810601 3 [.small 2, .small 5, .small 29, .lucas 10657 7 [.small 2, .small 3, .small 37]]]⟩,
  ⟨7853, 7853, [.lucas 7853 2 [.small 2, .small 13, .small 151], .lucas 61669607 10 [.small 2, .small 71, .lucas 434293 2 [.small 2, .small 3, .lucas 36191 7 [.small 2, .small 5, .small 7, .small 11, .small 47]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence65 : Evidence 7703 164 15 group65 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group66 : List Row := [
  ⟨7867, 7867, [.lucas 7867 3 [.small 2, .small 3, .small 19, .small 23], .lucas 61889687 5 [.small 2, .small 97, .small 263, .lucas 1213 2 [.small 2, .small 3, .small 101]]]⟩,
  ⟨7873, 7933, [.lucas 7933 2 [.small 2, .small 3, .small 661], .lucas 62456507 2 [.small 2, .small 7, .small 31, .lucas 143909 2 [.small 2, .lucas 35977 10 [.small 2, .small 3, .lucas 1499 2 [.small 2, .small 7, .small 107]]]]]⟩,
  ⟨7877, 7907, [.lucas 7907 2 [.small 2, .small 59, .small 67], .lucas 62283437 2 [.small 2, .small 43, .small 257, .lucas 1409 3 [.small 2, .small 11]]]⟩,
  ⟨7879, 8011, [.lucas 8011 14 [.small 2, .small 3, .small 5, .small 89], .lucas 63118667 2 [.small 2, .small 13, .small 31, .lucas 78311 14 [.small 2, .small 5, .small 41, .small 191]]]⟩,
  ⟨7883, 8147, [.lucas 8147 2 [.small 2, .lucas 4073 3 [.small 2, .small 509]], .lucas 64222799 7 [.small 2, .small 59, .small 367, .lucas 1483 2 [.small 2, .small 3, .small 13, .small 19]]]⟩,
  ⟨7901, 7901, [.lucas 7901 2 [.small 2, .small 5, .small 79], .lucas 62425799 7 [.small 2, .lucas 31212899 2 [.small 2, .small 509, .lucas 30661 2 [.small 2, .small 3, .small 5, .small 7, .small 73]]]]⟩,
  ⟨7907, 8069, [.lucas 8069 2 [.small 2, .lucas 2017 5 [.small 2, .small 3, .small 7]], .lucas 63801581 2 [.small 2, .small 5, .lucas 3190079 7 [.small 2, .small 47, .lucas 33937 5 [.small 2, .small 3, .small 7, .small 101]]]]⟩,
  ⟨7919, 7919, [.lucas 7919 7 [.small 2, .small 37, .small 107], .lucas 62710559 7 [.small 2, .small 23, .lucas 1363273 5 [.small 2, .small 3, .small 43, .lucas 1321 13 [.small 2, .small 3, .small 5, .small 11]]]]⟩,
  ⟨7927, 8017, [.lucas 8017 5 [.small 2, .small 3, .small 167], .lucas 63550757 2 [.small 2, .small 37, .lucas 429397 6 [.small 2, .small 3, .small 11, .lucas 3253 2 [.small 2, .small 3, .small 271]]]]⟩,
  ⟨7933, 8011, [.lucas 8011 14 [.small 2, .small 3, .small 5, .small 89], .lucas 63551261 2 [.small 2, .small 5, .small 59, .lucas 53857 5 [.small 2, .small 3, .small 11, .small 17]]]⟩,
  ⟨7937, 8087, [.lucas 8087 5 [.small 2, .small 13, .small 311], .lucas 64186517 2 [.small 2, .lucas 16046629 2 [.small 2, .small 3, .small 13, .small 29, .lucas 3547 2 [.small 2, .small 3, .small 197]]]]⟩,
  ⟨7949, 8009, [.lucas 8009 3 [.small 2, .small 7, .small 11, .small 13], .lucas 63663539 2 [.small 2, .small 17, .small 887, .lucas 2111 7 [.small 2, .small 5, .small 211]]]⟩,
  ⟨7951, 7951, [.lucas 7951 6 [.small 2, .small 3, .small 5, .small 53], .lucas 63218399 17 [.small 2, .small 23, .lucas 1374313 7 [.small 2, .small 3, .small 173, .small 331]]]⟩,
  ⟨7963, 8161, [.lucas 8161 7 [.small 2, .small 3, .small 5, .small 17], .lucas 64986041 11 [.small 2, .small 5, .small 7, .small 23, .lucas 10091 2 [.small 2, .small 5, .small 1009]]]⟩,
  ⟨7993, 7993, [.lucas 7993 5 [.small 2, .small 3, .small 37], .lucas 63888047 5 [.small 2, .small 239, .lucas 133657 7 [.small 2, .small 3, .lucas 5569 13 [.small 2, .small 3, .small 29]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence66 : Evidence 7867 142 15 group66 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group67 : List Row := [
  ⟨8009, 8069, [.lucas 8069 2 [.small 2, .lucas 2017 5 [.small 2, .small 3, .small 7]], .lucas 64624619 2 [.small 2, .small 23, .lucas 1404883 2 [.small 2, .small 3, .lucas 78049 7 [.small 2, .small 3, .small 271]]]]⟩,
  ⟨8011, 8089, [.lucas 8089 17 [.small 2, .small 3, .small 337], .lucas 64800977 3 [.small 2, .small 163, .lucas 24847 3 [.small 2, .small 3, .small 41, .small 101]]]⟩,
  ⟨8017, 8179, [.lucas 8179 2 [.small 2, .small 3, .small 29, .small 47], .lucas 65571041 3 [.small 2, .small 5, .small 17, .lucas 24107 2 [.small 2, .small 17, .small 709]]]⟩,
  ⟨8039, 8069, [.lucas 8069 2 [.small 2, .lucas 2017 5 [.small 2, .small 3, .small 7]], .lucas 64866689 3 [.small 2, .small 659, .small 769]]⟩,
  ⟨8053, 8167, [.lucas 8167 3 [.small 2, .small 3, .lucas 1361 3 [.small 2, .small 5, .small 17]], .lucas 65768849 3 [.small 2, .lucas 4110553 7 [.small 2, .small 3, .small 37, .lucas 1543 5 [.small 2, .small 3, .small 257]]]]⟩,
  ⟨8059, 8059, [.lucas 8059 3 [.small 2, .small 3, .small 17, .small 79], .lucas 64947479 7 [.small 2, .lucas 32473739 2 [.small 2, .small 11, .lucas 1109 2 [.small 2, .small 277]]]]⟩,
  ⟨8069, 8117, [.lucas 8117 2 [.small 2, .lucas 2029 2 [.small 2, .small 3, .small 13]], .lucas 65496071 11 [.small 2, .small 5, .small 17, .small 131, .small 173]]⟩,
  ⟨8081, 8093, [.lucas 8093 2 [.small 2, .small 7, .small 17], .lucas 65399531 2 [.small 2, .small 5, .small 7, .small 643, .lucas 1453 2 [.small 2, .small 3, .small 11]]]⟩,
  ⟨8087, 8117, [.lucas 8117 2 [.small 2, .lucas 2029 2 [.small 2, .small 3, .small 13]], .lucas 65642177 3 [.small 2, .lucas 1025659 10 [.small 2, .small 3, .small 19, .lucas 2999 17 [.small 2, .lucas 1499 2 [.small 2, .small 7, .small 107]]]]]⟩,
  ⟨8089, 8269, [.lucas 8269 2 [.small 2, .small 3, .small 13, .small 53], .lucas 66887939 2 [.small 2, .small 13, .lucas 2572613 2 [.small 2, .small 7, .small 139, .small 661]]]⟩,
  ⟨8093, 8093, [.lucas 8093 2 [.small 2, .small 7, .small 17], .lucas 65496647 5 [.small 2, .lucas 2819 2 [.small 2, .lucas 1409 3 [.small 2, .small 11]], .lucas 11617 10 [.small 2, .small 3, .small 11]]]⟩,
  ⟨8101, 8161, [.lucas 8161 7 [.small 2, .small 3, .small 5, .small 17], .lucas 66112259 2 [.small 2, .small 23, .lucas 1437223 3 [.small 2, .small 3, .small 31, .lucas 7727 5 [.small 2, .lucas 3863 5 [.small 2, .lucas 1931 2 [.small 2, .small 5, .small 193]]]]]]⟩,
  ⟨8111, 8111, [.lucas 8111 11 [.small 2, .small 5, .small 811], .lucas 65788319 7 [.small 2, .small 311, .lucas 105769 7 [.small 2, .small 3, .small 13, .small 113]]]⟩,
  ⟨8117, 8147, [.lucas 8147 2 [.small 2, .lucas 4073 3 [.small 2, .small 509]], .lucas 66129197 2 [.small 2, .small 7, .small 19, .lucas 124303 3 [.small 2, .small 3, .lucas 20717 2 [.small 2, .lucas 5179 2 [.small 2, .small 3, .small 863]]]]]⟩,
  ⟨8123, 8171, [.lucas 8171 2 [.small 2, .small 5, .small 19, .small 43], .lucas 66373031 7 [.small 2, .small 5, .lucas 6637303 10 [.small 2, .small 3, .small 7, .lucas 1951 3 [.small 2, .small 3, .small 5, .small 13]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence67 : Evidence 8009 138 15 group67 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group68 : List Row := [
  ⟨8147, 8219, [.lucas 8219 2 [.small 2, .small 7, .small 587], .lucas 66960191 21 [.small 2, .small 5, .small 11, .lucas 55339 2 [.small 2, .small 3, .small 23, .small 401]]]⟩,
  ⟨8161, 8329, [.lucas 8329 7 [.small 2, .small 3, .small 347], .lucas 67972967 5 [.small 2, .lucas 33986483 2 [.small 2, .lucas 16993241 3 [.small 2, .small 5, .small 11, .lucas 3511 7 [.small 2, .small 3, .small 5, .small 13]]]]]⟩,
  ⟨8167, 8179, [.lucas 8179 2 [.small 2, .small 3, .small 29, .small 47], .lucas 66797891 14 [.small 2, .small 5, .lucas 6679789 10 [.small 2, .small 3, .small 409, .lucas 1361 3 [.small 2, .small 5, .small 17]]]]⟩,
  ⟨8171, 8243, [.lucas 8243 2 [.small 2, .small 13, .small 317], .lucas 67353551 11 [.small 2, .small 5, .small 11, .small 151, .small 811]]⟩,
  ⟨8179, 8311, [.lucas 8311 3 [.small 2, .small 3, .small 5, .small 277], .lucas 67975667 5 [.small 2, .small 11, .lucas 3089803 3 [.small 2, .small 3, .lucas 514967 5 [.small 2, .small 37, .lucas 6959 7 [.small 2, .small 7, .small 71]]]]]⟩,
  ⟨8191, 8293, [.lucas 8293 2 [.small 2, .small 3, .small 691], .lucas 67927961 3 [.small 2, .small 5, .small 43, .small 73, .small 541]]⟩,
  ⟨8209, 8209, [.lucas 8209 7 [.small 2, .small 3, .small 19], .lucas 67387679 7 [.small 2, .lucas 33693839 7 [.small 2, .small 31, .small 59, .small 61, .small 151]]]⟩,
  ⟨8219, 8219, [.lucas 8219 2 [.small 2, .small 7, .small 587], .lucas 67551959 13 [.small 2, .lucas 3023 5 [.small 2, .lucas 1511 11 [.small 2, .small 5, .small 151]], .lucas 11173 5 [.small 2, .small 3, .small 7, .small 19]]]⟩,
  ⟨8221, 8581, [.lucas 8581 6 [.small 2, .small 3, .small 5, .small 11, .small 13], .lucas 70544399 7 [.small 2, .lucas 35272199 7 [.small 2, .small 13, .lucas 1356623 5 [.small 2, .small 31, .lucas 21881 3 [.small 2, .small 5, .small 547]]]]]⟩,
  ⟨8231, 8273, [.lucas 8273 3 [.small 2, .small 11, .small 47], .lucas 68095061 2 [.small 2, .small 5, .small 11, .lucas 309523 3 [.small 2, .small 3, .small 79, .small 653]]]⟩,
  ⟨8233, 8443, [.lucas 8443 2 [.small 2, .small 3, .small 7, .small 67], .lucas 69511217 3 [.small 2, .lucas 4344451 10 [.small 2, .small 3, .small 5, .small 11, .lucas 2633 3 [.small 2, .small 7, .small 47]]]]⟩,
  ⟨8237, 8237, [.lucas 8237 2 [.small 2, .small 29, .small 71], .lucas 67848167 5 [.small 2, .small 47, .small 191, .lucas 3779 2 [.small 2, .lucas 1889 3 [.small 2, .small 59]]]]⟩,
  ⟨8243, 8291, [.lucas 8291 2 [.small 2, .small 5, .small 829], .lucas 68342711 13 [.small 2, .small 5, .lucas 6834271 3 [.small 2, .small 3, .small 5, .small 37, .small 47, .small 131]]]⟩,
  ⟨8263, 8563, [.lucas 8563 2 [.small 2, .small 3, .lucas 1427 2 [.small 2, .small 23, .small 31]], .lucas 70756067 2 [.small 2, .small 797, .lucas 44389 2 [.small 2, .small 3, .small 137]]]⟩,
  ⟨8269, 8311, [.lucas 8311 3 [.small 2, .small 3, .small 5, .small 277], .lucas 68723657 3 [.small 2, .small 17, .lucas 505321 13 [.small 2, .small 3, .small 5, .lucas 4211 6 [.small 2, .small 5, .small 421]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence68 : Evidence 8147 126 15 group68 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group69 : List Row := [
  ⟨8273, 8291, [.lucas 8291 2 [.small 2, .small 5, .small 829], .lucas 68591441 3 [.small 2, .small 5, .small 883, .small 971]]⟩,
  ⟨8287, 8287, [.lucas 8287 3 [.small 2, .small 3, .lucas 1381 2 [.small 2, .small 3, .small 5, .small 23]], .lucas 68674367 5 [.small 2, .small 23, .small 83, .lucas 17987 5 [.small 2, .small 17, .small 23]]]⟩,
  ⟨8291, 8609, [.lucas 8609 3 [.small 2, .small 269], .lucas 71377217 3 [.small 2, .lucas 1115269 2 [.small 2, .small 3, .small 7, .small 11, .small 17, .small 71]]]⟩,
  ⟨8293, 8311, [.lucas 8311 3 [.small 2, .small 3, .small 5, .small 277], .lucas 68923121 3 [.small 2, .small 5, .small 7, .lucas 123077 2 [.small 2, .small 29, .lucas 1061 2 [.small 2, .small 5, .small 53]]]]⟩,
  ⟨8297, 8369, [.lucas 8369 3 [.small 2, .small 523], .lucas 69437591 13 [.small 2, .small 5, .small 19, .lucas 365461 2 [.small 2, .small 3, .small 5, .lucas 6091 7 [.small 2, .small 3, .small 5, .small 7, .small 29]]]]⟩,
  ⟨8311, 8389, [.lucas 8389 6 [.small 2, .small 3, .small 233], .lucas 69720977 3 [.small 2, .small 13, .small 79, .lucas 4243 2 [.small 2, .small 3, .small 7, .small 101]]]⟩,
  ⟨8317, 8443, [.lucas 8443 2 [.small 2, .small 3, .small 7, .small 67], .lucas 70220429 2 [.small 2, .small 19, .lucas 923953 5 [.small 2, .small 3, .lucas 19249 7 [.small 2, .small 3, .small 401]]]]⟩,
  ⟨8329, 8329, [.lucas 8329 7 [.small 2, .small 3, .small 347], .lucas 69372239 19 [.small 2, .small 13, .lucas 2668163 2 [.small 2, .small 7, .lucas 190583 5 [.small 2, .small 7, .lucas 13613 2 [.small 2, .small 41, .small 83]]]]]⟩,
  ⟨8353, 8521, [.lucas 8521 13 [.small 2, .small 3, .small 5, .small 71], .lucas 71175911 7 [.small 2, .small 5, .small 13, .small 109, .lucas 5023 3 [.small 2, .small 3, .small 31]]]⟩,
  ⟨8363, 8387, [.lucas 8387 2 [.small 2, .small 7, .small 599], .lucas 70140479 13 [.small 2, .small 23, .small 83, .lucas 18371 11 [.small 2, .small 5, .small 11, .small 167]]]⟩,
  ⟨8369, 8387, [.lucas 8387 2 [.small 2, .small 7, .small 599], .lucas 70190801 3 [.small 2, .small 5, .small 379, .small 463]]⟩,
  ⟨8377, 8467, [.lucas 8467 2 [.small 2, .small 3, .small 17, .small 83], .lucas 70928057 3 [.small 2, .lucas 8866007 5 [.small 2, .lucas 1229 2 [.small 2, .small 307], .lucas 3607 5 [.small 2, .small 3, .small 601]]]]⟩,
  ⟨8387, 8663, [.lucas 8663 5 [.small 2, .small 61, .small 71], .lucas 72656579 2 [.small 2, .small 353, .lucas 102913 5 [.small 2, .small 3, .small 67]]]⟩,
  ⟨8389, 8467, [.lucas 8467 2 [.small 2, .small 3, .small 17, .small 83], .lucas 71029661 2 [.small 2, .small 5, .small 13, .small 257, .lucas 1063 3 [.small 2, .small 3, .small 59]]]⟩,
  ⟨8419, 8431, [.lucas 8431 3 [.small 2, .small 3, .small 5, .small 281], .lucas 70980587 2 [.small 2, .lucas 35490293 2 [.small 2, .lucas 8872573 2 [.small 2, .small 3, .small 17, .small 23, .small 31, .small 61]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence69 : Evidence 8273 150 15 group69 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group70 : List Row := [
  ⟨8423, 8447, [.lucas 8447 5 [.small 2, .small 41, .small 103], .lucas 71149079 7 [.small 2, .small 7, .small 11, .small 13, .lucas 5077 2 [.small 2, .small 3, .small 47]]]⟩,
  ⟨8429, 8537, [.lucas 8537 3 [.small 2, .small 11, .small 97], .lucas 71958371 2 [.small 2, .small 5, .small 11, .lucas 654167 5 [.small 2, .small 23, .lucas 14221 2 [.small 2, .small 3, .small 5, .small 79]]]]⟩,
  ⟨8431, 8839, [.lucas 8839 3 [.small 2, .small 3, .small 491], .lucas 74521607 5 [.small 2, .lucas 2251 7 [.small 2, .small 3, .small 5], .lucas 16553 3 [.small 2, .lucas 2069 2 [.small 2, .small 11, .small 47]]]]⟩,
  ⟨8443, 8461, [.lucas 8461 6 [.small 2, .small 3, .small 5, .small 47], .lucas 71436221 2 [.small 2, .small 5, .lucas 1873 10 [.small 2, .small 3, .small 13], .lucas 1907 2 [.small 2, .small 953]]]⟩,
  ⟨8447, 8537, [.lucas 8537 3 [.small 2, .small 11, .small 97], .lucas 72112037 2 [.small 2, .small 239, .lucas 75431 19 [.small 2, .small 5, .small 19, .small 397]]]⟩,
  ⟨8461, 8521, [.lucas 8521 13 [.small 2, .small 3, .small 5, .small 71], .lucas 72096179 6 [.small 2, .small 7, .small 11, .lucas 468157 5 [.small 2, .small 3, .small 13, .lucas 3001 14 [.small 2, .small 3, .small 5]]]]⟩,
  ⟨8467, 8839, [.lucas 8839 3 [.small 2, .small 3, .small 491], .lucas 74839811 2 [.small 2, .small 5, .lucas 7483981 19 [.small 2, .small 3, .small 5, .small 7, .small 103, .small 173]]]⟩,
  ⟨8501, 8573, [.lucas 8573 2 [.small 2, .lucas 2143 3 [.small 2, .small 3, .small 7, .small 17]], .lucas 72879071 11 [.small 2, .small 5, .small 11, .lucas 662537 3 [.small 2, .small 7, .lucas 11831 7 [.small 2, .small 5, .small 7, .small 13]]]]⟩,
  ⟨8513, 8513, [.lucas 8513 5 [.small 2, .small 7, .small 19], .lucas 72471167 5 [.small 2, .lucas 36235583 5 [.small 2, .lucas 18117791 17 [.small 2, .small 5, .small 23, .small 37, .lucas 2129 3 [.small 2, .small 7, .small 19]]]]]⟩,
  ⟨8521, 8689, [.lucas 8689 13 [.small 2, .small 3, .small 181], .lucas 74038967 5 [.small 2, .lucas 37019483 2 [.small 2, .lucas 18509741 2 [.small 2, .small 5, .lucas 925487 5 [.small 2, .small 53, .lucas 8731 2 [.small 2, .small 3, .small 5, .small 97]]]]]]⟩,
  ⟨8527, 8527, [.lucas 8527 5 [.small 2, .small 3, .small 7, .small 29], .lucas 72709727 5 [.small 2, .small 1019, .lucas 35677 2 [.small 2, .small 3, .small 991]]]⟩,
  ⟨8537, 8693, [.lucas 8693 2 [.small 2, .small 41, .small 53], .lucas 74212139 7 [.small 2, .small 7, .small 11, .small 13, .small 19, .lucas 1951 3 [.small 2, .small 3, .small 5, .small 13]]]⟩,
  ⟨8539, 8539, [.lucas 8539 2 [.small 2, .small 3, .lucas 1423 3 [.small 2, .small 3, .small 79]], .lucas 72914519 13 [.small 2, .lucas 36457259 2 [.small 2, .small 229, .lucas 79601 3 [.small 2, .small 5, .small 199]]]]⟩,
  ⟨8543, 8681, [.lucas 8681 15 [.small 2, .small 5, .small 7, .small 31], .lucas 74161781 2 [.small 2, .small 5, .small 7, .small 11, .lucas 48157 5 [.small 2, .small 3, .lucas 4013 2 [.small 2, .small 17, .small 59]]]]⟩,
  ⟨8563, 8623, [.lucas 8623 3 [.small 2, .small 3, .small 479], .lucas 73838747 2 [.small 2, .small 139, .lucas 265607 5 [.small 2, .small 11, .lucas 12073 7 [.small 2, .small 3, .small 503]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence70 : Evidence 8423 150 15 group70 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group71 : List Row := [
  ⟨8573, 8681, [.lucas 8681 15 [.small 2, .small 5, .small 7, .small 31], .lucas 74422211 2 [.small 2, .small 5, .small 239, .lucas 31139 2 [.small 2, .lucas 15569 3 [.small 2, .small 7, .small 139]]]]⟩,
  ⟨8581, 8599, [.lucas 8599 3 [.small 2, .small 3, .lucas 1433 3 [.small 2, .small 179]], .lucas 73788017 3 [.small 2, .small 127, .lucas 36313 5 [.small 2, .small 3, .small 17, .small 89]]]⟩,
  ⟨8597, 8609, [.lucas 8609 3 [.small 2, .small 269], .lucas 74011571 2 [.small 2, .small 5, .small 31, .lucas 238747 3 [.small 2, .small 3, .lucas 39791 11 [.small 2, .small 5, .small 23, .small 173]]]]⟩,
  ⟨8599, 8731, [.lucas 8731 2 [.small 2, .small 3, .small 5, .small 97], .lucas 75077867 2 [.small 2, .lucas 37538933 2 [.small 2, .lucas 9384733 2 [.small 2, .small 3, .small 7, .small 167, .small 223]]]]⟩,
  ⟨8609, 8681, [.lucas 8681 15 [.small 2, .small 5, .small 7, .small 31], .lucas 74734727 5 [.small 2, .small 11, .lucas 3397033 7 [.small 2, .small 3, .lucas 15727 3 [.small 2, .small 3, .lucas 2621 2 [.small 2, .small 5, .small 131]]]]]⟩,
  ⟨8623, 8623, [.lucas 8623 3 [.small 2, .small 3, .small 479], .lucas 74356127 5 [.small 2, .small 13, .small 97, .lucas 29483 2 [.small 2, .lucas 14741 2 [.small 2, .small 5, .small 11, .small 67]]]]⟩,
  ⟨8627, 8747, [.lucas 8747 2 [.small 2, .lucas 4373 2 [.small 2, .lucas 1093 5 [.small 2, .small 3, .small 7, .small 13]]], .lucas 75460367 5 [.small 2, .small 337, .lucas 111959 7 [.small 2, .small 7, .small 11, .small 727]]]⟩,
  ⟨8629, 8629, [.lucas 8629 6 [.small 2, .small 3, .small 719], .lucas 74459639 7 [.small 2, .small 11, .lucas 3384529 19 [.small 2, .small 3, .small 7, .lucas 1439 7 [.small 2, .small 719]]]]⟩,
  ⟨8641, 8839, [.lucas 8839 3 [.small 2, .small 3, .small 491], .lucas 76377797 2 [.small 2, .small 11, .small 19, .small 103, .small 887]]⟩,
  ⟨8647, 8689, [.lucas 8689 13 [.small 2, .small 3, .small 181], .lucas 75133781 2 [.small 2, .small 5, .small 29, .small 281, .small 461]]⟩,
  ⟨8663, 8783, [.lucas 8783 5 [.small 2, .lucas 4391 14 [.small 2, .small 5, .small 439]], .lucas 76087127 5 [.small 2, .small 29, .lucas 1311847 11 [.small 2, .small 3, .lucas 218641 14 [.small 2, .small 3, .small 5, .small 911]]]]⟩,
  ⟨8669, 8819, [.lucas 8819 2 [.small 2, .lucas 4409 3 [.small 2, .small 19, .small 29]], .lucas 76451909 2 [.small 2, .small 13, .small 23, .small 97, .small 659]]⟩,
  ⟨8677, 8707, [.lucas 8707 5 [.small 2, .small 3, .lucas 1451 2 [.small 2, .small 5, .small 29]], .lucas 75550637 3 [.small 2, .small 7, .small 293, .lucas 9209 3 [.small 2, .lucas 1151 17 [.small 2, .small 5, .small 23]]]]⟩,
  ⟨8681, 8831, [.lucas 8831 7 [.small 2, .small 5, .small 883], .lucas 76661909 2 [.small 2, .small 17, .lucas 1127381 2 [.small 2, .small 5, .lucas 56369 3 [.small 2, .small 13, .small 271]]]]⟩,
  ⟨8689, 8731, [.lucas 8731 2 [.small 2, .small 3, .small 5, .small 97], .lucas 75863657 3 [.small 2, .small 11, .small 17, .small 19, .small 157]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence71 : Evidence 8573 120 15 group71 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group72 : List Row := [
  ⟨8693, 8831, [.lucas 8831 7 [.small 2, .small 5, .small 883], .lucas 76767881 3 [.small 2, .small 5, .small 7, .lucas 274171 7 [.small 2, .small 3, .small 5, .small 13, .small 19, .small 37]]]⟩,
  ⟨8699, 8831, [.lucas 8831 7 [.small 2, .small 5, .small 883], .lucas 76820867 2 [.small 2, .lucas 38410433 3 [.small 2, .small 71, .small 79, .small 107]]]⟩,
  ⟨8707, 8707, [.lucas 8707 5 [.small 2, .small 3, .lucas 1451 2 [.small 2, .small 5, .small 29]], .lucas 75811847 5 [.small 2, .small 11, .small 47, .small 157, .small 467]]⟩,
  ⟨8713, 8713, [.lucas 8713 5 [.small 2, .small 3, .small 11], .lucas 75916367 5 [.small 2, .small 541, .lucas 70163 2 [.small 2, .lucas 35081 3 [.small 2, .small 5, .small 877]]]]⟩,
  ⟨8719, 8731, [.lucas 8731 2 [.small 2, .small 3, .small 5, .small 97], .lucas 76125587 2 [.small 2, .lucas 1723 3 [.small 2, .small 3, .small 7, .small 41], .lucas 22091 2 [.small 2, .small 5, .small 47]]]⟩,
  ⟨8731, 8731, [.lucas 8731 2 [.small 2, .small 3, .small 5, .small 97], .lucas 76230359 7 [.small 2, .small 61, .lucas 624839 13 [.small 2, .small 151, .lucas 2069 2 [.small 2, .small 11, .small 47]]]]⟩,
  ⟨8737, 8887, [.lucas 8887 3 [.small 2, .small 3, .lucas 1481 3 [.small 2, .small 5, .small 37]], .lucas 77645717 2 [.small 2, .lucas 19411429 2 [.small 2, .small 3, .lucas 1617619 2 [.small 2, .small 3, .small 17, .lucas 15859 2 [.small 2, .small 3, .small 881]]]]]⟩,
  ⟨8741, 8741, [.lucas 8741 2 [.small 2, .small 5, .small 19, .small 23], .lucas 76405079 7 [.small 2, .lucas 1583 5 [.small 2, .small 7, .small 113], .lucas 24133 6 [.small 2, .small 3, .lucas 2011 3 [.small 2, .small 3, .small 5, .small 67]]]]⟩,
  ⟨8747, 8807, [.lucas 8807 5 [.small 2, .small 7, .small 17, .small 37], .lucas 77034827 2 [.small 2, .small 11, .small 61, .small 137, .small 419]]⟩,
  ⟨8753, 8783, [.lucas 8783 5 [.small 2, .lucas 4391 14 [.small 2, .small 5, .small 439]], .lucas 76877597 2 [.small 2, .lucas 2971 10 [.small 2, .small 3, .small 5, .small 11], .lucas 6469 2 [.small 2, .small 3, .small 7, .small 11]]]⟩,
  ⟨8761, 9001, [.lucas 9001 7 [.small 2, .small 3, .small 5], .lucas 78857759 7 [.small 2, .small 7, .small 139, .small 827]]⟩,
  ⟨8779, 8971, [.lucas 8971 2 [.small 2, .small 3, .small 5, .small 13, .small 23], .lucas 78756407 5 [.small 2, .small 19, .lucas 1103 5 [.small 2, .small 19, .small 29], .lucas 1879 6 [.small 2, .small 3, .small 313]]]⟩,
  ⟨8783, 8963, [.lucas 8963 2 [.small 2, .lucas 4481 3 [.small 2, .small 5, .small 7]], .lucas 78722027 2 [.small 2, .small 101, .lucas 389713 15 [.small 2, .small 3, .small 23, .small 353]]]⟩,
  ⟨8803, 8821, [.lucas 8821 2 [.small 2, .small 3, .small 5, .small 7], .lucas 77651261 2 [.small 2, .small 5, .lucas 3882563 5 [.small 2, .small 17, .lucas 114193 11 [.small 2, .small 3, .small 13, .small 61]]]]⟩,
  ⟨8807, 8807, [.lucas 8807 5 [.small 2, .small 7, .small 17, .small 37], .lucas 77563247 5 [.small 2, .small 337, .lucas 115079 17 [.small 2, .small 163, .small 353]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence72 : Evidence 8693 126 15 group72 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group73 : List Row := [
  ⟨8819, 9011, [.lucas 9011 2 [.small 2, .small 5, .small 17, .small 53], .lucas 79468007 5 [.small 2, .small 131, .lucas 303313 5 [.small 2, .small 3, .small 71, .small 89]]]⟩,
  ⟨8821, 8893, [.lucas 8893 5 [.small 2, .small 3, .small 13, .small 19], .lucas 78445151 7 [.small 2, .small 5, .small 7, .lucas 224129 3 [.small 2, .small 17, .small 103]]]⟩,
  ⟨8831, 8861, [.lucas 8861 2 [.small 2, .small 5, .small 443], .lucas 78251489 3 [.small 2, .small 7, .lucas 349337 3 [.small 2, .small 13, .lucas 3359 11 [.small 2, .small 23, .small 73]]]]⟩,
  ⟨8837, 8849, [.lucas 8849 3 [.small 2, .small 7, .small 79], .lucas 78198611 6 [.small 2, .small 5, .small 7, .lucas 159589 2 [.small 2, .small 3, .small 11, .small 13, .small 31]]]⟩,
  ⟨8839, 8887, [.lucas 8887 3 [.small 2, .small 3, .lucas 1481 3 [.small 2, .small 5, .small 37]], .lucas 78552191 7 [.small 2, .small 5, .small 181, .lucas 43399 13 [.small 2, .small 3, .lucas 2411 6 [.small 2, .small 5, .small 241]]]]⟩,
  ⟨8849, 8849, [.lucas 8849 3 [.small 2, .small 7, .small 79], .lucas 78304799 11 [.small 2, .small 11, .small 13, .lucas 21061 7 [.small 2, .small 3, .small 5, .small 13]]]⟩,
  ⟨8861, 9473, [.lucas 9473 3 [.small 2, .small 37], .lucas 83940251 2 [.small 2, .small 5, .small 31, .lucas 10831 7 [.small 2, .small 3, .small 5, .small 19]]]⟩,
  ⟨8863, 8971, [.lucas 8971 2 [.small 2, .small 3, .small 5, .small 13, .small 23], .lucas 79509971 2 [.small 2, .small 5, .lucas 7950997 5 [.small 2, .small 3, .lucas 220861 10 [.small 2, .small 3, .small 5, .small 409]]]]⟩,
  ⟨8867, 8867, [.lucas 8867 2 [.small 2, .small 11, .small 13, .small 31], .lucas 78623687 5 [.small 2, .lucas 39311843 2 [.small 2, .lucas 19655921 3 [.small 2, .small 5, .small 277, .small 887]]]]⟩,
  ⟨8887, 9067, [.lucas 9067 3 [.small 2, .small 3, .lucas 1511 11 [.small 2, .small 5, .small 151]], .lucas 80578427 2 [.small 2, .lucas 40289213 2 [.small 2, .small 31, .small 59, .lucas 5507 2 [.small 2, .lucas 2753 3 [.small 2, .small 43]]]]]⟩,
  ⟨8893, 8971, [.lucas 8971 2 [.small 2, .small 3, .small 5, .small 13, .small 23], .lucas 79779101 2 [.small 2, .small 5, .small 19, .small 199, .small 211]]⟩,
  ⟨8923, 9007, [.lucas 9007 3 [.small 2, .small 3, .small 19, .small 79], .lucas 80369459 2 [.small 2, .small 13, .small 103, .lucas 30011 2 [.small 2, .small 5, .lucas 3001 14 [.small 2, .small 3, .small 5]]]]⟩,
  ⟨8929, 9049, [.lucas 9049 7 [.small 2, .small 3, .small 13, .small 29], .lucas 80798519 7 [.small 2, .small 17, .lucas 1429 6 [.small 2, .small 3, .small 7, .small 17], .lucas 1663 3 [.small 2, .small 3, .small 277]]]⟩,
  ⟨8933, 9293, [.lucas 9293 2 [.small 2, .small 23, .small 101], .lucas 83014367 5 [.small 2, .small 17, .lucas 2441599 3 [.small 2, .small 3, .small 229, .lucas 1777 5 [.small 2, .small 3, .small 37]]]]⟩,
  ⟨8941, 8941, [.lucas 8941 6 [.small 2, .small 3, .small 5, .small 149], .lucas 79941479 7 [.small 2, .lucas 39970739 2 [.small 2, .small 61, .lucas 327629 2 [.small 2, .small 7, .lucas 11701 6 [.small 2, .small 3, .small 5, .small 13]]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence73 : Evidence 8819 132 15 group73 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group74 : List Row := [
  ⟨8951, 8999, [.lucas 8999 7 [.small 2, .small 11, .small 409], .lucas 80550047 5 [.small 2, .small 17, .small 307, .lucas 7717 2 [.small 2, .small 3, .small 643]]]⟩,
  ⟨8963, 9497, [.lucas 9497 3 [.small 2, .lucas 1187 2 [.small 2, .small 593]], .lucas 85121609 3 [.small 2, .small 11, .small 13, .small 37, .lucas 2011 3 [.small 2, .small 3, .small 5, .small 67]]]⟩,
  ⟨8969, 8969, [.lucas 8969 3 [.small 2, .small 19, .small 59], .lucas 80442959 7 [.small 2, .small 37, .small 179, .lucas 6073 10 [.small 2, .small 3, .small 11, .small 23]]]⟩,
  ⟨8971, 9463, [.lucas 9463 3 [.small 2, .small 3, .small 19, .small 83], .lucas 84892571 6 [.small 2, .small 5, .small 7, .small 19, .small 29, .small 31, .small 71]]⟩,
  ⟨8999, 9029, [.lucas 9029 2 [.small 2, .small 37, .small 61], .lucas 81251969 3 [.small 2, .small 7, .small 29, .small 53, .small 59]]⟩,
  ⟨9001, 9109, [.lucas 9109 10 [.small 2, .small 3, .small 11, .small 23], .lucas 81990107 2 [.small 2, .small 11, .lucas 3726823 3 [.small 2, .small 3, .small 11, .lucas 56467 2 [.small 2, .small 3, .lucas 3137 3 [.small 2, .small 7]]]]]⟩,
  ⟨9007, 9013, [.lucas 9013 5 [.small 2, .small 3, .small 751], .lucas 81180089 3 [.small 2, .small 11, .small 73, .lucas 12637 2 [.small 2, .small 3, .small 13]]]⟩,
  ⟨9011, 9173, [.lucas 9173 2 [.small 2, .lucas 2293 2 [.small 2, .small 3, .small 191]], .lucas 82657901 2 [.small 2, .small 5, .small 13, .small 67, .small 73]]⟩,
  ⟨9013, 9043, [.lucas 9043 3 [.small 2, .small 3, .small 11, .small 137], .lucas 81504557 2 [.small 2, .small 7, .small 41, .lucas 70997 2 [.small 2, .lucas 17749 2 [.small 2, .small 3, .small 17, .small 29]]]]⟩,
  ⟨9029, 9281, [.lucas 9281 3 [.small 2, .small 5, .small 29], .lucas 83798147 2 [.small 2, .small 31, .small 647, .lucas 2089 7 [.small 2, .small 3, .small 29]]]⟩,
  ⟨9041, 9059, [.lucas 9059 2 [.small 2, .small 7, .small 647], .lucas 81902417 3 [.small 2, .lucas 5118901 2 [.small 2, .small 3, .small 5, .small 113, .small 151]]]⟩,
  ⟨9043, 9067, [.lucas 9067 3 [.small 2, .small 3, .lucas 1511 11 [.small 2, .small 5, .small 151]], .lucas 81992879 11 [.small 2, .small 11, .small 83, .small 541]]⟩,
  ⟨9049, 9049, [.lucas 9049 7 [.small 2, .small 3, .small 13, .small 29], .lucas 81884399 7 [.small 2, .lucas 1993 5 [.small 2, .small 3, .small 83], .lucas 20543 5 [.small 2, .lucas 10271 7 [.small 2, .small 5, .small 13, .small 79]]]]⟩,
  ⟨9059, 9461, [.lucas 9461 3 [.small 2, .small 5, .small 11, .small 43], .lucas 85707197 2 [.small 2, .small 61, .lucas 351259 3 [.small 2, .small 3, .lucas 58543 6 [.small 2, .small 3, .small 11, .small 887]]]]⟩,
  ⟨9067, 9133, [.lucas 9133 6 [.small 2, .small 3, .small 761], .lucas 82808909 3 [.small 2, .small 7, .small 13, .lucas 227497 10 [.small 2, .small 3, .lucas 9479 7 [.small 2, .small 7, .small 677]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence74 : Evidence 8951 140 15 group74 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group75 : List Row := [
  ⟨9091, 9319, [.lucas 9319 3 [.small 2, .small 3, .lucas 1553 3 [.small 2, .small 97]], .lucas 84719027 2 [.small 2, .small 7, .small 251, .lucas 24109 2 [.small 2, .small 3, .small 7, .small 41]]]⟩,
  ⟨9103, 9151, [.lucas 9151 3 [.small 2, .small 3, .small 5, .small 61], .lucas 83301551 7 [.small 2, .small 5, .small 79, .lucas 21089 3 [.small 2, .small 659]]]⟩,
  ⟨9109, 9109, [.lucas 9109 10 [.small 2, .small 3, .small 11, .small 23], .lucas 82973879 7 [.small 2, .small 13, .lucas 3191303 5 [.small 2, .small 109, .lucas 14639 11 [.small 2, .small 13, .small 563]]]]⟩,
  ⟨9127, 9127, [.lucas 9127 3 [.small 2, .small 3, .small 13], .lucas 83302127 5 [.small 2, .lucas 1429 6 [.small 2, .small 3, .small 7, .small 17], .lucas 29147 2 [.small 2, .small 13, .small 19, .small 59]]]⟩,
  ⟨9133, 9133, [.lucas 9133 6 [.small 2, .small 3, .small 761], .lucas 83411687 5 [.small 2, .lucas 41705843 2 [.small 2, .lucas 20852921 3 [.small 2, .small 5, .small 11, .small 83, .small 571]]]]⟩,
  ⟨9137, 9173, [.lucas 9173 2 [.small 2, .lucas 2293 2 [.small 2, .small 3, .small 191]], .lucas 83813699 2 [.small 2, .lucas 2851 2 [.small 2, .small 3, .small 5, .small 19], .lucas 14699 2 [.small 2, .lucas 7349 2 [.small 2, .small 11, .small 167]]]]⟩,
  ⟨9151, 9181, [.lucas 9181 2 [.small 2, .small 3, .small 5, .small 17], .lucas 84015329 3 [.small 2, .small 613, .lucas 4283 2 [.small 2, .lucas 2141 2 [.small 2, .small 5, .small 107]]]]⟩,
  ⟨9157, 9199, [.lucas 9199 3 [.small 2, .small 3, .small 7, .small 73], .lucas 84235241 3 [.small 2, .small 5, .lucas 2105881 13 [.small 2, .small 3, .small 5, .small 7, .small 23, .small 109]]]⟩,
  ⟨9161, 9209, [.lucas 9209 3 [.small 2, .lucas 1151 17 [.small 2, .small 5, .small 23]], .lucas 84363647 5 [.small 2, .lucas 42181823 5 [.small 2, .small 617, .lucas 34183 3 [.small 2, .small 3, .small 211]]]]⟩,
  ⟨9173, 9371, [.lucas 9371 2 [.small 2, .small 5, .small 937], .lucas 85960181 2 [.small 2, .small 5, .small 19, .small 47, .lucas 4813 2 [.small 2, .small 3, .small 401]]]⟩,
  ⟨9181, 9241, [.lucas 9241 13 [.small 2, .small 3, .small 5, .small 7, .small 11], .lucas 84841619 2 [.small 2, .small 23, .lucas 1844383 3 [.small 2, .small 3, .lucas 307397 3 [.small 2, .small 31, .small 37, .small 67]]]]⟩,
  ⟨9187, 9319, [.lucas 9319 3 [.small 2, .small 3, .lucas 1553 3 [.small 2, .small 97]], .lucas 85613651 2 [.small 2, .small 5, .small 1009, .lucas 1697 3 [.small 2, .small 53]]]⟩,
  ⟨9199, 9349, [.lucas 9349 2 [.small 2, .small 3, .small 19, .small 41], .lucas 86001449 6 [.small 2, .small 13, .small 19, .small 71, .small 613]]⟩,
  ⟨9203, 9221, [.lucas 9221 2 [.small 2, .small 5, .small 461], .lucas 84860861 2 [.small 2, .small 5, .small 7, .small 67, .small 83, .small 109]]⟩,
  ⟨9209, 9281, [.lucas 9281 3 [.small 2, .small 5, .small 29], .lucas 85468727 5 [.small 2, .small 7, .small 19, .lucas 321311 17 [.small 2, .small 5, .small 11, .small 23, .small 127]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence75 : Evidence 9091 130 15 group75 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group76 : List Row := [
  ⟨9221, 9221, [.lucas 9221 2 [.small 2, .small 5, .small 461], .lucas 85026839 7 [.small 2, .small 13, .small 1021, .lucas 3203 2 [.small 2, .lucas 1601 3 [.small 2, .small 5]]]]⟩,
  ⟨9227, 9227, [.lucas 9227 2 [.small 2, .small 7, .small 659], .lucas 85137527 5 [.small 2, .lucas 42568763 2 [.small 2, .lucas 21284381 2 [.small 2, .small 5, .small 13, .small 71, .lucas 1153 5 [.small 2, .small 3]]]]]⟩,
  ⟨9239, 9311, [.lucas 9311 7 [.small 2, .small 5, .small 7, .small 19], .lucas 86024327 5 [.small 2, .small 101, .small 109, .lucas 3907 2 [.small 2, .small 3, .small 7, .small 31]]]⟩,
  ⟨9241, 9283, [.lucas 9283 2 [.small 2, .small 3, .small 7, .small 13, .small 17], .lucas 85784201 3 [.small 2, .small 5, .small 349, .lucas 1229 2 [.small 2, .small 307]]]⟩,
  ⟨9257, 9437, [.lucas 9437 2 [.small 2, .small 7, .small 337], .lucas 87358307 2 [.small 2, .small 7, .small 89, .lucas 70111 6 [.small 2, .small 3, .small 5, .small 19, .small 41]]]⟩,
  ⟨9277, 9343, [.lucas 9343 5 [.small 2, .small 3, .small 173], .lucas 86675009 3 [.small 2, .small 7, .small 31, .small 79]]⟩,
  ⟨9281, 9473, [.lucas 9473 3 [.small 2, .small 37], .lucas 87918911 13 [.small 2, .small 5, .lucas 8791891 3 [.small 2, .small 3, .small 5, .small 17, .lucas 17239 6 [.small 2, .small 3, .small 13, .small 17]]]]⟩,
  ⟨9283, 9391, [.lucas 9391 3 [.small 2, .small 3, .small 5, .small 313], .lucas 87176651 2 [.small 2, .small 5, .small 11, .small 31, .lucas 5113 19 [.small 2, .small 3, .small 71]]]⟩,
  ⟨9293, 9521, [.lucas 9521 3 [.small 2, .small 5, .small 7, .small 17], .lucas 88478651 2 [.small 2, .small 5, .small 13, .small 31, .lucas 4391 14 [.small 2, .small 5, .small 439]]]⟩,
  ⟨9311, 9311, [.lucas 9311 7 [.small 2, .small 5, .small 7, .small 19], .lucas 86694719 11 [.small 2, .small 11, .small 59, .lucas 66791 7 [.small 2, .small 5, .lucas 6679 7 [.small 2, .small 3, .small 7, .small 53]]]]⟩,
  ⟨9319, 9319, [.lucas 9319 3 [.small 2, .small 3, .lucas 1553 3 [.small 2, .small 97]], .lucas 86843759 7 [.small 2, .lucas 43421879 7 [.small 2, .small 19, .small 149, .lucas 7669 2 [.small 2, .small 3, .small 71]]]]⟩,
  ⟨9323, 9437, [.lucas 9437 2 [.small 2, .small 7, .small 337], .lucas 87981149 2 [.small 2, .lucas 21995287 5 [.small 2, .small 3, .lucas 3665881 13 [.small 2, .small 3, .small 5, .small 17, .small 599]]]]⟩,
  ⟨9337, 9397, [.lucas 9397 2 [.small 2, .small 3, .small 29], .lucas 87739787 2 [.small 2, .small 107, .lucas 409999 3 [.small 2, .small 3, .small 23, .lucas 2971 10 [.small 2, .small 3, .small 5, .small 11]]]]⟩,
  ⟨9341, 10151, [.lucas 10151 7 [.small 2, .small 5, .small 7, .small 29], .lucas 94820489 3 [.small 2, .small 7, .small 19, .small 29, .small 439]]⟩,
  ⟨9343, 9601, [.lucas 9601 13 [.small 2, .small 3, .small 5], .lucas 89702141 2 [.small 2, .small 5, .small 11, .small 101, .small 367]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence76 : Evidence 9221 128 15 group76 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group77 : List Row := [
  ⟨9349, 9511, [.lucas 9511 3 [.small 2, .small 3, .small 5, .small 317], .lucas 88918337 3 [.small 2, .small 13, .lucas 8221 2 [.small 2, .small 3, .small 5, .small 137]]]⟩,
  ⟨9371, 9419, [.lucas 9419 2 [.small 2, .small 17, .small 277], .lucas 88265447 5 [.small 2, .lucas 44132723 2 [.small 2, .small 23, .small 29, .lucas 33083 2 [.small 2, .small 7, .small 17, .small 139]]]]⟩,
  ⟨9377, 9623, [.lucas 9623 5 [.small 2, .small 17, .small 283], .lucas 90234869 2 [.small 2, .lucas 1321 13 [.small 2, .small 3, .small 5, .small 11], .lucas 17077 2 [.small 2, .small 3, .lucas 1423 3 [.small 2, .small 3, .small 79]]]]⟩,
  ⟨9391, 9439, [.lucas 9439 22 [.small 2, .small 3, .small 11, .small 13], .lucas 88641647 5 [.small 2, .lucas 1523 2 [.small 2, .small 761], .lucas 29101 2 [.small 2, .small 3, .small 5, .small 97]]]⟩,
  ⟨9397, 9403, [.lucas 9403 3 [.small 2, .small 3, .lucas 1567 3 [.small 2, .small 3, .small 29]], .lucas 88359989 2 [.small 2, .small 827, .lucas 26711 11 [.small 2, .small 5, .lucas 2671 7 [.small 2, .small 3, .small 5, .small 89]]]]⟩,
  ⟨9403, 9403, [.lucas 9403 3 [.small 2, .small 3, .lucas 1567 3 [.small 2, .small 3, .small 29]], .lucas 88416407 5 [.small 2, .small 13, .lucas 261587 2 [.small 2, .small 13, .lucas 10061 3 [.small 2, .small 5, .small 503]]]]⟩,
  ⟨9413, 9677, [.lucas 9677 2 [.small 2, .small 41, .small 59], .lucas 91089599 17 [.small 2, .small 293, .lucas 155443 5 [.small 2, .small 3, .small 7, .lucas 3701 2 [.small 2, .small 5, .small 37]]]]⟩,
  ⟨9419, 9497, [.lucas 9497 3 [.small 2, .lucas 1187 2 [.small 2, .small 593]], .lucas 89452241 3 [.small 2, .small 5, .small 29, .lucas 38557 2 [.small 2, .small 3, .small 7, .small 17]]]⟩,
  ⟨9421, 9433, [.lucas 9433 5 [.small 2, .small 3, .small 131], .lucas 88868291 10 [.small 2, .small 5, .small 7, .lucas 1269547 2 [.small 2, .small 3, .small 457, .small 463]]]⟩,
  ⟨9431, 9491, [.lucas 9491 2 [.small 2, .small 5, .small 13, .small 73], .lucas 89509619 2 [.small 2, .small 11, .lucas 4068619 2 [.small 2, .small 3, .lucas 678103 6 [.small 2, .small 3, .lucas 113017 10 [.small 2, .small 3, .small 17, .small 277]]]]]⟩,
  ⟨9433, 9511, [.lucas 9511 3 [.small 2, .small 3, .small 5, .small 317], .lucas 89717261 2 [.small 2, .small 5, .small 271, .lucas 16553 3 [.small 2, .lucas 2069 2 [.small 2, .small 11, .small 47]]]]⟩,
  ⟨9437, 9437, [.lucas 9437 2 [.small 2, .small 7, .small 337], .lucas 89056967 5 [.small 2, .small 23, .lucas 1936021 2 [.small 2, .small 3, .small 5, .small 41, .small 787]]]⟩,
  ⟨9439, 9697, [.lucas 9697 10 [.small 2, .small 3, .small 101], .lucas 91529981 2 [.small 2, .small 5, .small 31, .lucas 147629 2 [.small 2, .small 13, .small 17, .small 167]]]⟩,
  ⟨9461, 9749, [.lucas 9749 2 [.small 2, .lucas 2437 2 [.small 2, .small 3, .small 7, .small 29]], .lucas 92235287 5 [.small 2, .small 11, .small 13, .lucas 322501 2 [.small 2, .small 3, .small 5, .small 43]]]⟩,
  ⟨9463, 9601, [.lucas 9601 13 [.small 2, .small 3, .small 5], .lucas 90854261 2 [.small 2, .small 5, .small 7, .small 113, .lucas 5743 10 [.small 2, .small 3, .small 11, .small 29]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence77 : Evidence 9349 118 15 group77 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group78 : List Row := [
  ⟨9467, 9539, [.lucas 9539 2 [.small 2, .small 19, .small 251], .lucas 90305711 11 [.small 2, .small 5, .small 11, .small 29, .lucas 28309 2 [.small 2, .small 3, .small 7, .small 337]]]⟩,
  ⟨9473, 9551, [.lucas 9551 11 [.small 2, .small 5, .small 191], .lucas 90476621 2 [.small 2, .small 5, .small 13, .lucas 347987 2 [.small 2, .lucas 173993 3 [.small 2, .small 7, .small 13, .small 239]]]]⟩,
  ⟨9479, 9479, [.lucas 9479 7 [.small 2, .small 7, .small 677], .lucas 89851439 13 [.small 2, .lucas 44925719 11 [.small 2, .small 281, .lucas 79939 3 [.small 2, .small 3, .lucas 4441 21 [.small 2, .small 3, .small 5, .small 37]]]]]⟩,
  ⟨9491, 9491, [.lucas 9491 2 [.small 2, .small 5, .small 13, .small 73], .lucas 90079079 17 [.small 2, .small 263, .lucas 171253 6 [.small 2, .small 3, .small 67, .small 71]]]⟩,
  ⟨9497, 9539, [.lucas 9539 2 [.small 2, .small 19, .small 251], .lucas 90591881 3 [.small 2, .small 5, .lucas 2264797 5 [.small 2, .small 3, .small 53, .lucas 1187 2 [.small 2, .small 593]]]]⟩,
  ⟨9511, 9511, [.lucas 9511 3 [.small 2, .small 3, .small 5, .small 317], .lucas 90459119 7 [.small 2, .small 73, .lucas 619583 5 [.small 2, .small 17, .lucas 18223 3 [.small 2, .small 3, .lucas 3037 2 [.small 2, .small 3, .small 11, .small 23]]]]]⟩,
  ⟨9521, 9521, [.lucas 9521 3 [.small 2, .small 5, .small 7, .small 17], .lucas 90649439 11 [.small 2, .small 11, .lucas 4120429 2 [.small 2, .small 3, .small 13, .small 61, .small 433]]]⟩,
  ⟨9533, 9533, [.lucas 9533 2 [.small 2, .lucas 2383 5 [.small 2, .small 3, .small 397]], .lucas 90878087 5 [.small 2, .small 13, .lucas 1381 2 [.small 2, .small 3, .small 5, .small 23], .lucas 2531 2 [.small 2, .small 5, .small 11, .small 23]]]⟩,
  ⟨9539, 9539, [.lucas 9539 2 [.small 2, .small 19, .small 251], .lucas 90992519 7 [.small 2, .lucas 45496259 2 [.small 2, .small 79, .small 101, .lucas 2851 2 [.small 2, .small 3, .small 5, .small 19]]]]⟩,
  ⟨9547, 9643, [.lucas 9643 2 [.small 2, .small 3, .lucas 1607 5 [.small 2, .small 11, .small 73]], .lucas 92061719 7 [.small 2, .small 7, .small 29, .lucas 226753 5 [.small 2, .small 3, .lucas 1181 7 [.small 2, .small 5, .small 59]]]]⟩,
  ⟨9551, 9629, [.lucas 9629 2 [.small 2, .small 29, .small 83], .lucas 91966577 3 [.small 2, .small 13, .lucas 442147 17 [.small 2, .small 3, .small 59, .lucas 1249 7 [.small 2, .small 3, .small 13]]]]⟩,
  ⟨9587, 9677, [.lucas 9677 2 [.small 2, .small 41, .small 59], .lucas 92773397 2 [.small 2, .small 229, .lucas 101281 14 [.small 2, .small 3, .small 5, .small 211]]]⟩,
  ⟨9601, 9649, [.lucas 9649 7 [.small 2, .small 3, .small 67], .lucas 92640047 5 [.small 2, .lucas 46320023 5 [.small 2, .small 7, .small 23, .small 97, .lucas 1483 2 [.small 2, .small 3, .small 13, .small 19]]]]⟩,
  ⟨9613, 9613, [.lucas 9613 2 [.small 2, .small 3, .small 89], .lucas 92409767 5 [.small 2, .small 71, .small 97, .lucas 6709 2 [.small 2, .small 3, .small 13, .small 43]]]⟩,
  ⟨9619, 9649, [.lucas 9649 7 [.small 2, .small 3, .small 67], .lucas 92813729 3 [.small 2, .small 7, .lucas 414347 2 [.small 2, .small 31, .small 41, .small 163]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence78 : Evidence 9467 156 15 group78 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group79 : List Row := [
  ⟨9623, 9791, [.lucas 9791 11 [.small 2, .small 5, .small 11, .small 89], .lucas 94218791 7 [.small 2, .small 5, .small 643, .lucas 14653 2 [.small 2, .small 3, .small 11, .small 37]]]⟩,
  ⟨9629, 9749, [.lucas 9749 2 [.small 2, .lucas 2437 2 [.small 2, .small 3, .small 7, .small 29]], .lucas 93873119 7 [.small 2, .lucas 46936559 13 [.small 2, .small 17, .small 29, .small 181, .small 263]]]⟩,
  ⟨9631, 9631, [.lucas 9631 3 [.small 2, .small 3, .small 5, .small 107], .lucas 92756159 11 [.small 2, .small 11, .lucas 4216189 2 [.small 2, .small 3, .small 73, .lucas 4813 2 [.small 2, .small 3, .small 401]]]]⟩,
  ⟨9643, 9781, [.lucas 9781 6 [.small 2, .small 3, .small 5, .small 163], .lucas 94318181 3 [.small 2, .small 5, .small 11, .small 37, .lucas 11587 2 [.small 2, .small 3, .lucas 1931 2 [.small 2, .small 5, .small 193]]]]⟩,
  ⟨9649, 9661, [.lucas 9661 2 [.small 2, .small 3, .small 5, .small 7, .small 23], .lucas 93218987 2 [.small 2, .small 7, .small 911, .lucas 7309 6 [.small 2, .small 3, .small 7, .small 29]]]⟩,
  ⟨9661, 9661, [.lucas 9661 2 [.small 2, .small 3, .small 5, .small 7, .small 23], .lucas 93334919 13 [.small 2, .lucas 46667459 2 [.small 2, .small 19, .lucas 1228091 2 [.small 2, .small 5, .small 127, .small 967]]]]⟩,
  ⟨9677, 10133, [.lucas 10133 2 [.small 2, .small 17, .small 149], .lucas 98057039 11 [.small 2, .lucas 49028519 11 [.small 2, .small 7, .small 11, .lucas 45481 13 [.small 2, .small 3, .small 5, .small 379]]]]⟩,
  ⟨9679, 9769, [.lucas 9769 13 [.small 2, .small 3, .small 11, .small 37], .lucas 94554149 2 [.small 2, .small 13, .small 61, .lucas 2293 2 [.small 2, .small 3, .small 191]]]⟩,
  ⟨9689, 9791, [.lucas 9791 11 [.small 2, .small 5, .small 11, .small 89], .lucas 94864997 2 [.small 2, .small 181, .small 283, .small 463]]⟩,
  ⟨9697, 9697, [.lucas 9697 10 [.small 2, .small 3, .small 101], .lucas 94031807 5 [.small 2, .small 11, .lucas 4274173 5 [.small 2, .small 3, .small 7, .lucas 2423 5 [.small 2, .small 7, .small 173]]]]⟩,
  ⟨9719, 9839, [.lucas 9839 7 [.small 2, .lucas 4919 13 [.small 2, .lucas 2459 2 [.small 2, .lucas 1229 2 [.small 2, .small 307]]]], .lucas 95625239 13 [.small 2, .small 17, .small 29, .small 293, .small 331]]⟩,
  ⟨9721, 9721, [.lucas 9721 7 [.small 2, .small 3, .small 5], .lucas 94497839 7 [.small 2, .lucas 47248919 7 [.small 2, .lucas 23624459 2 [.small 2, .small 11, .small 13, .small 17, .small 43, .small 113]]]]⟩,
  ⟨9733, 9871, [.lucas 9871 3 [.small 2, .small 3, .small 5, .small 7, .small 47], .lucas 96074441 3 [.small 2, .small 5, .small 7, .small 11, .lucas 31193 5 [.small 2, .small 7, .small 557]]]⟩,
  ⟨9739, 9769, [.lucas 9769 13 [.small 2, .small 3, .small 11, .small 37], .lucas 95140289 3 [.small 2, .small 89, .lucas 16703 5 [.small 2, .small 7, .lucas 1193 3 [.small 2, .small 149]]]]⟩,
  ⟨9743, 9857, [.lucas 9857 5 [.small 2, .small 7, .small 11], .lucas 96036749 2 [.small 2, .small 29, .lucas 827903 5 [.small 2, .lucas 413951 13 [.small 2, .small 5, .small 17, .small 487]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence79 : Evidence 9623 126 15 group79 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group80 : List Row := [
  ⟨9749, 9791, [.lucas 9791 11 [.small 2, .small 5, .small 11, .small 89], .lucas 95452457 3 [.small 2, .small 11, .small 29, .small 113, .small 331]]⟩,
  ⟨9767, 9929, [.lucas 9929 3 [.small 2, .small 17, .small 73], .lucas 96976541 2 [.small 2, .small 5, .lucas 1301 2 [.small 2, .small 5, .small 13], .lucas 3727 3 [.small 2, .small 3, .small 23]]]⟩,
  ⟨9769, 9817, [.lucas 9817 5 [.small 2, .small 3, .small 409], .lucas 95902271 22 [.small 2, .small 5, .small 17, .small 103, .lucas 5477 2 [.small 2, .small 37]]]⟩,
  ⟨9781, 10069, [.lucas 10069 2 [.small 2, .small 3, .small 839], .lucas 98484887 5 [.small 2, .lucas 49242443 2 [.small 2, .small 73, .lucas 337277 2 [.small 2, .lucas 84319 6 [.small 2, .small 3, .small 13, .small 23, .small 47]]]]]⟩,
  ⟨9787, 9967, [.lucas 9967 3 [.small 2, .small 3, .small 11, .small 151], .lucas 97547027 2 [.small 2, .small 19, .small 89, .lucas 28843 2 [.small 2, .small 3, .small 11, .small 19, .small 23]]]⟩,
  ⟨9791, 9851, [.lucas 9851 2 [.small 2, .small 5, .small 197], .lucas 96451139 2 [.small 2, .small 7, .lucas 6889367 5 [.small 2, .small 11, .lucas 313153 10 [.small 2, .small 3, .small 7, .small 233]]]]⟩,
  ⟨9803, 9851, [.lucas 9851 2 [.small 2, .small 5, .small 197], .lucas 96569351 14 [.small 2, .small 5, .small 17, .small 41, .small 163]]⟩,
  ⟨9811, 9829, [.lucas 9829 10 [.small 2, .small 3, .small 7, .small 13], .lucas 96432317 2 [.small 2, .small 43, .lucas 560653 2 [.small 2, .small 3, .small 19, .lucas 2459 2 [.small 2, .lucas 1229 2 [.small 2, .small 307]]]]]⟩,
  ⟨9817, 9883, [.lucas 9883 2 [.small 2, .small 3, .small 61], .lucas 97021409 3 [.small 2, .small 11, .small 101, .lucas 2729 3 [.small 2, .small 11, .small 31]]]⟩,
  ⟨9829, 9829, [.lucas 9829 10 [.small 2, .small 3, .small 7, .small 13], .lucas 96609239 11 [.small 2, .small 11, .small 61, .small 193, .small 373]]⟩,
  ⟨9833, 10067, [.lucas 10067 2 [.small 2, .small 7, .small 719], .lucas 98988809 3 [.small 2, .small 223, .lucas 55487 5 [.small 2, .lucas 27743 5 [.small 2, .small 11, .small 13, .small 97]]]]⟩,
  ⟨9839, 9857, [.lucas 9857 5 [.small 2, .small 7, .small 11], .lucas 96983021 2 [.small 2, .small 5, .small 59, .lucas 82189 10 [.small 2, .small 3, .small 761]]]⟩,
  ⟨9851, 9923, [.lucas 9923 2 [.small 2, .small 11, .small 41], .lucas 97751471 11 [.small 2, .small 5, .small 43, .small 281, .small 809]]⟩,
  ⟨9857, 9923, [.lucas 9923 2 [.small 2, .small 11, .small 41], .lucas 97811009 3 [.small 2, .small 919, .lucas 1663 3 [.small 2, .small 3, .small 277]]]⟩,
  ⟨9859, 9931, [.lucas 9931 10 [.small 2, .small 3, .small 5, .small 331], .lucas 97909727 5 [.small 2, .small 773, .lucas 63331 2 [.small 2, .small 3, .small 5, .lucas 2111 7 [.small 2, .small 5, .small 211]]]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence80 : Evidence 9749 122 15 group80 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

def group81 : List Row := [
  ⟨9871, 9883, [.lucas 9883 2 [.small 2, .small 3, .small 61], .lucas 97555091 2 [.small 2, .small 5, .small 157, .lucas 62137 7 [.small 2, .small 3, .small 863]]]⟩,
  ⟨9883, 9901, [.lucas 9901 2 [.small 2, .small 3, .small 5, .small 11], .lucas 97851581 2 [.small 2, .small 5, .lucas 4892579 2 [.small 2, .small 317, .lucas 7717 2 [.small 2, .small 3, .small 643]]]]⟩,
  ⟨9887, 10067, [.lucas 10067 2 [.small 2, .small 7, .small 719], .lucas 99532427 2 [.small 2, .small 7, .lucas 145091 2 [.small 2, .small 5, .small 11, .lucas 1319 13 [.small 2, .small 659]]]]⟩,
  ⟨9901, 9949, [.lucas 9949 2 [.small 2, .small 3, .small 829], .lucas 98505047 5 [.small 2, .small 947, .lucas 52009 17 [.small 2, .small 3, .small 11, .small 197]]]⟩,
  ⟨9907, 9907, [.lucas 9907 2 [.small 2, .small 3, .small 13, .small 127], .lucas 98148647 5 [.small 2, .small 73, .lucas 672251 2 [.small 2, .small 5, .lucas 2689 19 [.small 2, .small 3, .small 7]]]]⟩,
  ⟨9923, 10037, [.lucas 10037 2 [.small 2, .small 13, .small 193], .lucas 99597149 2 [.small 2, .small 7, .lucas 3557041 13 [.small 2, .small 3, .small 5, .lucas 14821 2 [.small 2, .small 3, .small 5, .small 13, .small 19]]]]⟩,
  ⟨9929, 10007, [.lucas 10007 5 [.small 2, .lucas 5003 2 [.small 2, .small 41, .small 61]], .lucas 99359501 2 [.small 2, .small 5, .lucas 198719 11 [.small 2, .small 13, .lucas 7643 2 [.small 2, .lucas 3821 3 [.small 2, .small 5, .small 191]]]]]⟩,
  ⟨9931, 9973, [.lucas 9973 11 [.small 2, .small 3, .small 277], .lucas 99041861 2 [.small 2, .small 5, .lucas 4952093 2 [.small 2, .lucas 1238023 3 [.small 2, .small 3, .small 109, .small 631]]]]⟩,
  ⟨9941, 10151, [.lucas 10151 7 [.small 2, .small 5, .small 7, .small 29], .lucas 100911089 3 [.small 2, .lucas 6306943 5 [.small 2, .small 3, .lucas 1051157 2 [.small 2, .small 19, .lucas 13831 6 [.small 2, .small 3, .small 5, .small 461]]]]]⟩,
  ⟨9949, 9949, [.lucas 9949 2 [.small 2, .small 3, .small 829], .lucas 98982599 14 [.small 2, .small 11, .small 13, .small 73, .small 431]]⟩,
  ⟨9967, 10453, [.lucas 10453 5 [.small 2, .small 3, .small 13, .small 67], .lucas 104185049 3 [.small 2, .small 11, .small 31, .small 181, .small 211]]⟩,
  ⟨9973, 10111, [.lucas 10111 12 [.small 2, .small 3, .small 5, .small 337], .lucas 100837001 6 [.small 2, .small 5, .small 11, .small 89, .small 103]]⟩
]

set_option maxRecDepth 8192 in
theorem evidence81 : Evidence 9871 130 12 group81 := by
  constructor
  · decide +kernel
  · simp only [← quickPrime_eq]
    decide +kernel
  · rfl

theorem witness_of_evidence (r : ℕ) (hr : r.Prime) (hr3 : 3 < r) (hrmax : r ≤ 10000)
    {rows : List Row} {n : ℕ} (h : Evidence 5 9996 n rows) :
    ∃ x : ℕ, x ≤ 104185049 ∧ 7 < x ∧ x.Prime ∧ ¬ (x+2).Prime ∧ (x+2).minFac = r ∧
      ∀ y : ℕ, 7 ≤ y → y < x → y.Prime → ¬ (y+2).Prime →
        (y+2).minFac ∣ x+2 → (y+2).minFac = r := by
  have hr5 : 5 ≤ r := by
    by_contra! h
    obtain rfl : r = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) hr
  have hm : r ∈ (List.range' 5 9996).filter (fun x => decide x.Prime) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'.2 ⟨r-5, by omega, by simp only [Nat.one_mul]; omega⟩, by simpa using hr⟩
  rw [h.cover] at hm
  obtain ⟨row, hrowMem, heq⟩ := List.mem_map.mp hm
  subst r
  obtain ⟨hle,hq,hx,hbound⟩ := row_pair row (List.all_eq_true.mp h.checked row hrowMem)
  have h16 : 4*4 ≤ row.p*row.q := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨_, hbound, FajtlowiczWitness.semiprime_witness _ _ _ hr hq hle hx (by omega) (by omega)⟩

def rows10000 : List Row := ((((((group0 ++ group1) ++ (group2 ++ (group3 ++ group4))) ++ ((group5 ++ group6) ++ (group7 ++ (group8 ++ group9)))) ++ (((group10 ++ group11) ++ (group12 ++ (group13 ++ group14))) ++ ((group15 ++ group16) ++ (group17 ++ (group18 ++ group19))))) ++ ((((group20 ++ group21) ++ (group22 ++ (group23 ++ group24))) ++ ((group25 ++ group26) ++ (group27 ++ (group28 ++ group29)))) ++ (((group30 ++ group31) ++ (group32 ++ (group33 ++ group34))) ++ ((group35 ++ (group36 ++ group37)) ++ (group38 ++ (group39 ++ group40)))))) ++ (((((group41 ++ group42) ++ (group43 ++ (group44 ++ group45))) ++ ((group46 ++ group47) ++ (group48 ++ (group49 ++ group50)))) ++ (((group51 ++ group52) ++ (group53 ++ (group54 ++ group55))) ++ ((group56 ++ group57) ++ (group58 ++ (group59 ++ group60))))) ++ ((((group61 ++ group62) ++ (group63 ++ (group64 ++ group65))) ++ ((group66 ++ group67) ++ (group68 ++ (group69 ++ group70)))) ++ (((group71 ++ group72) ++ (group73 ++ (group74 ++ group75))) ++ ((group76 ++ (group77 ++ group78)) ++ (group79 ++ (group80 ++ group81)))))))

theorem checked10000 : Evidence 5 9996 1227 rows10000 :=
  (Evidence.append (Evidence.append (Evidence.append (Evidence.append (Evidence.append (Evidence.append evidence0 evidence1) (Evidence.append evidence2 (Evidence.append evidence3 evidence4))) (Evidence.append (Evidence.append evidence5 evidence6) (Evidence.append evidence7 (Evidence.append evidence8 evidence9)))) (Evidence.append (Evidence.append (Evidence.append evidence10 evidence11) (Evidence.append evidence12 (Evidence.append evidence13 evidence14))) (Evidence.append (Evidence.append evidence15 evidence16) (Evidence.append evidence17 (Evidence.append evidence18 evidence19))))) (Evidence.append (Evidence.append (Evidence.append (Evidence.append evidence20 evidence21) (Evidence.append evidence22 (Evidence.append evidence23 evidence24))) (Evidence.append (Evidence.append evidence25 evidence26) (Evidence.append evidence27 (Evidence.append evidence28 evidence29)))) (Evidence.append (Evidence.append (Evidence.append evidence30 evidence31) (Evidence.append evidence32 (Evidence.append evidence33 evidence34))) (Evidence.append (Evidence.append evidence35 (Evidence.append evidence36 evidence37)) (Evidence.append evidence38 (Evidence.append evidence39 evidence40)))))) (Evidence.append (Evidence.append (Evidence.append (Evidence.append (Evidence.append evidence41 evidence42) (Evidence.append evidence43 (Evidence.append evidence44 evidence45))) (Evidence.append (Evidence.append evidence46 evidence47) (Evidence.append evidence48 (Evidence.append evidence49 evidence50)))) (Evidence.append (Evidence.append (Evidence.append evidence51 evidence52) (Evidence.append evidence53 (Evidence.append evidence54 evidence55))) (Evidence.append (Evidence.append evidence56 evidence57) (Evidence.append evidence58 (Evidence.append evidence59 evidence60))))) (Evidence.append (Evidence.append (Evidence.append (Evidence.append evidence61 evidence62) (Evidence.append evidence63 (Evidence.append evidence64 evidence65))) (Evidence.append (Evidence.append evidence66 evidence67) (Evidence.append evidence68 (Evidence.append evidence69 evidence70)))) (Evidence.append (Evidence.append (Evidence.append evidence71 evidence72) (Evidence.append evidence73 (Evidence.append evidence74 evidence75))) (Evidence.append (Evidence.append evidence76 (Evidence.append evidence77 evidence78)) (Evidence.append evidence79 (Evidence.append evidence80 evidence81)))))))

theorem finite_witnesses (r : ℕ) (hr : r.Prime) (hr3 : 3 < r) (hrmax : r ≤ 10000) :
    ∃ x : ℕ, x ≤ 104185049 ∧ 7 < x ∧ x.Prime ∧ ¬ (x+2).Prime ∧ (x+2).minFac = r ∧
      ∀ y : ℕ, 7 ≤ y → y < x → y.Prime → ¬ (y+2).Prime →
        (y+2).minFac ∣ x+2 → (y+2).minFac = r :=
  witness_of_evidence r hr hr3 hrmax checked10000

end PrimeWitnessCertificate


namespace FajtlowiczOccurrence

open OMA.S_oeis_a185956 OMA.R_oeis_a185956_R1

/-- Finite-prefix version of @perturbedmuffin's reduction R1. Once a witness
is known, only the first x+2 positions in the sequence need be considered. -/
theorem occurs_by (growth : H1) (r x : ℕ) (hr3 : 3 < r) (hx7 : 7 < x)
    (hxp : x.Prime) (hxc : ¬ (x+2).Prime) (hxr : (x+2).minFac = r)
    (hw : ∀ y : ℕ, 7 ≤ y → y < x → y.Prime → ¬ (y+2).Prime →
      (y+2).minFac ∣ x+2 → (y+2).minFac = r) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ x+2 ∧ q n = r := by
  by_contra! hmissing
  have hmiss (k : ℕ) (hk : k ≤ x) : ((st k).1 + 2).minFac ≠ r := by
    intro he
    exact hmissing (k+2) (by omega) (by omega) ((q_next k).trans he)
  have hmono := p_strictMono growth
  have hbelow (k : ℕ) (hk : k ≤ x) : (st k).1 < x := by
    induction k with
    | zero => exact hx7
    | succ k ih =>
      have hprev := ih (by omega)
      have havoid : ∀ s ∈ (st (k+1)).2, ¬ s ∣ x+2 := by
        intro s hs hd
        rcases mem_state hs with rfl | ⟨j,hj,rfl⟩
        · have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hd
          omega
        · obtain ⟨hb,hp,hc,_⟩ := state_invariant growth j
          have hlt := (hmono.monotone (Nat.le_of_lt_succ hj)).trans_lt hprev
          exact hmiss j (by omega) (hw (st j).1 hb hlt hp hc hd)
      have hle : (st (k+1)).1 ≤ x := Nat.sInf_le ⟨hprev,hxp,hxc,havoid⟩
      apply lt_of_le_of_ne hle
      intro heq
      exact hmiss (k+1) hk (heq ▸ hxr)
  have hge (k : ℕ) : k ≤ (st k).1 := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hmono (Nat.lt_succ_self k)))
  exact (not_lt_of_ge (hge x)) (hbelow x le_rfl)

end FajtlowiczOccurrence

-- Dirichlet progression argument and Lean proof by @perturbedmuffin.
-- uses note #598528
-- uses note #598593

theorem FajtlowiczOccurrence.growth : OMA.R_oeis_a185956_R1.H1 := by
  intro p Q h2 hQ
  let m := Q.prod
  have hpos : 0 < m := Nat.pos_of_ne_zero (List.prod_ne_zero fun hz ↦ (hQ 0 hz).ne_zero rfl)
  have heven : 2 ∣ m := List.dvd_prod h2
  have hm : 2 ≤ m := Nat.le_of_dvd hpos heven
  have hm1 : m - 1 + 1 = m := by omega
  have hm2 : m - 1 + 2 = m + 1 := by omega
  have hc1 : (m - 1).Coprime m := by
    conv_rhs => rw [← hm1]
    simp
  have hc2 : (m - 1).Coprime (m + 1) := by
    have ho : Odd (m - 1) := by
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    conv_rhs => rw [← hm2]
    exact Nat.coprime_self_add_right.mpr ho.coprime_two_right
  obtain ⟨x, hx, hpx, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max p (m + 1))
      (q := m * (m + 1)) (a := m - 1) (by positivity) (hc1.mul_right hc2)
  have hshift : x + 2 ≡ m + 1 [MOD m * (m + 1)] := by
    simpa only [hm2] using hmod.add_right 2
  have hcomposite : ¬ (x + 2).Prime := by
    intro hy
    have h : m + 1 ∣ x + 2 := Nat.modEq_zero_iff_dvd.mp
      ((hshift.of_mul_left m).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have hlt : m + 1 < x := lt_of_le_of_lt (le_max_right p (m + 1)) hx
    rcases hy.eq_one_or_self_of_dvd _ h with h | h <;> omega
  refine ⟨x, lt_of_le_of_lt (le_max_left _ _) hx, hpx, hcomposite, ?_⟩
  intro r hr hdiv
  have hone : m + 1 ≡ 1 [MOD m] := by
    have h : m * 1 + 1 ≡ 1 [MOD m] := Nat.ModEq.modulus_mul_add
    simpa only [mul_one] using h
  have hxr := ((hshift.of_mul_right (m + 1)).trans hone).of_dvd (List.dvd_prod hr)
  have hdiv1 : r ∣ 1 := Nat.modEq_zero_iff_dvd.mp
    (hxr.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  exact (hQ r hr).not_dvd_one hdiv1

namespace FajtlowiczOccurrence

open OMA.S_oeis_a185956 OMA.R_oeis_a185956_R1

/-- All 1,229 primes up to 10,000 appear in the Fajtlowicz q-sequence. -/
theorem primes_through_10000 (r : ℕ) (hr : r.Prime) (hrmax : r ≤ 10000) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 104185051 ∧ q n = r := by
  by_cases h2 : r = 2
  · subst r
    exact ⟨1,by decide,by decide,rfl⟩
  by_cases h3 : r = 3
  · subst r
    exact ⟨2,by decide,by decide,(q_next 0).trans (by decide +kernel)⟩
  have hr3 : 3 < r := by have := hr.two_le; omega
  obtain ⟨x,hbound,hx7,hp,hc,hmin,hw⟩ :=
    PrimeWitnessCertificate.finite_witnesses r hr hr3 hrmax
  obtain ⟨n,hn,hle,hq⟩ := occurs_by growth r x hr3 hx7 hp hc hmin hw
  exact ⟨n,hn,by omega,hq⟩

end FajtlowiczOccurrence
#print axioms FajtlowiczOccurrence.primes_through_10000
