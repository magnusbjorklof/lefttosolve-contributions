import FibbinaryDyadic

/-!
The project board recorded the period-three pattern for odd parts modulo four in
note #689902. We prove that pattern for all indices, then use repeated products
of adjacent odd parts to prove unbounded occurrence of terms congruent to 3 modulo 4.
This file imports FibbinaryDyadic from the same research directory.
-/
namespace FibbinaryDyadic
open OMA.S_oeis_a266191

def core (x : ℕ) := x.divMaxPow 2

theorem core_decomp (x : ℕ) : 2^(padicValNat 2 x) * core x = x :=
  Nat.pow_padicValNat_mul_divMaxPow 2 x

theorem core_odd {x : ℕ} (hx : x ≠ 0) : Odd (core x) :=
  Nat.not_even_iff_odd.mp (fun he => Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx he.two_dvd)

theorem fibbinary_drop_power (e x : ℕ) (h : IsFibbinary (2^e*x)) : IsFibbinary x := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc] at h
    exact ih ((double_iff _).1 h)

theorem odd_fibbinary_residue {x : ℕ} (ho : Odd x) (h : IsFibbinary x) : x % 4 = 1 := by
  have b := (fibbinary_iff_bits x).1 h 0
  simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.zero_add,pow_one,
    Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not] at b
  obtain ⟨m,hm⟩ := ho
  omega

private theorem len (n : ℕ) : (terms n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem chosen_at (n : ℕ) : a (n+4) = OMA.S_oeis_a266191.next (terms n) := by
  have h : n+3 < (terms (n+1)).length := by rw [len]; omega
  change a ((n+3)+1) = _
  calc
    _ = (terms (n+1)).getD (n+3) 0 := value_at h
    _ = _ := by
      change (terms n ++ [OMA.S_oeis_a266191.next (terms n)]).getD (n+3) 0 = _
      rw [List.getD_append_right _ _ _ _ (by rw [len]),len,Nat.sub_self]
      rfl

theorem prior_pair (n : ℕ) : (terms n).getLastD 0 = a (n+3) ∧
    (terms n).dropLast.getLastD 0 = a (n+2) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simpa [terms,List.dropLast_append_of_ne_nil,chosen_at] using
                   (show OMA.S_oeis_a266191.next (terms n) = a (n+4) ∧ (terms n).getLastD 0 = a (n+3) from
                     ⟨(chosen_at n).symm,ih.1⟩)

theorem choice_spec (n : ℕ) : 0 < a (n+4) ∧ Eligible (a (n+4)) n := by
  let L := terms n
  let c := L.getLastD 0 * L.dropLast.getLastD 0
  obtain ⟨x,big,pos,good⟩ : ∃ x : ℕ, L.sum < x ∧ 0 < x ∧ IsFibbinary (x*c) := by
    by_cases hz : c = 0
    · exact ⟨L.sum+1,by omega,by omega,by simp [hz,IsFibbinary]⟩
    obtain ⟨w,hw,odd,ok⟩ := large_odd_multiplier (core_odd hz) L.sum
    refine ⟨w,hw,by omega,?_⟩
    have H := fibbinary_pow_two _ (padicValNat 2 c) ok
    rwa [show 2^padicValNat 2 c*(w*core c) = w*c by calc
      _ = w*(2^padicValNat 2 c*core c) := by ring
      _ = _ := by rw [core_decomp]] at H
  let C := {m : ℕ | 0 < m ∧ m ∉ L ∧ Eligible m n}
  have cand : x ∈ C := ⟨pos,fun hm => big.not_ge (List.le_sum_of_mem hm),by
    simpa only [Eligible,c,L,Nat.mul_assoc] using good⟩
  have chosen : sInf C ∈ C := Nat.sInf_mem ⟨x,cand⟩
  rw [chosen_at]
  exact ⟨chosen.1,chosen.2.2⟩

theorem a_pos (n : ℕ) : 0 < a (n+1) := by
  rcases n with _|n
  · exact Nat.zero_lt_one
  rcases n with _|n
  · exact (by decide : 0 < 2)
  rcases n with _|n
  · exact (by decide : 0 < 3)
  exact (choice_spec n).1

theorem triple_residue (n : ℕ) :
    (core (a (n+4)) * core (a (n+3)) * core (a (n+2))) % 4 = 1 := by
  have H := (choice_spec n).2
  rw [Eligible,(prior_pair n).1,(prior_pair n).2] at H
  let x := a (n+4)
  let y := a (n+3)
  let z := a (n+2)
  have odd (i : ℕ) : Odd (core (a (i+1))) := core_odd (Nat.ne_of_gt (a_pos i))
  refine odd_fibbinary_residue (((odd (n+3)).mul (odd (n+2))).mul (odd (n+1))) ?_
  apply fibbinary_drop_power (padicValNat 2 x + padicValNat 2 y + padicValNat 2 z)
  change IsFibbinary (_ * (core x * core y * core z))
  rwa [pow_add,pow_add,show 2^padicValNat 2 x * 2^padicValNat 2 y * 2^padicValNat 2 z *
      (core x*core y*core z) = x*y*z by
    calc
      _ = (2^padicValNat 2 x*core x)*(2^padicValNat 2 y*core y)*(2^padicValNat 2 z*core z) := by ring
      _ = _ := by rw [core_decomp,core_decomp,core_decomp]]

/-- Starting at index 2, the odd parts have residues 1,3,3 modulo four. -/
theorem core_residue_cycle (n : ℕ) :
    core (a (n+2)) % 4 = if n%3=0 then 1 else 3 := by
  let r (i : ℕ) := core (a (i+2)) % 4
  have pair (i : ℕ) :
      r i = (if i%3=0 then 1 else 3) ∧ r (i+1) = (if (i+1)%3=0 then 1 else 3) := by
    induction i with
    | zero =>
      have A : core (a 2) % 4 = 1 := by change (2:ℕ).divMaxPow 2 % 4 = 1; rw [Nat.divMaxPow_self (by decide : 2 ≠ 0)]
      have B : core (a 3) % 4 = 3 := by
        change (Nat.maxPowDvdDiv 2 3).2 % 4 = 3
        rw [Nat.maxPowDvdDiv_of_pow_mul_eq (by decide : 3 ≠ 0) (by decide : 2^0*3 = 3) (by decide : ¬2 ∣ 3)]
        decide
      exact ⟨A,B⟩
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      have T : (r (i+2) * r (i+1) * r i) % 4 = 1 := by
        have red (x : ℕ) : Nat.ModEq 4 (x%4) x := by simp [Nat.ModEq]
        exact (((red _).mul (red _)).mul (red _)).trans (show Nat.ModEq 4 _ 1 from triple_residue i)
      rw [ih.1,ih.2] at T
      have bound : r (i+2) < 4 := Nat.mod_lt _ (by decide)
      change r (i+2) = (if (i+2)%3=0 then 1 else 3)
      by_cases h : i % 3 = 0 <;> by_cases j : (i+1)%3 = 0 <;> by_cases l : (i+2)%3 = 0 <;>
        simp only [h,j,l,if_true,if_false] at T ⊢ <;> omega
  exact (pair n).1

def Often (P : ℕ → Prop) : Prop := ∀ N : ℕ, ∃ t ≥ N, P t

theorem often_color {P : ℕ → Prop} (f : ℕ → ℕ) {b : ℕ}
    (h : Often fun t => P t ∧ f t ≤ b) : ∃ c ≤ b, Often fun t => P t ∧ f t = c := by
  induction b with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro N
    obtain ⟨t,ht,hp,le⟩ := h N
    exact ⟨t,ht,hp,by omega⟩
  | succ b ih =>
    by_cases last : Often fun t => P t ∧ f t = b+1
    · exact ⟨b+1,le_rfl,last⟩
    unfold Often at last
    push Not at last
    obtain ⟨M,after⟩ := last
    have low : Often fun t => P t ∧ f t ≤ b := by
      intro N
      obtain ⟨t,ht,hp,le⟩ := h (max M N)
      have ne := after t ((le_max_left _ _).trans ht) hp
      exact ⟨t,(le_max_right _ _).trans ht,hp,by omega⟩
    obtain ⟨c,hc,r⟩ := ih low
    exact ⟨c,by omega,r⟩

noncomputable def pairCore (t : ℕ) := core (a (t+3))*core (a (t+2))

theorem eligible_core_iff (k t : ℕ) : Eligible k t ↔ IsFibbinary (k*pairCore t) := by
  rw [Eligible,(prior_pair t).1,(prior_pair t).2]
  let u := a (t+3)
  let v := a (t+2)
  have eq : k*u*v = 2^(padicValNat 2 u + padicValNat 2 v) * (k*pairCore t) := by
    change k*u*v = 2^_ * (k*(core u*core v))
    rw [pow_add]
    calc
      _ = k * (2^padicValNat 2 u*core u) * (2^padicValNat 2 v*core v) := by rw [core_decomp,core_decomp]
      _ = _ := by ring
  change IsFibbinary (k*u*v) ↔ _
  rw [eq]
  exact ⟨fibbinary_drop_power _ _,fibbinary_pow_two _ _⟩

theorem occurs_on_repeated_pair {k c : ℕ} (hk : k > 0)
    (rr : Often fun t => pairCore t = c) (fit : IsFibbinary (k*c)) :
    ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^e*k := by
  apply (dyadic_occurrences_iff hk).2
  intro N
  obtain ⟨t,ht,eq⟩ := rr N
  exact ⟨t,ht,(eligible_core_iff k t).2 (eq ▸ fit)⟩

theorem core_of_dyadic_odd {w : ℕ} (hw : Odd w) (e : ℕ) : core (2^e*w) = w := by
  obtain ⟨m,hm⟩ := hw
  have pos : 0 < w := by omega
  change (Nat.maxPowDvdDiv 2 (2^e*w)).2 = w
  rw [Nat.maxPowDvdDiv_of_pow_mul_eq (Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide)) pos))
    (rfl : 2^e*w = 2^e*w) (by omega : ¬2 ∣ w)]

theorem odd_core_occurs {i : ℕ} (hi : 1 ≤ i) : ∃ j : ℕ, 1 ≤ j ∧ a j = core (a i) := by
  have pos : a i > 0 := by obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0); exact a_pos m
  have odd := core_odd (Nat.ne_of_gt pos)
  have cp : 0 < core (a i) := by obtain ⟨m,hm⟩ := odd; omega
  obtain ⟨n,mem⟩ := (occurs_iff_prefix (a i)).1 ⟨i,hi,rfl⟩
  apply (occurs_iff_prefix _).2
  exact ⟨n,strip_twos n (padicValNat 2 (a i)) _ cp (by simpa only [core_decomp] using mem)⟩

theorem late_core {w : ℕ} (hw : Odd w) (allP : ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^e*w) :
    Often fun t => core (a (t+2)) = w := by
  intro N
  let e := (terms (N+3)).sum
  have wp : 0 < w := by obtain ⟨m,hm⟩ := hw; omega
  obtain ⟨i,hi,eq⟩ := allP e
  have large : e < 2^e*w := (show e < 2^e from Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ wp)
  have index : N+2 ≤ i := by
    by_contra! h
    have old : a i ∈ terms (N+3) := by
      have j : i-1 < (terms (N+3)).length := by rw [len]; omega
      have H := value_at j
      rw [show i-1+1=i by omega,List.getD_eq_getElem _ 0 j] at H
      exact H ▸ List.getElem_mem j
    rw [eq] at old
    exact large.not_ge (List.le_sum_of_mem old)
  refine ⟨i-2,by omega,?_⟩
  change core (a (i-2+2)) = w
  rw [show i-2+2=i by omega,eq,core_of_dyadic_odd hw]

/-- For every threshold there is an odd term congruent to three modulo four above it. -/
theorem three_mod_four_unbounded (B : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ B < a i ∧ a i % 4 = 3 := by
  classical
  by_contra absent
  have bounded (t : ℕ) (res : core (a (t+2)) % 4 = 3) : core (a (t+2)) ≤ B := by
    obtain ⟨i,hi,eq⟩ := odd_core_occurs (by omega : 1 ≤ t+2)
    by_contra! h
    exact absent ⟨i,hi,eq ▸ h,eq ▸ res⟩
  have start : Often fun t => pairCore t % 4 = 1 ∧ pairCore t ≤ B*B := by
    intro N
    let t := 3*N+1
    have r := core_residue_cycle t
    have s := core_residue_cycle (t+1)
    have rt : t%3 ≠ 0 := by dsimp [t]; omega
    have st : (t+1)%3 ≠ 0 := by dsimp [t]; omega
    rw [if_neg rt] at r
    rw [if_neg st] at s
    exact ⟨t,by dsimp [t]; omega,by rw [pairCore,Nat.mul_mod,s,r],
      Nat.mul_le_mul (bounded (t+1) s) (bounded t r)⟩
  obtain ⟨d,_,seen⟩ := often_color pairCore start
  obtain ⟨t,_,r,eq⟩ := seen 0
  have dr : d%4=1 := eq ▸ r
  have do' : Odd d := by exact ⟨d/2,by omega⟩
  obtain ⟨w,wp,wo,fit⟩ := large_odd_multiplier do' 0
  have wres := odd_fibbinary_residue (wo.mul do') fit
  rw [Nat.mul_mod,dr,Nat.mul_one,Nat.mod_mod] at wres
  have recur : Often fun t => pairCore t = d := fun N => by
    obtain ⟨t,ht,_,eq⟩ := seen N
    exact ⟨t,ht,eq⟩
  have wOften := late_core wo (occurs_on_repeated_pair wp recur fit)
  have again : Often fun t => pairCore t % 4 = 3 ∧ pairCore t ≤ B*w := by
    intro N
    obtain ⟨t,ht,eq⟩ := wOften N
    have phase := core_residue_cycle t
    rw [eq,wres] at phase
    have idx : t%3=0 := by split at phase <;> omega
    have nextRes := core_residue_cycle (t+1)
    rw [if_neg (by omega : (t+1)%3 ≠ 0)] at nextRes
    refine ⟨t,ht,?_,?_⟩
    · rw [pairCore,Nat.mul_mod,eq,wres,nextRes]
    · dsimp [pairCore]
      rw [eq]
      exact Nat.mul_le_mul_right w (bounded (t+1) nextRes)
  obtain ⟨q,_,qSeen⟩ := often_color pairCore again
  obtain ⟨t,_,r,eq⟩ := qSeen 0
  have qr : q%4=3 := eq ▸ r
  have qo : Odd q := ⟨q/2,by omega⟩
  obtain ⟨k,big,ko,good⟩ := large_odd_multiplier qo B
  have kres := odd_fibbinary_residue (ko.mul qo) good
  rw [Nat.mul_mod,qr] at kres
  have kr : k%4=3 := by omega
  have qRecur : Often fun t => pairCore t = q := fun N => by
    obtain ⟨t,ht,_,eq⟩ := qSeen N
    exact ⟨t,ht,eq⟩
  obtain ⟨i,hi,eq⟩ := occurs_on_repeated_pair (by omega : 0<k) qRecur good 0
  simp only [pow_zero,one_mul] at eq
  exact absent ⟨i,hi,eq ▸ big,eq ▸ kr⟩

end FibbinaryDyadic
#print axioms FibbinaryDyadic.triple_residue

#print axioms FibbinaryDyadic.core_residue_cycle

#print axioms FibbinaryDyadic.three_mod_four_unbounded
