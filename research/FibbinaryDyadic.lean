import OMAReductions.R_oeis_a266191_R1

/-!
Every even value in A266191 has its half earlier in the sequence. Odd values are
unbounded, with an explicit upper bound on the first index witnessing a given threshold.
This uses the sequence and reduction by @JensFred (Left to Solve note #595241).
The list-prefix and base-four bit calculations below adapt parts of that reduction.
-/
namespace FibbinaryDyadic
open OMA.S_oeis_a266191

theorem fibbinary_iff_bits (x : ℕ) :
    IsFibbinary x ↔ ∀ i : ℕ, (x.testBit i && x.testBit (i+1)) = false := by
  constructor
  · intro h i
    have H := congrArg (fun z : ℕ => z.testBit i) h
    simpa only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit,Nat.add_comm 1 i] using H
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simpa only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit,Nat.add_comm 1 i] using h i

theorem double_iff (x : ℕ) : IsFibbinary (2*x) ↔ IsFibbinary x := by
  rw [show 2*x=x<<<1 by rw [Nat.shiftLeft_eq,pow_one,Nat.mul_comm],fibbinary_iff_bits,fibbinary_iff_bits]
  constructor
  · intro h i
    simpa [Nat.testBit_shiftLeft] using h (i+1)
  · intro h i
    cases i with
    | zero => simp [Nat.testBit_shiftLeft]
    | succ i => simpa [Nat.testBit_shiftLeft] using h i

theorem half_before_next {L : List ℕ} {k : ℕ} (hk : 0<k)
    (h : OMA.S_oeis_a266191.next L=2*k) : k∈L := by
  let c := L.getLastD 0 * L.dropLast.getLastD 0
  let choices := {v : ℕ | 0<v ∧ v∉L ∧ IsFibbinary (v*c)}
  have hm : sInf choices = 2*k := by simpa only [OMA.S_oeis_a266191.next,choices,c,Nat.mul_assoc] using h
  have nonempty : choices.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,Nat.sInf_empty] at hm
    omega
  have hz := Nat.sInf_mem nonempty
  rw [hm] at hz
  change 0<2*k ∧ 2*k∉L ∧ IsFibbinary (2*k*c) at hz
  rw [Nat.mul_assoc] at hz
  by_contra absent
  have eligible : k∈choices := ⟨hk,absent,(double_iff (k*c)).1 hz.2.2⟩
  have le := Nat.sInf_le eligible
  omega

-- The length and prefix-value proofs follow the project's merged A266191 reduction.
private theorem length_terms (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_append, List.length_singleton, ih]

private theorem prefix_value {i n m : ℕ} (h : n ≤ m) (hi : i < n + 3) :
    (terms m).getD i 0 = (terms n).getD i 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hi' : i < (terms m).length := by rw [length_terms]; omega
    have hi'' : i < (terms m ++ [next (terms m)]).length := by simp; omega
    rw [terms, List.getD_eq_getElem _ 0 hi'', List.getElem_append_left hi',
      ← List.getD_eq_getElem _ 0 hi', ih]


theorem value_at {n i : ℕ} (hi : i < (terms n).length) :
    a (i+1) = (terms n).getD i 0 := by
  simp only [a,Nat.add_sub_cancel]
  rcases le_total i n with h|h
  · exact (prefix_value h (by omega)).symm
  · exact prefix_value h (by rwa [length_terms] at hi)

theorem half_in_prefix (n k : ℕ) (hk : 0<k) (hv : 2*k ∈ terms n) : k ∈ terms n := by
  induction n with
  | zero =>
    simp [terms] at hv ⊢
    omega
  | succ n ih =>
    rw [terms,List.mem_append] at hv ⊢
    rcases hv with old|chosen
    · exact Or.inl (ih old)
    · exact Or.inl (half_before_next hk (List.mem_singleton.mp chosen).symm)

theorem half_occurs {k : ℕ} (hk : 0<k) (h : ∃ j : ℕ, 1 ≤ j ∧ a j = 2*k) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = k := by
  obtain ⟨j,hj,hv⟩ := h
  let m := j-1
  have hi : m < (terms m).length := by rw [length_terms]; omega
  have hval : (terms m)[m] = 2*k := by
    simpa only [a,List.getD_eq_getElem _ 0 hi,m] using hv
  obtain ⟨i,hi',he⟩ := List.mem_iff_getElem.mp (half_in_prefix m k hk (List.mem_of_getElem hval))
  exact ⟨i+1,by omega,by rw [value_at hi',List.getD_eq_getElem _ 0 hi',he]⟩

theorem odd_step_of_even_step : OMA.R_oeis_a266191_R1.H1 → OMA.R_oeis_a266191_R1.H2 := by
  intro evenStep k hk _
  exact half_occurs hk (evenStep (2*k) (by omega) ⟨k,by omega⟩)

-- The even-position bit lemmas are from the project’s merged A266191 reduction.
/-- If the odd bits are zero, multiplying by four and appending a base-four digit
of zero or one keeps them zero. -/
private theorem append_spaced (x d : ℕ) (hd : d ≤ 1)
    (hx : ∀ i : ℕ, x.testBit (2 * i + 1) = false) :
    ∀ i : ℕ, (4 * x + d).testBit (2 * i + 1) = false := by
  intro i
  cases i with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by decide, Nat.testBit_eq_decide_div_mod_eq]
    have h : (4 * x + d) / 2 ^ 1 = 2 * x := by norm_num; omega
    rw [h]
    simp
  | succ i =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, Nat.testBit_add]
    have h : (4 * x + d) / 2 ^ 2 = x := by norm_num; omega
    simpa only [h] using hx i

private theorem fibbinary_of_spaced (x : ℕ)
    (h : ∀ i : ℕ, x.testBit (2 * i + 1) = false) : IsFibbinary x := by
  unfold IsFibbinary
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [Nat.add_comm 1, h]; simp
  · rw [h]; simp

/-- A block of even-position ones, shifted by an even number of places, is fibbinary. -/
private theorem block_fibbinary (d l : ℕ) :
    IsFibbinary ((∑ j ∈ Finset.range d, 4 ^ j) * 4 ^ l) := by
  let r (n : ℕ) := ∑ j ∈ Finset.range n, 4 ^ j
  have hr : ∀ n i : ℕ, (r n).testBit (2 * i + 1) = false := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      have e : r (n + 1) = 4 * r n + 1 := by
        unfold r
        rw [Finset.sum_range_succ']
        simp_rw [pow_zero, pow_succ, ← Finset.sum_mul]
        ring
      rw [e]
      exact append_spaced _ _ (by decide) ih
  apply fibbinary_of_spaced
  change ∀ i, (r d * 4 ^ l).testBit (2 * i + 1) = false
  induction l with
  | zero => simpa using hr d
  | succ l ih =>
    have e : r d * 4 ^ (l + 1) = 4 * (r d * 4 ^ l) + 0 := by rw [pow_succ]; ring
    rw [e]
    exact append_spaced _ _ (by decide) ih


/-- An upper bound for an odd unused candidate when the odd part of the pair product is c. -/
def witnessBound (B c : ℕ) := 4^(3*c*(B*c+1))

theorem witnessBound_mono (B : ℕ) {c d : ℕ} (h : c≤d) : witnessBound B c ≤ witnessBound B d :=
  Nat.pow_le_pow_right (by decide : 0<4) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h)
    (Nat.add_le_add_right (Nat.mul_le_mul_left B h) 1))

theorem bounded_odd_multiplier {c : ℕ} (hc : Odd c) (B : ℕ) :
    ∃ k : ℕ, B<k ∧ Odd k ∧ IsFibbinary (k*c) ∧ k ≤ witnessBound B c := by
  let r (d : ℕ) := ∑ j ∈ Finset.range d, 4 ^ j
  have rep (d : ℕ) : 4^d = 3*r d+1 := by
    induction d with
    | zero => simp [r]
    | succ d ih =>
      rw [show r (d+1)=r d+4^d from Finset.sum_range_succ _ _,pow_succ]
      omega
  have lower (d : ℕ) : d ≤ r d := by
    induction d with
    | zero => omega
    | succ d ih =>
      rw [show r (d+1)=r d+4^d from Finset.sum_range_succ _ _]
      have := Nat.pow_pos (by decide : 0<4) (n:=d)
      omega
  have oddrep (d : ℕ) (hd : 0<d) : Odd (r d) := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have h : r (e+1) = 4*r e+1 := by
      unfold r
      rw [Finset.sum_range_succ']
      simp_rw [pow_succ,←Finset.sum_mul]
      ring
    exact ⟨2*r e,by rw [h]; ring⟩
  let t := (3*c).totient
  let j := B*c+1
  let D := t*j
  have cp : 0<c := by obtain ⟨a,ha⟩:=hc; omega
  have tp : 0<t := Nat.totient_pos.mpr (by omega)
  have dp : B*c<D := by
    dsimp [D,j]
    have := Nat.mul_le_mul_right (B*c+1) (show 1≤t by omega)
    omega
  have cop2 : Nat.Coprime 2 (3*c) := Nat.coprime_two_left.mpr ((by decide : Odd 3).mul hc)
  have cop4 : Nat.Coprime 4 (3*c) := cop2.pow_left 2
  have mod : 4^D ≡ 1 [MOD 3*c] := by
    simpa only [D,t,pow_mul,one_pow] using (Nat.ModEq.pow j (Nat.ModEq.pow_totient cop4))
  rw [rep] at mod
  have div3 : 3*c ∣ 3*r D := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 mod)
  obtain ⟨k,hk⟩ : c ∣ r D := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) div3
  have big := lt_of_lt_of_le dp (lower D)
  have hb : c*B<c*k := by rw [←hk,Nat.mul_comm c B]; exact big
  refine ⟨k,Nat.lt_of_mul_lt_mul_left hb,?_,?_,?_⟩
  · have hh := oddrep D (by omega)
    rw [hk,Nat.odd_mul] at hh
    exact hh.2
  · rw [Nat.mul_comm,←hk]
    simpa only [pow_zero,mul_one] using block_fibbinary D 0


  · have leR : k ≤ r D := by
      rw [hk]
      exact Nat.le_mul_of_pos_left _ cp
    have lePow : r D ≤ 4^D := by have := rep D; omega
    exact leR.trans (lePow.trans (Nat.pow_le_pow_right (by decide : 0<4)
      (Nat.mul_le_mul_right (B*c+1) (Nat.totient_le (3*c)))))

theorem large_odd_multiplier {c : ℕ} (hc : Odd c) (B : ℕ) :
    ∃ k : ℕ, B<k ∧ Odd k ∧ IsFibbinary (k*c) := by
  obtain ⟨k,big,odd,fit,_⟩ := bounded_odd_multiplier hc B
  exact ⟨k,big,odd,fit⟩

theorem strip_twos (n e u : ℕ) (hu : 0<u) (h : 2^e*u ∈ terms n) : u∈terms n := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    apply ih
    apply half_in_prefix n (2^e*u) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)
    simpa only [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem fibbinary_pow_two (x e : ℕ) (h : IsFibbinary x) : IsFibbinary (2^e*x) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (double_iff _).2 ih

theorem lastD_mem {L : List ℕ} (h : L ≠ []) : L.getLastD 0 ∈ L := by
  cases L with
  | nil => contradiction
  | cons a l => exact List.getLast_mem (l:=a::l) (by simp)

theorem odd_value_within (B : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ witnessBound B (B*B+1)+7 ∧ Odd (a i) ∧ B < a i := by
  classical
  let T := witnessBound B (B*B+1)
  let N := T+4
  by_contra absent
  have bound {n k : ℕ} (hn : n≤N) (hm : k∈terms n) (ho : Odd k) : k ≤ B := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    have H : a (i+1)=k := by rw [value_at hi,List.getD_eq_getElem _ 0 hi,he]
    by_contra! h
    rw [length_terms] at hi
    exact absent ⟨i+1,by omega,by change i+1≤T+7; dsimp [N] at hn; omega,H ▸ ho,H ▸ h⟩
  have existsChoice (c : ℕ) : ∃ w : ℕ, Odd c → B<w ∧ Odd w ∧ IsFibbinary (w*c) ∧ w ≤ witnessBound B c := by
    by_cases h : Odd c
    · obtain ⟨w,hw⟩ := bounded_odd_multiplier h B
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun hc => (h hc).elim⟩
  choose w hw using existsChoice
  have bounded_choice (n : ℕ) (hn : n≤N) : ∃ x : ℕ, x≤T ∧ 0<x ∧ x∉terms n ∧
      IsFibbinary (x*(terms n).getLastD 0*(terms n).dropLast.getLastD 0) := by
    let u := (terms n).getLastD 0
    let v := (terms n).dropLast.getLastD 0
    change ∃ x : ℕ, x≤T ∧ 0<x ∧ x∉terms n ∧ IsFibbinary (x*u*v)
    by_cases hz : u*v=0
    · obtain ⟨big,odd,_,cap⟩ := hw 1 (by decide)
      exact ⟨w 1,cap.trans (witnessBound_mono B (by omega : 1≤B*B+1)),by omega,fun hm => (Nat.not_lt_of_ge (bound hn hm odd)) big,
        by simp [Nat.mul_assoc,hz,IsFibbinary]⟩
    have uu : u≠0 := by intro h; simp [h] at hz
    have vv : v≠0 := by intro h; simp [h] at hz
    obtain ⟨i,r,hr,er⟩ := Nat.exists_eq_two_pow_mul_odd uu
    obtain ⟨j,s,hs,es⟩ := Nat.exists_eq_two_pow_mul_odd vv
    have um : u∈terms n := lastD_mem (by intro h; change (terms n).getLastD 0 ≠ 0 at uu; rw [h] at uu; contradiction)
    have vm : v∈terms n := (List.dropLast_subset _) (lastD_mem (by intro h; change (terms n).dropLast.getLastD 0 ≠ 0 at vv; rw [h] at vv; contradiction))
    rw [er] at um
    rw [es] at vm
    have rpos : 0<r := by obtain ⟨k,hk⟩:=hr; omega
    have spos : 0<s := by obtain ⟨k,hk⟩:=hs; omega
    have rb := bound hn (strip_twos n i r rpos um) hr
    have sb := bound hn (strip_twos n j s spos vm) hs
    obtain ⟨big,odd,fib,limit⟩ := hw (r*s) (hr.mul hs)
    have cap : w (r*s) ≤ T := limit.trans (witnessBound_mono B
      ((Nat.mul_le_mul rb sb).trans (Nat.le_succ _)))
    refine ⟨w (r*s),cap,by omega,fun hm => (Nat.not_lt_of_ge (bound hn hm odd)) big,?_⟩
    rw [er,es,show w (r*s)*(2^i*r)*(2^j*s)=2^(i+j)*(w (r*s)*(r*s)) by rw [pow_add]; ring]
    exact fibbinary_pow_two _ _ fib
  have rule (n : ℕ) (hn : n≤N) : OMA.S_oeis_a266191.next (terms n) ≤ T ∧ OMA.S_oeis_a266191.next (terms n) ∉ terms n := by
    obtain ⟨x,xt,xpos,xfree,xfit⟩ := bounded_choice n hn
    let S := {k : ℕ | 0<k ∧ k∉terms n ∧ IsFibbinary (k*(terms n).getLastD 0*(terms n).dropLast.getLastD 0)}
    have mem : x∈S := ⟨xpos,xfree,xfit⟩
    exact ⟨(Nat.sInf_le mem).trans xt,(Nat.sInf_mem ⟨x,mem⟩).2.1⟩
  have short (n : ℕ) (hn : n≤N) : (terms n).Nodup ∧ ∀ x ∈ terms n, x ≤ max T 3 := by
    induction n with
    | zero => refine ⟨by decide,?_⟩; intro x h; simp [terms] at h; omega
    | succ n ih =>
      have hn' : n≤N := by omega
      specialize ih hn'
      rw [terms]
      constructor
      · simp [List.nodup_append,ih.1]
        intro a ha he
        exact (rule n hn').2 (he ▸ ha)
      · intro x hx
        rcases List.mem_append.mp hx with h|h
        · exact ih.2 x h
        · rw [List.mem_singleton.mp h]
          exact (rule n hn').1.trans (le_max_left _ _)
  have incl : (terms N).toFinset ⊆ Finset.range N := by
    intro x hx
    have hh := (short N le_rfl).2 x (List.mem_toFinset.mp hx)
    exact Finset.mem_range.mpr (by dsimp [N]; omega)
  have count := Finset.card_le_card incl
  rw [List.toFinset_card_of_nodup (short N le_rfl).1,length_terms,Finset.card_range] at count
  omega


theorem odd_values_unbounded (B : ℕ) : ∃ i : ℕ, 1 ≤ i ∧ Odd (a i) ∧ B < a i := by
  obtain ⟨i,hi,_,ho,hb⟩ := odd_value_within B
  exact ⟨i,hi,ho,hb⟩

/-- A candidate is eligible at stage t if it satisfies the bit condition, even if it
has already occurred. -/
def Eligible (k t : ℕ) : Prop :=
  IsFibbinary (k * (terms t).getLastD 0 * (terms t).dropLast.getLastD 0)

private theorem mem_later {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) : x ∈ terms n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ n _ ih => exact List.mem_append_left _ ih

/-- If k is eligible at k different stages, it has appeared by the end of those stages. -/
theorem occurs_of_eligible_stages {k N : ℕ} (hk : 0 < k) (s : Finset ℕ)
    (ht : ∀ t ∈ s, t ≤ N ∧ Eligible k t) (hs : k ≤ s.card) : k ∈ terms (N+1) := by
  classical
  by_contra absent
  let f := fun t => OMA.S_oeis_a266191.next (terms t)
  have spent (t : ℕ) : f t ∈ terms (t+1) := by simp [terms,f]
  have choice {t : ℕ} (h : t ∈ s) :
      0 < f t ∧ f t ∉ terms t ∧ f t < k := by
    obtain ⟨le,eligible⟩ := ht t h
    let C := {m : ℕ | 0 < m ∧ m ∉ terms t ∧ Eligible m t}
    have cand : k ∈ C := ⟨hk,fun hm => absent (mem_later (by omega) hm),eligible⟩
    have mem : f t ∈ C := Nat.sInf_mem ⟨k,cand⟩
    have upper : f t ≤ k := Nat.sInf_le cand
    have diff : f t ≠ k := fun he => absent (he ▸ mem_later (Nat.succ_le_succ le) (spent t))
    exact ⟨mem.1,mem.2.1,by omega⟩
  have separate {u v : ℕ} (huv : u < v) (hv : v ∈ s) (eq : f u = f v) : False :=
    (choice hv).2.1 (eq ▸ mem_later huv (spent u))
  have card : s.card ≤ (Finset.Ico 1 k).card := Finset.card_le_card_of_injOn f
    (fun t h => Finset.mem_Ico.mpr ⟨(choice h).1,(choice h).2.2⟩)
    (by
      intro u hu v hv eq
      rcases lt_trichotomy u v with h | h | h
      · exact (separate h hv eq).elim
      · exact h
      · exact (separate h hu eq.symm).elim)
  rw [Nat.card_Ico] at card
  omega

theorem occurs_iff_prefix (k : ℕ) :
    (∃ i : ℕ, 1 ≤ i ∧ a i = k) ↔ ∃ n : ℕ, k ∈ terms n := by
  constructor
  · rintro ⟨i,_,h⟩
    have hi : i-1 < (terms (i-1)).length := by rw [length_terms]; omega
    use i-1
    apply List.mem_of_getElem (i:=i-1)
    simpa only [a,List.getD_eq_getElem _ 0 hi] using h
  · rintro ⟨n,hm⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨i+1,by omega,by rw [value_at hi,List.getD_eq_getElem _ 0 hi,he]⟩

theorem eligible_double (k t : ℕ) : Eligible (2*k) t ↔ Eligible k t := by
  unfold Eligible
  simpa only [Nat.mul_assoc] using double_iff (k*((terms t).getLastD 0*(terms t).dropLast.getLastD 0))

theorem eligible_pow_two (e k t : ℕ) : Eligible (2^e*k) t ↔ Eligible k t := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ',Nat.mul_assoc,eligible_double,ih]

theorem occurs_of_recurs {k : ℕ} (hk : 0 < k) (recurs : ∀ N : ℕ, ∃ t ≥ N, Eligible k t) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = k := by
  classical
  have grow (d : ℕ) : ∃ (s : Finset ℕ) (N : ℕ), d = s.card ∧ ∀ t ∈ s, t ≤ N ∧ Eligible k t := by
    induction d with
    | zero => exact ⟨∅,0,rfl,by simp⟩
    | succ d ih =>
      obtain ⟨s,N,hd,h⟩ := ih
      obtain ⟨t,ht,he⟩ := recurs (N+1)
      have fresh : t ∉ s := fun mem => (by have := (h t mem).1; omega)
      refine ⟨insert t s,t,by rw [Finset.card_insert_of_notMem fresh,hd],?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with eq|mem
      · subst u
        exact ⟨le_rfl,he⟩
      · exact ⟨le_trans (h u mem).1 (by omega),(h u mem).2⟩
  obtain ⟨s,N,card,ok⟩ := grow k
  exact (occurs_iff_prefix k).2 ⟨N+1,occurs_of_eligible_stages hk s ok card.le⟩

private theorem next_eligible {t x : ℕ} (hx : 0 < x) (eq : OMA.S_oeis_a266191.next (terms t) = x) :
    Eligible x t := by
  let C := {m : ℕ | 0 < m ∧ m ∉ terms t ∧ Eligible m t}
  change sInf C = x at eq
  have ne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at eq
    omega
  have m := Nat.sInf_mem ne
  rw [eq] at m
  exact m.2.2

/-- All dyadic multiples of k occur exactly when the two preceding values make k
eligible arbitrarily late in the sequence. -/
theorem dyadic_occurrences_iff {k : ℕ} (hk : 0 < k) :
    (∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^e*k) ↔ (∀ N : ℕ, ∃ t ≥ N, Eligible k t) := by
  constructor
  · intro allP N
    classical
    by_contra no
    push Not at no
    let e := (terms N).sum
    let x := 2^e*k
    have pos : 0 < x := Nat.mul_pos (Nat.pow_pos (by decide)) hk
    have bound : e < x := (show e < 2^e from Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ hk)
    have old : x ∉ terms N := fun h => bound.not_ge (List.le_sum_of_mem h)
    have never (n : ℕ) (hn : N ≤ n) : x ∉ terms n := by
      induction n, hn using Nat.le_induction with
      | base => exact old
      | succ n hn ih =>
        rw [terms,List.mem_append]
        rintro (mem|mem)
        · exact ih mem
        · have eq := (List.mem_singleton.mp mem).symm
          exact no n hn ((eligible_pow_two e k n).1 (next_eligible pos eq))
    obtain ⟨m,hm⟩ := (occurs_iff_prefix x).1 (allP e)
    exact never (max N m) (le_max_left _ _) (mem_later (le_max_right _ _) hm)
  · intro recurs e
    apply occurs_of_recurs (Nat.mul_pos (Nat.pow_pos (by decide)) hk)
    intro N
    obtain ⟨t,ht,he⟩ := recurs N
    exact ⟨t,ht,(eligible_pow_two e k t).2 he⟩

/-- The permutation conjecture is equivalent to recurring bit eligibility for odd
candidates. This condition refers only to the two preceding terms and binary digits. -/
theorem permutation_iff_odd_recurrence :
    (type_of% @OMA.S_oeis_a266191.main) ↔
      ∀ k : ℕ, Odd k → ∀ N : ℕ, ∃ t ≥ N, Eligible k t := by
  constructor
  · intro P k odd
    have hk : 0 < k := by obtain ⟨m,hm⟩ := odd; omega
    exact (dyadic_occurrences_iff hk).1 (fun e => P.2 (2^e*k) (Nat.mul_pos (Nat.pow_pos (by decide)) hk))
  · intro R
    have allValues (v : ℕ) (hv : 0 < v) : ∃ i : ℕ, 1 ≤ i ∧ a i = v := by
      obtain ⟨e,k,hk,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hv)
      have pos : 0 < k := by obtain ⟨m,hm⟩ := hk; omega
      rw [eq]
      exact (dyadic_occurrences_iff pos).2 (R k hk) e
    exact OMA.R_oeis_a266191_R1.main (fun v hv _ => allValues v hv) (fun v hv _ => allValues v hv)

end FibbinaryDyadic
#print axioms FibbinaryDyadic.odd_step_of_even_step

#print axioms FibbinaryDyadic.large_odd_multiplier

#print axioms FibbinaryDyadic.odd_values_unbounded

#print axioms FibbinaryDyadic.odd_value_within

#print axioms FibbinaryDyadic.occurs_of_eligible_stages
#print axioms FibbinaryDyadic.dyadic_occurrences_iff
#print axioms FibbinaryDyadic.permutation_iff_odd_recurrence
