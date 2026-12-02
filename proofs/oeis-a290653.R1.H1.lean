import OMAReductions.R_oeis_a290653_R1

-- uses note #1008699
/-!
Constructive upper bound for Tutte’s perfect triangular dissection problem.
The 15 signed tiles below are @para1lel’s transcription of the side-39 diagram
in https://www.squaring.net/tri/petts/o15/o15pett.pdf (Left to Solve note
#1008699). The diagram and the enumeration are discussed by Drápal and
Hämäläinen, https://doi.org/10.1016/j.dam.2010.04.012.

In oblique coordinates the three edge directions give three projection intervals.
Integer unit triangles cover the outer triangle, including its boundary. Distinct
tiles have disjoint interiors by a separating projection. Translation preserves
the signed side, recovered from the endpoints of the three projections.
-/

open OMA.S_oeis_a290653 Set
noncomputable section

namespace TriangularLattice

structure Tile where
  a : ℤ
  b : ℤ
  s : ℤ
  deriving DecidableEq

def proj (k : Fin 3) (u : ℝ × ℝ) : ℝ := ![u.1,u.2,u.1+u.2] k

def origin (t : Tile) (k : Fin 3) : ℤ := ![t.a,t.b,t.a+t.b] k
def lo (t : Tile) (k : Fin 3) : ℤ := origin t k + min 0 t.s
def hi (t : Tile) (k : Fin 3) : ℤ := origin t k + max 0 t.s

def region (t : Tile) : Set (ℝ × ℝ) :=
  {u | ∀ k, proj k u ∈ Icc (lo t k : ℝ) (hi t k : ℝ)}

def vertex (t : Tile) : Fin 3 → ℝ × ℝ :=
  ![(t.a,t.b),((t.a:ℝ)+t.s,t.b),(t.a,(t.b:ℝ)+t.s)]

private theorem vertex_mem (t : Tile) (i : Fin 3) : vertex t i ∈ region t := by
  intro k
  fin_cases i <;> fin_cases k <;>
    simp [vertex,proj,lo,hi,origin, Set.mem_Icc, Int.cast_add] <;> constructor <;>
    linarith [min_le_right (0:ℝ) t.s, le_max_right (0:ℝ) t.s]

private theorem convex_region (t : Tile) : Convex ℝ (region t) := by
  intro u hu v hv a b ha hb hab k
  specialize hu k
  specialize hv k
  have eqn : proj k (a • u + b • v) = a * proj k u + b * proj k v := by
    fin_cases k <;> simp [proj] <;> ring
  rw [eqn]
  exact (convex_Icc _ _) hu hv ha hb hab

private theorem combination_mem {t : Tile} (w v : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hs : w+v ≤ 1) :
    ((t.a:ℝ)+w*t.s,(t.b:ℝ)+v*t.s) ∈ convexHull ℝ (range (vertex t)) := by
  let c : Fin 3 → ℝ := ![1-w-v,w,v]
  have hc : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ c i := by
    intro i _; fin_cases i <;> simp [c] <;> linarith
  have hsum : ∑ i, c i = 1 := by simp [Fin.sum_univ_three,c]; ring
  have h := (convex_convexHull ℝ (range (vertex t))).sum_mem hc hsum
    (fun i _ => subset_convexHull ℝ _ (mem_range_self (f := vertex t) i))
  convert h using 1
  ext <;> simp [Fin.sum_univ_three,c,vertex] <;> ring

private theorem hull (t : Tile) (hs : t.s ≠ 0) : region t = convexHull ℝ (range (vertex t)) := by
  apply Subset.antisymm
  · intro u hu
    let w := (u.1-t.a)/(t.s:ℝ)
    let v := (u.2-t.b)/(t.s:ℝ)
    have h0 := hu 0
    have h1 := hu 1
    have h2 := hu 2
    have hn : (t.s:ℝ) ≠ 0 := by exact_mod_cast hs
    have hwv : 0 ≤ w ∧ 0 ≤ v ∧ w+v ≤ 1 := by
      rcases lt_or_gt_of_ne hs with h | h
      · have h' : (t.s:ℝ) < 0 := by exact_mod_cast h
        simp [lo,hi,proj,origin,min_eq_right h.le,max_eq_left h.le] at h0 h1 h2
        dsimp [w,v]
        rw [← add_div, div_le_iff_of_neg h']
        exact ⟨div_nonneg_of_nonpos (by linarith) h'.le,
          div_nonneg_of_nonpos (by linarith) h'.le, by linarith⟩
      · have h' : (0:ℝ) < t.s := by exact_mod_cast h
        simp [lo,hi,proj,origin,min_eq_left h.le,max_eq_right h.le] at h0 h1 h2
        dsimp [w,v]
        rw [← add_div, div_le_iff₀ h']
        exact ⟨div_nonneg (by linarith) h'.le, div_nonneg (by linarith) h'.le, by linarith⟩
    have hm := combination_mem (t:=t) w v hwv.1 hwv.2.1 hwv.2.2
    simpa [w,v, div_mul_cancel₀ _ hn] using hm
  · exact convexHull_min (by rintro _ ⟨i,rfl⟩; exact vertex_mem _ _) (convex_region t)

private theorem open_proj (k : Fin 3) : IsOpenMap (proj k) := by
  fin_cases k
  · exact isOpenMap_fst
  · exact isOpenMap_snd
  · let f := (ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact f.isOpenMap (fun x => ⟨(x,0),by simp [f]⟩)

theorem strict {t : Tile} {u : ℝ×ℝ} (h : u ∈ interior (region t)) (k : Fin 3) :
    (lo t k:ℝ) < proj k u ∧ proj k u < (hi t k:ℝ) := by
  have sub : region t ⊆ proj k ⁻¹' Icc (lo t k:ℝ) (hi t k:ℝ) := fun _ h => h k
  have hh := (open_proj k).interior_preimage_subset_preimage_interior (interior_mono sub h)
  simpa [interior_Icc] using hh



def embedding : (ℝ × ℝ) ≃ₗ[ℝ] Plane where
  toFun p := WithLp.toLp 2 ![p.1+p.2/2,Real.sqrt 3*p.2/2]
  invFun p := (p 0-p 1/Real.sqrt 3, 2*p 1/Real.sqrt 3)
  left_inv p := by
    have h : Real.sqrt 3 ≠ 0 := by positivity
    ext <;> simp <;> field_simp <;> ring
  right_inv p := by
    have h : Real.sqrt 3 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  map_add' u v := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i; fin_cases i <;> simp <;> ring

def chart : (ℝ×ℝ) ≃L[ℝ] Plane := embedding.toContinuousLinearEquiv

theorem chart_dist (a b c d : ℝ) :
    dist (chart (a,b)) (chart (c,d)) =
    Real.sqrt ((a-c)^2 + (a-c)*(b-d) + (b-d)^2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [chart,embedding, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  linear_combination ((b-d)^2/4) * h

private theorem proj_add (k : Fin 3) (u v : ℝ×ℝ) :
    proj k (u+v) = proj k u + proj k v := by
  fin_cases k <;> simp [proj] <;> ring

private theorem extrema (t : Tile) (k : Fin 3) :
    (∃ u ∈ region t, proj k u = lo t k) ∧ (∃ u ∈ region t, proj k u = hi t k) := by
  have p := vertex_mem t 0
  have base : proj k (vertex t 0) = (origin t k:ℝ) := by
    fin_cases k <;> simp [proj,vertex,origin]
  let i : Fin 3 := if k = 1 then 2 else 1
  have delta : proj k (vertex t i) = (origin t k:ℝ) + t.s := by
    fin_cases k <;> simp [proj,vertex,origin,i] <;> ring
  by_cases hs : 0 ≤ t.s
  · exact ⟨⟨_,p,by simpa [lo,min_eq_left hs] using base⟩,
      ⟨_,vertex_mem t i, by simpa [hi,max_eq_right hs] using delta⟩⟩
  · have hs' := le_of_lt (lt_of_not_ge hs)
    exact ⟨⟨_,vertex_mem t i,by simpa [lo,min_eq_right hs'] using delta⟩,
      ⟨_,p, by simpa [hi,max_eq_left hs'] using base⟩⟩

private theorem signed_span (t : Tile) :
    (lo t 0:ℝ)+hi t 0+(lo t 1+hi t 1) - (lo t 2+hi t 2) = t.s := by
  rcases le_total 0 t.s with h | h
  · simp [lo,hi,origin,min_eq_left h,max_eq_right h]; ring
  · simp [lo,hi,origin,min_eq_right h,max_eq_left h]; ring

private theorem same_size {t u : Tile} (v : ℝ×ℝ)
    (h : region u = (fun x => x+v) '' region t) : u.s = t.s := by
  have translate (k : Fin 3) :
      (lo u k:ℝ) = lo t k + proj k v ∧ (hi u k:ℝ) = hi t k + proj k v := by
    obtain ⟨⟨tl,htl,etl⟩,⟨th,hth,eth⟩⟩ := extrema t k
    obtain ⟨⟨ul,hul,eul⟩,⟨uh,huh,euh⟩⟩ := extrema u k
    have translate_mem (x) (hx : x ∈ region t) : x+v ∈ region u := by
      rw [h]; exact mem_image_of_mem _ hx
    have htl' := ((translate_mem tl htl) k).1
    have hth' := ((translate_mem th hth) k).2
    rw [h] at hul huh
    obtain ⟨pl,hpl,rfl⟩ := hul
    obtain ⟨ph,hph,rfl⟩ := huh
    rw [proj_add] at eul euh htl' hth'
    have hpl' := (hpl k).1
    have hph' := (hph k).2
    constructor <;> linarith
  obtain ⟨a,b⟩ := translate 0
  obtain ⟨c,d⟩ := translate 1
  obtain ⟨e,f⟩ := translate 2
  have vadd : proj 2 v = proj 0 v + proj 1 v := rfl
  have eql : (u.s:ℝ) = t.s := by linarith [signed_span t,signed_span u]
  exact_mod_cast eql
/-- Signed coordinates from the order-15 diagram, transcribed by @para1lel. -/
private def tiles : Fin 15 → Tile := ![
  ⟨20,12,-12⟩, ⟨0,20,8⟩, ⟨11,19,9⟩, ⟨20,0,19⟩, ⟨11,17,2⟩,
  ⟨13,17,-5⟩, ⟨8,17,3⟩, ⟨0,0,20⟩, ⟨8,20,-8⟩, ⟨20,19,-7⟩, ⟨11,28,-11⟩,
  ⟨13,19,-2⟩, ⟨8,12,5⟩, ⟨0,28,11⟩, ⟨13,12,7⟩]

private def outer : Tile := ⟨0,0,39⟩

private def nested (s t : Tile) : Prop :=
  ∀ k : Fin 3, lo t k ≤ lo s k ∧ hi s k ≤ hi t k
private instance (s t : Tile) : Decidable (nested s t) := by unfold nested; infer_instance

private theorem subset_of_nested {s t : Tile} (hn : nested s t) : region s ⊆ region t := by
  intro u hu k
  obtain ⟨h0,h1⟩ := hu k
  exact ⟨(by exact_mod_cast (hn k).1 : (lo t k:ℝ) ≤ lo s k).trans h0,
    h1.trans (by exact_mod_cast (hn k).2)⟩

private def cell (i j : ℕ) (upper : Bool) : Tile :=
  if upper then ⟨(i:ℤ)+1,(j:ℤ)+1,-1⟩ else ⟨i,j,1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem cell_certificate : ∀ i j : Fin 39, ∀ b : Bool,
    i.val+j.val+(if b then 2 else 1) ≤ 39 →
    ∃ k : Fin 15, nested (cell i j b) (tiles k) := by decide +kernel

private theorem unit_interval (x : ℝ) (M : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ M+1) :
    ∃ i : ℕ, i ≤ M ∧ (i:ℝ) ≤ x ∧ x ≤ i+1 := by
  by_cases h : ⌊x⌋₊ ≤ M
  · exact ⟨_,h,Nat.floor_le h0,(Nat.lt_floor_add_one _).le⟩
  · exact ⟨M,le_rfl, (by exact_mod_cast (show M ≤ ⌊x⌋₊ by omega) : (M:ℝ) ≤ ⌊x⌋₊).trans
      (Nat.floor_le h0),h1⟩

private theorem covers : (⋃ k, region (tiles k)) = region outer := by
  apply Subset.antisymm
  · have hh : ∀ i, nested (tiles i) outer := by decide +kernel
    exact iUnion_subset fun i => subset_of_nested (hh i)
  · intro u hu
    have hu0 := hu 0
    have hu1 := hu 1
    have hu2 := (hu 2).2
    change u.1 + u.2 ≤ ((0+0+max 0 39:ℤ):ℝ) at hu2
    norm_num [outer,proj,lo,hi,origin] at hu0 hu1
    norm_num at hu2
    obtain ⟨i,hi0,hix,hxi⟩ := unit_interval u.1 38 hu0.1 (by norm_num; exact hu0.2)
    have cut : ((38-i:ℕ):ℝ) = 38-(i:ℝ) := by rw [Nat.cast_sub hi0]; norm_num
    obtain ⟨j,hj0,hjy,hyj⟩ := unit_interval u.2 (38-i) hu1.1 (by rw [cut]; linarith)
    let fi : Fin 39 := ⟨i,by omega⟩
    let fj : Fin 39 := ⟨j,by omega⟩
    by_cases h : u.1+u.2 ≤ (i:ℝ)+j+1
    · obtain ⟨k,hk⟩ := cell_certificate fi fj false (by dsimp [fi,fj]; omega)
      apply mem_iUnion.mpr
      refine ⟨k,subset_of_nested hk ?_⟩
      intro c
      fin_cases c <;> norm_num [fi,fj,cell,lo,hi,origin,proj] <;> constructor <;> linarith
    · have hlt : ((i:ℝ)+j+1) < 39 := lt_of_lt_of_le (lt_of_not_ge h) hu2
      have hN : i+j+1 < 39 := by exact_mod_cast hlt
      obtain ⟨k,hk⟩ := cell_certificate fi fj true (by dsimp [fi,fj]; omega)
      apply mem_iUnion.mpr
      refine ⟨k,subset_of_nested hk ?_⟩
      intro c
      fin_cases c <;> norm_num [fi,fj,cell,lo,hi,origin,proj] <;> constructor <;> linarith

private theorem separated (i j : Fin 15) (hn : i ≠ j) :
    Disjoint (interior (region (tiles i))) (interior (region (tiles j))) := by
  have hc : ∀ i j : Fin 15, i ≠ j → ∃ k : Fin 3,
      hi (tiles i) k ≤ lo (tiles j) k ∨ hi (tiles j) k ≤ lo (tiles i) k := by decide +kernel
  obtain ⟨k,hk⟩ := hc i j hn
  rw [Set.disjoint_left]
  intro u h1 h2
  obtain ⟨h1a,h1b⟩ := strict h1 k
  obtain ⟨h2a,h2b⟩ := strict h2 k
  rcases hk with h | h
  · exact (not_lt_of_ge (by exact_mod_cast h : (hi (tiles i) k:ℝ) ≤ lo (tiles j) k)) (h2a.trans h1b)
  · exact (not_lt_of_ge (by exact_mod_cast h : (hi (tiles j) k:ℝ) ≤ lo (tiles i) k)) (h1a.trans h2b)
private theorem equilateral (t : Tile) (hs : t.s ≠ 0) :
    IsEquilateralTriangle |(t.s:ℝ)| (chart '' region t) := by
  refine ⟨abs_pos.mpr (by exact_mod_cast hs),chart (vertex t 0),chart (vertex t 1),
    chart (vertex t 2),?_,?_,?_,?_⟩
  · change dist (chart ((t.a:ℝ),t.b)) (chart ((t.a:ℝ)+t.s,t.b)) = _
    rw [chart_dist,← Real.sqrt_sq_eq_abs]; congr 1; ring
  · change dist (chart ((t.a:ℝ)+t.s,t.b)) (chart ((t.a:ℝ),(t.b:ℝ)+t.s)) = _
    rw [chart_dist,← Real.sqrt_sq_eq_abs]; congr 1; ring
  · change dist (chart ((t.a:ℝ),(t.b:ℝ)+t.s)) (chart ((t.a:ℝ),t.b)) = _
    rw [chart_dist,← Real.sqrt_sq_eq_abs]; congr 1; ring
  · rw [hull t hs]
    change embedding.toLinearMap '' convexHull ℝ (range (vertex t)) = _
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    congr 1
    ext x; simp [Fin.exists_fin_succ,Function.comp_def,eq_comm,chart]

theorem fifteen : HasPerfectDissection 15 := by
  refine ⟨39,chart '' region outer,fun i => (tiles i).s.natAbs,fun i => chart '' region (tiles i),
    ?_,?_,?_,?_,?_⟩
  · simpa [outer] using equilateral outer (by decide)
  · intro i
    have nz : ∀ i : Fin 15, (tiles i).s ≠ 0 := by decide
    simpa [Nat.cast_natAbs] using equilateral (tiles i) (nz i)
  · rw [← Set.image_iUnion,covers]
  · intro i j h
    change Disjoint (interior (chart.toHomeomorph '' region (tiles i)))
      (interior (chart.toHomeomorph '' region (tiles j)))
    rw [← chart.toHomeomorph.image_interior,← chart.toHomeomorph.image_interior]
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have := chart.toHomeomorph.injective hyx
    subst y
    exact Set.disjoint_left.mp (separated i j h) hx hy
  · intro i j hij v he
    change chart '' region (tiles j) = (fun x => x+v) '' (chart '' region (tiles i)) at he
    have reg : region (tiles j) = (fun x => x+chart.symm v) '' region (tiles i) := by
      ext x
      constructor
      · intro hx
        have hmem : chart x ∈ chart '' region (tiles j) := mem_image_of_mem _ hx
        rw [he] at hmem
        obtain ⟨_,⟨y,hy,rfl⟩,eqy⟩ := hmem
        exact ⟨y,hy,chart.injective (by simpa using eqy)⟩
      · rintro ⟨y,hy,rfl⟩
        have hmem : chart y + v ∈ chart '' region (tiles j) := by
          rw [he]
          exact ⟨chart y,mem_image_of_mem _ hy,rfl⟩
        obtain ⟨z,hz,eqz⟩ := hmem
        have heq : z = y + chart.symm v := chart.injective (by simpa using eqz)
        change y + chart.symm v ∈ region (tiles j)
        rw [← heq]
        exact hz
    have unique : ∀ i j : Fin 15, (tiles i).s = (tiles j).s → i = j := by decide
    exact hij (unique i j (same_size _ reg).symm)

end TriangularLattice

theorem OMA.solution : OMA.R_oeis_a290653_R1.H1 := TriangularLattice.fifteen
