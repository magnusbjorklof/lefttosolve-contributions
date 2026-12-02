import OMAStatements.S_opg_multicolour_erdos_hajnal_conjecture

/-!
# Compressing the unused colours

Keep the colours on the forbidden pattern's off-diagonal edges and merge
every other colour into a single extra colour. Copies lift because the map
is one-to-one over every used colour. A set omitting any quotient colour
also omits an original colour by surjectivity.

This formalizes the palette-size reduction in *A note on the multicolour
version of the Erdős–Hajnal conjecture*, Discrete Mathematics 348 (2025),
114437, doi:10.1016/j.disc.2025.114437.
-/

namespace OMA.R_opg_multicolour_erdos_hajnal_conjecture_R2
open OMA.S_opg_multicolour_erdos_hajnal_conjecture Finset

private theorem color_mem {n m : ℕ} (col : Sym2 (Fin n) → Fin m) {a b : Fin n}
    (hne : a ≠ b) : col s(a,b) ∈ colorsOn col univ := by
  apply mem_image.mpr
  exact ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hne⟩, rfl⟩

private theorem recolor {n m q : ℕ} (col : Sym2 (Fin n) → Fin m) (g : Fin m → Fin q)
    (S : Finset (Fin n)) : colorsOn (g ∘ col) S = (colorsOn col S).image g := by
  simp [colorsOn, image_image, Function.comp_def]

private theorem omit_lifts {n m q : ℕ} (col : Sym2 (Fin n) → Fin m)
    (g : Fin m → Fin q) (surj : Function.Surjective g) (hq : 0 < q)
    (S : Finset (Fin n)) (small : (colorsOn (g ∘ col) S).card ≤ q-1) :
    (colorsOn col S).card ≤ m-1 := by
  by_contra! h
  have full : colorsOn col S = univ := eq_univ_of_card _ (by
    have := card_le_univ (colorsOn col S)
    simp only [Fintype.card_fin] at this
    simp only [Fintype.card_fin]
    omega)
  rw [recolor, full, Finset.image_univ_of_surjective surj] at small
  simp at small
  omega

/-- The pattern uses all available colours. -/
def H1 : Prop := ∀ (k m : ℕ) (χ : Sym2 (Fin k) → Fin m), 2 ≤ k → 2 ≤ m → colorsOn χ Finset.univ = Finset.univ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), (n : ℝ) ^ ε ≤ (S.card : ℝ) ∧ (colorsOn col S).card ≤ m - 1)

/-- The pattern omits exactly one colour. -/
def H2 : Prop := ∀ (k m : ℕ) (χ : Sym2 (Fin k) → Fin m), 2 ≤ k → 2 ≤ m →
    (∃ d : Fin m, ∀ c, c ∈ colorsOn χ Finset.univ ↔ c ≠ d) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), (n : ℝ) ^ ε ≤ (S.card : ℝ) ∧ (colorsOn col S).card ≤ m - 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_multicolour_erdos_hajnal_conjecture.main := by
  classical
  intro full spare k m χ hk hm
  let U := colorsOn χ univ
  by_cases all : U = univ
  · exact full k m χ hk hm all
  have unused : ∃ c : Fin m, c ∉ U := by
    by_contra! h
    exact all (by ext c; simp [h c])
  obtain ⟨d,hd⟩ := unused
  have used : U.Nonempty := by
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    exact ⟨χ s(a,b), color_mem χ (by intro h; have := congrArg Fin.val h; simp [a,b] at this)⟩
  let C := Option {c : Fin m // c ∈ U}
  let q := Fintype.card C
  let e : C ≃ Fin q := Fintype.equivFin C
  let g : Fin m → Fin q := fun c => e (if h : c ∈ U then some ⟨c,h⟩ else none)
  have gs (c : Fin m) (hc : c ∈ U) : g c = e (some ⟨c,hc⟩) := by simp [g, hc]
  have gu : g d = e none := by simp [g,hd]
  have surj : Function.Surjective g := by
    intro b
    obtain ⟨w,rfl⟩ := e.surjective b
    cases w with
    | none => exact ⟨d,gu⟩
    | some w => exact ⟨w.val,gs w w.property⟩
  have unique {a b : Fin m} (hb : b ∈ U) (eq : g a = g b) : a = b := by
    by_cases ha : a ∈ U
    · rw [gs a ha, gs b hb] at eq
      exact congrArg Subtype.val (Option.some.inj (e.injective eq))
    · rw [gs b hb, show g a = e none by simp [g,ha]] at eq
      cases e.injective eq
  have hq : 2 ≤ q := by
    have positive := card_pos.mpr used
    simpa [q,C,Fintype.card_option] using (show 2 ≤ U.card+1 by omega)
  have miss : ∀ c, c ∈ colorsOn (g ∘ χ) univ ↔ c ≠ e none := by
    rw [recolor]
    intro c
    constructor
    · intro hc eq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      rw [gs v hv] at eq
      cases e.injective eq
    · intro hc
      obtain ⟨v,rfl⟩ := e.surjective c
      cases v with
      | none => exact (hc rfl).elim
      | some v => exact mem_image.mpr ⟨v.val,v.property,gs v v.property⟩
  obtain ⟨eps, heps, solve⟩ := spare k q (g ∘ χ) hk hq ⟨e none,miss⟩
  refine ⟨eps,heps,?_⟩
  intro n col
  rcases solve n (g ∘ col) with ⟨f,hf,matchEdges⟩ | ⟨S,hS,hcol⟩
  · exact Or.inl ⟨f,hf,fun a b hab => unique (color_mem χ hab) (matchEdges a b hab)⟩
  · exact Or.inr ⟨S,hS,omit_lifts col g surj (by omega) S hcol⟩

end OMA.R_opg_multicolour_erdos_hajnal_conjecture_R2
