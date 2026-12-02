import OMAStatements.S_oeis_a290653

/-! The construction is an explicit side-39 dissection. The lower bound in
Drápal and Hämäläinen's enumeration must cover all configurations allowed by
the Euclidean predicate, including dissections with vertices where six faces meet. -/

namespace OMA.R_oeis_a290653_R1

open OMA.S_oeis_a290653

/-- Construct the fifteen closed Euclidean triangles. -/
def H1 : Prop := HasPerfectDissection 15

/-- Exclude every smaller nontrivial Euclidean dissection. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n < 15 → ¬HasPerfectDissection n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290653.main := by
  intro witness minimal
  refine ⟨⟨by decide,witness⟩,?_⟩
  intro n hn
  by_contra! h
  exact minimal n hn.1 h hn.2

end OMA.R_oeis_a290653_R1
