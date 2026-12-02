import OMAReductions.R_oeis_a390730_R1

-- uses note #956334
-- Finite certificate by @qihongl.

open Finset OMA.S_oeis_a390730

private def roots : Finset ℕ := {0, 1, 2, 3, 4, 6, 8, 9, 10}

-- For each positive root, exhibit a divisor subset for every required sum.
private theorem roots_mem {r : ℕ} (hr : r ∈ roots) : r ∈ S := by
  by_cases zero : r = 0
  · exact Or.inl (by simp [zero])
  refine Or.inr ⟨by omega, ?_⟩
  have covers : ∀ a ∈ roots, a ≠ 0 → ∀ j : Fin (2 * a + 1),
      ∃ s ∈ (2 * a).divisors.powerset, ∑ d ∈ s, d = j.val := by decide
  intro m hm
  obtain ⟨s, hs, hsum⟩ := covers r hr zero ⟨m, by omega⟩
  exact ⟨s, mem_powerset.mp hs, hsum⟩

private def pairs : Finset ℕ :=
  roots.biUnion fun x => roots.image fun y => x ^ 2 + y ^ 2

private theorem pair_witness {s : ℕ} (hs : s ∈ pairs) :
    ∃ x ∈ S, ∃ y ∈ S, x ^ 2 + y ^ 2 = s := by
  obtain ⟨x, hx, h⟩ := mem_biUnion.mp hs
  obtain ⟨y, hy, eq⟩ := mem_image.mp h
  exact ⟨x, roots_mem hx, y, roots_mem hy, eq⟩

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a390730_R1.H1 := by
  have covers : ∀ j : Fin 201,
      (j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 6 = 2 ∨ j.val % 6 = 4) →
      ∃ a ∈ pairs, ∃ b ∈ pairs, j.val = a + b := by decide
  intro n hn residue
  obtain ⟨a, ha, b, hb, eq⟩ := covers ⟨n, by omega⟩ residue
  obtain ⟨w, hw, x, hx, rfl⟩ := pair_witness ha
  obtain ⟨y, hy, z, hz, rfl⟩ := pair_witness hb
  exact ⟨w, hw, x, hx, y, hy, z, hz, eq.trans (Nat.add_assoc _ _ _).symm⟩
