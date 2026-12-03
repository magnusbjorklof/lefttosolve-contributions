import OMAReductions.R_oeis_a356490_R1

/-!
Integer block factorization for the odd orders in OEIS A356490.
The project board described the reversal factorization in @nijv's note #636107.
We use determinant-one integral shears so no division by two is needed.
-/
namespace PrimeToeplitzBlocks
open Matrix
variable {ι υ R : Type*} [Fintype ι] [Fintype υ] [DecidableEq ι] [DecidableEq υ] [CommRing R]

theorem shear_factor (A : Matrix ι ι R) (B : Matrix ι υ R) (C : Matrix υ ι R)
    (D : Matrix υ υ R) (T : Matrix υ ι R) (H : T*(A-B*T)+(C-D*T)=0) :
    (fromBlocks A B C D).det = (A-B*T).det * (T*B+D).det := by
  let L : Matrix (ι ⊕ υ) (ι ⊕ υ) R := fromBlocks 1 0 T 1
  let U : Matrix (ι ⊕ υ) (ι ⊕ υ) R := fromBlocks 1 0 (-T) 1
  have dl : L.det = 1 := by simp [L]
  have du : U.det = 1 := by simp [U]
  have core : L * (fromBlocks A B C D * U) = fromBlocks (A-B*T) B 0 (T*B+D) := by
    simp [L,U,fromBlocks_multiply,sub_eq_add_neg] at H ⊢
    exact H
  have det := congrArg Matrix.det core
  simpa only [det_mul,dl,du,one_mul,mul_one,det_fromBlocks_zero₂₁] using det

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Reflection exchanges the first two index sets and fixes the last one. -/
theorem reversal_factor (A B : Matrix ι ι R) (U : Matrix ι κ R) (V : Matrix κ ι R)
    (D : Matrix κ κ R) :
    (fromBlocks A (fromCols B U) (fromRows B V) (fromBlocks A U V D)).det =
      (A-B).det * (fromBlocks (B+A) (U+U) V D).det := by
  let T : Matrix (ι ⊕ κ) ι R := fromRows 1 0
  have one : fromCols B U * T = B := by simp [T,fromCols_mul_fromRows]
  have van : T*(A-fromCols B U*T)+(fromRows B V-fromBlocks A U V D*T)=0 := by
    rw [one]
    simp [T,fromRows_mul,fromBlocks_mul_fromRows]
    ext i j
    rcases i with i|i
    · change (A i j - B i j) + (B i j - A i j) = 0
      abel
    · change 0 + (V i j - V i j) = 0
      simp
  have sym : T*fromCols B U + fromBlocks A U V D = fromBlocks (B+A) (U+U) V D := by
    simp [T,fromBlocks_add]
  rw [shear_factor A _ _ _ T van,one,sym]

abbrev Idx (k : ℕ) := Fin k ⊕ (Fin k ⊕ Unit)

def coord (k : ℕ) : Idx k → Fin (2*k+1)
  | .inl i => ⟨i.val,by omega⟩
  | .inr (.inl i) => ⟨2*k-i.val,by omega⟩
  | .inr (.inr _) => ⟨k,by omega⟩

def coordEquiv (k : ℕ) : Idx k ≃ Fin (2*k+1) where
  toFun := coord k
  invFun x := if a : x.val < k then .inl ⟨x.val,a⟩ else if b : k < x.val then
    .inr (.inl ⟨2*k-x.val,by omega⟩) else .inr (.inr ())
  left_inv x := by
    rcases x with i | i | u
    · simp [coord,i.isLt]
    · have h₁ : ¬2*k-i.val < k := by omega
      have h₂ : k < 2*k-i.val := by omega
      simp [coord,h₁,h₂]
      apply Fin.ext
      dsimp
      omega
    · cases u; simp [coord]
  right_inv x := by
    dsimp only
    split
    · rfl
    · split
      · apply Fin.ext
        dsimp [coord]
        omega
      · apply Fin.ext
        dsimp [coord]
        omega

open OMA.S_oeis_a356490

noncomputable def primeEntry (d : ℕ) : ℤ := Nat.nth Nat.Prime d
noncomputable def ordinary (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => primeEntry ((i.val : ℤ)-j.val).natAbs
noncomputable def mirror (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => primeEntry (2*k-i.val-j.val)
noncomputable def edge (k : ℕ) : Matrix (Fin k) Unit ℤ :=
  Matrix.of fun i _ => primeEntry (k-i.val)
noncomputable def middle : Matrix Unit Unit ℤ := Matrix.of fun _ _ => 2

theorem reordered (k : ℕ) :
    (M (2*k+1)).submatrix (coord k) (coord k) =
      fromBlocks (ordinary k) (fromCols (mirror k) (edge k))
        (fromRows (mirror k) (edge k).transpose)
        (fromBlocks (ordinary k) (edge k) (edge k).transpose middle) := by
  ext i j
  rcases i with i|i|u <;> rcases j with j|j|v <;>
    simp [Matrix.submatrix_apply,coord,M,fromRows,fromCols,fromBlocks,
      ordinary,mirror,edge,middle,primeEntry,Matrix.transpose_apply] <;>
      first | (congr 2 <;> omega) | (congr 1; rw [← Int.natAbs_neg ((i.val : ℤ)-j.val)]; congr 1 <;> omega)

noncomputable def minusBlock (k : ℕ) := ordinary k - mirror k
noncomputable def plusBlock (k : ℕ) :=
  fromBlocks (mirror k + ordinary k) (edge k + edge k) (edge k).transpose middle

theorem prime_toeplitz_factor (k : ℕ) :
    (M (2*k+1)).det = (minusBlock k).det * (plusBlock k).det := by
  rw [← det_submatrix_equiv_self (coordEquiv k) (M (2*k+1))]
  change ((M (2*k+1)).submatrix (coord k) (coord k)).det = _
  rw [reordered]
  exact reversal_factor _ _ _ _ _

noncomputable def correctedBlock (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  mirror k + ordinary k - edge k * (edge k).transpose

theorem plus_schur (k : ℕ) : (plusBlock k).det = 2 * (correctedBlock k).det := by
  let P := fromBlocks (mirror k + ordinary k) (edge k) (edge k).transpose
    (1 : Matrix Unit Unit ℤ)
  let c : Fin k ⊕ Unit := Sum.inr ()
  have scaled : plusBlock k = P.updateCol c ((2 : ℤ) • fun i => P i c) := by
    ext i j
    rcases j with j|j
    · rw [Matrix.updateCol_ne (show Sum.inl j ≠ c by simp [c])]
      rcases i with i|u <;> rfl
    · cases j
      rw [show (Sum.inr () : Fin k ⊕ Unit) = c from rfl,Matrix.updateCol_self]
      rcases i with i|u
      · simp [c,P,plusBlock,fromBlocks,Pi.smul_apply,two_mul]
      · cases u
        norm_num [c,P,plusBlock,middle,fromBlocks,Matrix.one_apply]
  rw [scaled,Matrix.det_updateCol_smul,Matrix.updateCol_eq_self]
  simp [P,correctedBlock]

/-- At odd order, division by two leaves the product of two integer determinants
of the same size, with a rank-one correction in the symmetric factor. -/
theorem equal_size_factors (k : ℕ) :
    (M (2*k+1)).det = 2 * ((minusBlock k).det * (correctedBlock k).det) := by
  rw [prime_toeplitz_factor,plus_schur]
  ring

theorem abs_two_iff (k : ℕ) : (M (2*k+1)).det.natAbs = 2 ↔
    (minusBlock k).det.natAbs = 1 ∧ (correctedBlock k).det.natAbs = 1 := by
  rw [equal_size_factors,Int.natAbs_mul,Int.natAbs_mul]
  change 2 * (_ * _) = 2 ↔ _
  rw [show (2 : ℕ) * ((minusBlock k).det.natAbs * (correctedBlock k).det.natAbs) = 2 ↔
       (minusBlock k).det.natAbs * (correctedBlock k).det.natAbs = 1 by omega]
  simp

end PrimeToeplitzBlocks
#print axioms PrimeToeplitzBlocks.reversal_factor

#print axioms PrimeToeplitzBlocks.prime_toeplitz_factor

#print axioms PrimeToeplitzBlocks.abs_two_iff
