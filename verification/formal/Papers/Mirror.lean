import Family.IPDirect
import Family.Perspective
/-! Paper II §5. Folding across a hyperplane in a common Hilbert space.
Only the terminal inner product is ordered. No ambient dimension restriction. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

variable {x y z : E}

def bounce (n x : E) := x - (2*⟪x,n⟫/‖n‖^2) • n
def foldTo (n x : E) := if 0 ≤ ⟪x,n⟫ then bounce n x else x

lemma strike (e : ‖x‖=‖y‖) : bounce (x-y) x=y := by
  by_cases h : x = y
  · simp [bounce,h]
  have hn := (norm_pos_iff.mpr (sub_ne_zero.mpr h)).ne'
  have he : 2*⟪x,x-y⟫=‖x-y‖^2 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,e]
    ring
  simp [bounce,he,hn]

lemma reflected (n x : E) : ‖bounce n x‖=‖x‖ := by
  by_cases h : n = 0
  · simp [bounce,h]
  have hn := (norm_pos_iff.mpr h).ne'
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [bounce,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right]
  field_simp
  ring

lemma reflect_diff (n x y : E) : ‖bounce n x-bounce n y‖=‖x-y‖ := by
  rw [← reflected n (x-y)]
  simp only [bounce,inner_sub_left,mul_sub,sub_div,sub_smul]
  congr 1
  abel

lemma closer {n : E} (hx : 0 ≤ ⟪x,n⟫) (hy : ⟪y,n⟫ ≤ 0) :
    ‖bounce n x-y‖ ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,reflected,norm_sub_sq_real,bounce,inner_sub_left,
    real_inner_smul_left,real_inner_comm y n]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*⟪x,n⟫/‖n‖^2 by positivity) hy]

lemma folded (n x y : E) : ‖foldTo n x-foldTo n y‖ ≤ ‖x-y‖ := by
  unfold foldTo
  split_ifs with hx hy hz
  · exact (reflect_diff n x y).le
  · exact closer hx (le_of_not_ge hy)
  · rw [norm_sub_rev,norm_sub_rev x]
    exact closer hz (le_of_not_ge hx)
  · exact le_rfl

lemma folded_at (e : ‖x‖=‖y‖) : foldTo (x-y) x=y := by
  have h : 0 ≤ ⟪x,x-y⟫ := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,e]
    simpa [pow_two,e] using real_inner_le_norm x y
  simp only [foldTo,h,↓reduceIte,strike e]

lemma fixed (e : ⟪z,x⟫ ≤ ⟪z,y⟫) : foldTo (x-y) z=z := by
  rw [foldTo,inner_sub_right]
  split_ifs with h
  · simp [bounce,inner_sub_right,show ⟪z,x⟫-⟪z,y⟫=0 by linarith]
  · rfl

end Interp.Anchor
end PL01.Family
