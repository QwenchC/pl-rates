import Papers.SlateAction
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

lemma Jet.sum_ok {W : ℕ → Jet} (h : (A.sum W n).ok=true) :
    ∀ i< n,(W i).ok=true := by
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    simp only [Grid.sum,Grid.add,Bool.and_eq_true] at h
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
    · exact h.1.1.2
    exact ih h.1.1.1 i hl

def inst (S : A.Small) (hz : ‖z‖≤1) {u : State A} (hu : ‖u‖≤1)
    (s : ℝ) (v : Point A) : Visit A :=
  ⟨S,0,fun _ => z,fun _ => u,s,v,hz,hu,differentiableAt_const _,differentiableAt_const _⟩
namespace Patch.Tested
variable {D : Patch A} {F : System} (H : D.Tested F)
include H

lemma eq_ok (i : Fin A.n) : (D.runEq F i.val).ok=true := by
  have h := H.all i
  simp only [Patch.checkRow,Grid.sub,Bool.and_eq_true] at h
  have e := Jet.sum_ok h.1.1.2 i.val i.isLt
  simp only [Grid.mul,Bool.and_eq_true] at e
  exact e.1.1.2
lemma row_bound (hz : ‖z‖≤1) {u : State A} (hu : ‖u‖≤1) (i : Fin A.n) :
    ‖D.scaled F z u i‖≤D.r/8 := by
  let V := inst H.size hz hu 0 0
  have he : (A.unit:ℝ)*‖D.scaled F z u i‖≤A.total (D.checkRow F i.val) :=
    ((V.scaled D F i (H.all i)).1.bound V.atPoint.dom)
  have hl : 8*(A.total (D.checkRow F i.val):ℝ)≤D.delta :=
    by exact_mod_cast (H.small i.val i.isLt).2
  rw [Patch.r,Grid.real,div_div,le_div_iff₀ (mul_pos A.up_real (by norm_num))]
  linarith
lemma tube : Tube (D.improve F) := by
  constructor
  · intro z hz u hu
    have hp := H.radius_pos
    rw [improve,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      inv_mul_le_iff₀ hp]
    rw [← mul_div_assoc,mul_one]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (H.row_bound hz hu)
  intro p g z hz hu hp hg
  let V : Visit A := ⟨H.size,z,p,g,0,0,hz,hu,hp,hg⟩
  have hd : DifferentiableAt ℂ (fun t => D.scaled F (p t) (g t)) z :=
    differentiableAt_pi.mpr fun i => (V.scaled D F i (H.all i)).2.1
  exact hd.const_smul (D.r:ℂ)⁻¹
end Patch.Tested

end PL01.Family.TwoQuery.Slate
