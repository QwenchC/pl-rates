import Papers.ShaleLock
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

def unit (A : Base) (z : Base) := Trails.Arc.Shield.along A z • A

lemma remove (t : ℝ) (u : E) : project J (J (t • A)+u) = t • A+project J u :=
  by rw [map_add,back]
lemma remove_rest (B : Base) (u : E) : rest J (J B+u)=rest J u := by
  rw [rest,rest,map_add,back,map_add,add_sub_add_left_eq_sub]
lemma strip (A z : Base) (t : ℝ) : ‖z-unit A z‖≤‖z-t • A‖ := by
  have he : ⟪z-unit A z,A⟫=0 := off_eq _ _
  have h := norm_add_sq_real (z-unit A z) ((Trails.Arc.Shield.along A z-t) • A)
  rw [real_inner_smul_right,he,show z-unit A z+(Trails.Arc.Shield.along A z-t) • A=z-t • A by unfold unit;module] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [h,sq_nonneg ‖(Trails.Arc.Shield.along A z-t) • A‖]

lemma narrow_pair (hx : narrow J ν x)
    (hy : narrow J ν ((lock (J A) x).starProjection y))
    (hn : 0≤ν) (hu : ν≤1/8) (b c : ℝ) :
    fine J (8*ν) (b • x+c • (lock (J A) x).starProjection y) := by
  have hm : (lock (J A) x).starProjection y∈lock (J A) x :=
    ((lock (J A) x).orthogonalProjectionOnto y).property
  have he : ⟪x,(lock (J A) x).starProjection y⟫=0 := by
    rw [real_inner_comm]
    exact lock_y _ _ _ hm
  have hs : ν≤1/2 := by linarith
  rw [show 8*ν=4*(2*ν) by ring]
  apply join_small (fine_smul (thin_rest hx hn hs) _) (fine_smul (thin_rest hy hn hs) _)
    _ (by positivity) (by linarith)
  rw [real_inner_smul_left,real_inner_smul_right,he,mul_zero,mul_zero]

lemma second_thin (hx : narrow J ν x)
    (hy : narrow J ν ((lock (J A) x).starProjection y))
    (hn : 0≤ν) (hu : ν≤1/8) :
    ‖project J y-unit A (project J y)‖≤8*ν*‖rest J y‖ := by
  obtain ⟨a,b,e⟩ := lock_data (J:=J) (A:=A) x y
  refine (strip _ _ a).trans ?_
  have h := narrow_pair hx hy hn hu b 1
  rw [one_smul,fine] at h
  rw [add_assoc,← map_smul] at e
  rw [e,remove,add_sub_cancel_left,remove_rest]
  exact h

lemma exposed (hx : narrow J ν x)
    (hy : narrow J ν ((lock (J A) x).starProjection y))
    (hn : 0≤ν) (hu : ν≤1/8) (hz : z∈(after (lock (J A) x) y (J B))ᗮ) :
    ∃ w∈Submodule.span ℝ ({A,B} : Set Base), ‖project J z-w‖≤8*ν*‖rest J z‖ := by
  obtain ⟨a,b,c,d,e⟩ := undo x hz
  refine ⟨a • A+d • B,mem_span_pair.mpr ⟨a,d,rfl⟩,?_⟩
  have h := narrow_pair hx hy hn hu b c
  rw [fine] at h
  have h₀ : z=J (a • A+d • B)+(b • x+c • (lock (J A) x).starProjection y) := by
    rw [e,map_add,map_smul,map_smul];abel
  rw [h₀,map_add,back,add_sub_cancel_left,remove_rest]
  exact h

end PL01.Family.Coin.Noise.OracleGame.Hidden
