import Papers.ReedTau
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

lemma combine (hv : 0<v) (a b d : ℝ) : a/v*(v*b+v*d)=a*(b+d) := by
  rw [←mul_add,←mul_assoc,div_mul_cancel₀ _ hv.ne']
lemma separate (hv : 0<v) (a b d : ℝ) : a/v*(v*b-v*d)=a*(b-d) := by
  rw [←mul_sub,←mul_assoc,div_mul_cancel₀ _ hv.ne']

lemma normalize (h : B.Ric T c) (he : T B.z=mark B) :
    Certificate B c (normTau B T) := by
  have hz := B.run.hz
  constructor
  · rw [normTau,mul_one,he,mark]
    field_simp
  · exact fun y hy => (tau_d (B:=B) (h.smooth _ (domain B hy))).differentiableAt
  · intro y hy
    have hm := domain B hy
    have hd := (tau_d (B:=B) (h.smooth _ hm)).deriv
    rw [hd,norm_U,norm_C,norm_J,separate B.vp',←h.ode _ hm,Ω,normTau]
    have hn := npos B.run.lt (B.run.inside_arc hm)
    generalize n ℓ (B.z*y)=d at hn ⊢
    field_simp
    ring
  · intro y hy
    have ht := domain B hy
    exact max_le (div_nonneg (h.low _ ht) hz.le) ((le_div_iff₀ hz).mpr
      (by rw [mul_comm];exact h.high _ ht))
  · intro y hy
    have ht := h.cap _ (domain B hy)
    rw [normTau,←mul_div_assoc,div_le_iff₀ hz]
    linear_combination B.z*ht
  intro y hy
  rw [norm_U,norm_C,norm_J,combine B.vp']
  exact h.ps _ (domain B hy)

theorem backward_solution (H : Scope B c) :
    Certificate B c (normTau B (target B c)) := normalize (riccati H) H.term

theorem both_radial (H : Scope B (gate B)) :
    ∃ T, B.Ric T (B.blend T) ∧ Certificate B (B.blend T) (normTau B T) := by
  have eq : B.blend (target B (gate B))=gate B := by
    rw [blend,exitCost,U,H.term];rfl
  refine ⟨target B (gate B),?_⟩
  rw [eq]
  exact ⟨riccati H,backward_solution H⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
