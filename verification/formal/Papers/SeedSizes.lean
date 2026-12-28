import Papers.SeedRadius
import Papers.SeedBill
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

namespace Run
variable (r : Run q F A B P H U V X)
include r

lemma long (g : Good q) (m : Model q.D F) : ‖B‖ ≤ 1.415*‖A‖ := by
  have h := grow m g 0 (c:=1+q.h) (a:=1.415) (by linarith only [g.h.1])
      (by linarith only [g.h.2]) (by norm_num)
  rw [r.a,zero_add,←Plan.siteB,r.b] at h
  exact h

lemma size (g : Good q) (m : Model q.D F) : ‖q.mix U V X‖ ≤ 3.04*‖A‖ := by
  have h₀ : ‖U‖ ≤ (1.415*1.415+1.001)*‖A‖ := by
    rw [←r.u]
    have h := next_bound m g (i:=1+q.h) r.b g.b₀ g.c₀.1 g.c₀.2
    rw [Plan.left]
    linarith only [h,r.long g m]
  have h₁ : ‖V‖ ≤ (1.415+1.709)*‖A‖ := by
    rw [←r.v,Plan.right]
    have h := next_bound m g (i:=1+q.d) r.t g.bf (by linarith only [g.c₁,g.d.2]) g.c₂
    have hh := (along m g g.d r.a).1
    rw [←Plan.siteT,r.t] at hh
    linarith only [h,hh]
  have h₂ : ‖X‖ ≤ (1.415+1.709)*‖A‖ := by
    rw [←r.x,Plan.right]
    have h := next_bound m g (i:=1+q.a) (r:=1.709) (c:=q.c₁) r.r g.bf
      (by linarith only [g.c₁]) (by linarith only [g.c₂,g.d.2])
    have hh := (along m g (d:=q.a) ⟨g.ap,le_rfl⟩ r.a).1
    rw [←Plan.siteR,r.r] at hh
    linarith only [h,hh]
  have h : ‖q.mix U V X‖ ≤ q.mean ‖U‖ ‖V‖ ‖X‖ := by
    unfold Plan.mix Plan.mean
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg g.weights.1,
      abs_of_nonneg g.weights.2.1,abs_of_nonneg g.βp]
    exact le_rfl
  apply h.trans ((g.mean_le h₀ h₁ h₂).trans _)
  unfold Plan.mean
  linarith only [mul_le_mul_of_nonneg_right g.π'.2 (norm_nonneg A),norm_nonneg A]

lemma energy (g : Good q) (m : Model q.D F) :
    q.k*q.D*(F.f 0-2.208*‖A‖^2) ≤
      q.t*tests q F A B P H+‖q.Z A B (q.mix U V X) P H‖^2 := by
  have h := g.rest_le
    ((mul_le_mul_of_nonneg_left (along m g g.d r.a).2 (mul_nonneg g.k g.hp.le)).trans
      (r.walls g m (q.siteT A)))
    ((mul_le_mul_of_nonneg_left (along m g (d:=q.a) ⟨g.ap,le_rfl⟩ r.a).2
      (mul_nonneg g.k g.hp.le)).trans (r.walls g m (q.siteR A)))
  rw [Plan.rest_const] at h
  apply h.trans
  unfold tests Plan.rest
  exact le_of_eq (by ring)
end Run

end Coin.Seeds
end PL01.Family
