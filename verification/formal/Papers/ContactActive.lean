import Papers.ContactVertex
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)
open Fan (Motion)
variable (hk : 0<k) (he : (1-p)*k^2=p-ℓ)
open Fan.Motion

lemma active : B.A∈(B.motion hk he).arg (B.vertex k) := by
  have h : IsGreatest (range ((B.motion hk he).pen (B.vertex k)))
      ((B.motion hk he).pen (B.vertex k) B.A) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨t,rfl⟩
    rcases le_total 0 t with a|a
    · exact B.dominates hk he a
    apply le_trans _ (B.dominates hk he (neg_nonneg.mpr a))
    rw [pen,pen,(B.similar hk he).evenC, Fan.Motion.lift,Fan.Motion.lift,
      (B.similar hk he).event]
    refine sub_le_sub ?_ le_rfl
    apply add_le_add le_rfl
    have hy : 0<B.vertex k 1 := by simpa [vertex] using div_pos B.yp hk
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : t≤ -t) (mul_nonneg (sub_nonneg.mpr B.run.hu.le) hk.le)) hy.le
  exact h.csSup_eq.symm

lemma grad_at : (B.motion hk he).grad (B.vertex k) B.A= !₂[-(1-β),(β-ℓ)*(B.v/k)] := by
  ext i
  fin_cases i
  · simp [Fan.Motion.grad,vertex]
    rw [show (B.motion hk he).R B.A=(B.path B.A).Z from rfl,B.at_start]
    simp only [Node.Z,arc]
    have h := B.first
    unfold Q at h
    linarith only [h]
  simp [Fan.Motion.grad,vertex]
  rw [B.vertical hk he,B.at_start]
  simp only [arc]
  have h := B.second
  unfold P at h
  field_simp
  linarith only [h]

theorem contact : (B.motion hk he).Vertex L⁻¹ (B.v/k) β B.A := by
  constructor
  · rw [B.vertex_eq];exact B.active hk he
  · rw [B.vertex_eq];exact B.grad_at hk he
  change (B.path B.A).w≠0
  rw [B.at_start]
  exact B.fp.ne'
end Seed
end PL01.Family.PG.Transfer
