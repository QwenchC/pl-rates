import Papers.Traverse
/-! No third minimizer anywhere on the full line. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap
open Remote
namespace Walk
variable {D : Window p ℓ H Q θ} (C : Walk D q)

lemma exact_two (i : ℕ) (ht : t ≠ H) (ht' : t ≠ C.farStep i) :
    C.f (C.site (i+1)) < C.f (C.test i t) := by
  let y := C.test i t
  have hp : proj y=0 := by simp only [y,test,site,map_add,map_smul,proj_walk,proj_axis,smul_zero,add_zero]
  have he : ⟪axis (i+1),y⟫=⟪axis (i+1),C.site i⟫ := by
    simp only [y,test,inner_add_right,real_inner_smul_right,ortho,mul_zero,add_zero]
  by_cases h0 : C.grid.index y=i
  · rw [C.next_value,(C.center i).1,← ht_weight C.rate]
    change _ < C.u (C.grid.index y) y
    rw [h0,u,show y-C.site i = (t*magnitude D q i) • axis i by unfold y test;abel]
    have hn : t*magnitude D q i ≠ H*magnitude D q i :=
      fun h => ht (mul_right_cancel₀ (mag_positive D q i).ne' h)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right C.cap (mul_nonneg (sq_nonneg _) D.start.le))
    exact D.near_strict (rotate i D.unit) (ht_pos C.rate i) (C.speed i) rfl hn
  rw [(C.center (i+1)).1,← ht_weight C.rate]
  change _ < C.u (C.grid.index y) y
  by_cases h1 : C.grid.index y=i+1
  · rw [h1,u]
    have hP : (rotate (i+1) D.unit).P (y-C.site (i+1))=0 := by
      change proj (y-walk C.radii (i+1))=0
      rw [map_sub,proj_walk,hp,sub_zero]
    have hQ : ⟪(rotate (i+1) D.unit).u,y-C.site (i+1)⟫=0 := by
      change ⟪axis (i+1),y-walk C.radii (i+1)⟫=0
      rw [inner_sub_right,he,walk,inner_add_right,real_inner_smul_right,ortho]
      simp [site]
    have hn : y ≠ C.site (i+1) := fun h => ht' (C.inject i (h.trans (C.arrive i).symm))
    exact D.toward _ (ht_pos C.rate (i+1)) (C.speed (i+1)) (sub_ne_zero.mpr hn) hP hQ
  have ho := avoid C.positive he h0 h1
  rw [(C.outside _ _ ho).1,hp,ht_weight C.rate]
  apply lt_trans _ D.outer_start
  exact mul_lt_of_lt_one_left D.start
    (by linarith only [pow_le_one₀ C.rate.1.le C.rate.2.le (n:=i+1)])

def model : Smooth Four where
  f := C.f
  g := C.g
  grad := C.local_ok.grad
  lip := fun x y => by simpa using (C.local_ok.global_pair one_pos x y).1

lemma admissible : Admissible C.model p ℓ := by
  have hpl : PL C.model p := fun y => by simpa [model] using C.local_ok.pl y
  have hn : ∀ y, 0 ≤ C.model.f y := C.local_ok.nn
  obtain ⟨o,_,ho,_⟩ := orbit_limit D.hp.1 D.hp.2 zero_lt_one (by norm_num) hpl hn 0
  refine ⟨hpl,?_,hn,o,ho⟩
  intro x y
  simpa only [Local.normalized,model,one_mul,one_smul] using C.local_ok.normalized_lower one_pos x y

lemma as_step {D : Window p ℓ H Q 0} (C : Walk D q) (i : ℕ) (t : ℝ) : step C.model t (C.site i) = C.test i t := by
  change C.site i - t • C.g (C.site i) = _
  have hh := (C.center i).2
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hh
  rw [← hh,smul_smul,mul_neg,neg_smul,sub_neg_eq_add]
  rfl

end Walk
end PL01.Family.Ties
