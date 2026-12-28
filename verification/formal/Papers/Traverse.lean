import Papers.NearHit
/-! A countable sequence of exact models on the four-dimensional staircase. -/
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

def radii (i : ℕ) := D.width (C.speed i)
lemma positive (i : ℕ) : 0 < C.radii i := D.width_pos _
def grid := stairs C.radii C.positive
def site (i : ℕ) := walk C.radii i
def u (i : ℕ) (x : Four) :=
  D.val (rotate i D.unit) (Remote.height q i) (C.speed i) (x-C.site i)
def v (i : ℕ) (x : Four) :=
  D.vec (rotate i D.unit) (Remote.height q i) (C.speed i) (x-C.site i)
def f := C.grid.patch C.u
def g := C.grid.patch C.v

lemma outside (i : ℕ) (x : Four) (h : C.grid.radius i ≤ ‖x-C.grid.center i‖) :
    C.u i x=D.a*D.A.f (proj x) ∧ C.v i x=D.a • adjoint proj (D.A.g (proj x)) := by
  have hh := D.common (rotate i D.unit) (Remote.height q i) (C.pos i) (v:=x-C.site i) h
  change C.u i x=D.a*D.A.f (proj (x-walk C.radii i)) ∧
    C.v i x=D.a • adjoint proj (D.A.g (proj (x-walk C.radii i))) at hh
  rwa [map_sub,proj_walk,sub_zero] at hh

lemma local_ok : Local p ℓ 1 C.f C.g :=
  C.grid.pasted (fun i => (C.good i).translate (C.site i))
    (f:=fun x => D.a*D.A.f (proj x))
    (g:=fun x => D.a • adjoint proj (D.A.g (proj x)))
    (fun i x h => (C.outside i x h).1) (fun i x h => (C.outside i x h).2)

def magnitude (D : Window p ℓ H Q θ) (q : ℝ) (i : ℕ) := D.mag (Remote.height q i)

lemma mag_positive (D : Window p ℓ H Q θ) (q : ℝ) (i : ℕ) : 0 < magnitude D q i := D.mag_pos _

lemma center (i : ℕ) :
    C.f (C.site i)=q^i/4*D.cost ∧ ‖(-magnitude D q i) • axis i-C.g (C.site i)‖≤θ*‖C.g (C.site i)‖ := by
  have he : C.grid.index (C.site i) = i := by
    apply Layout.index_eq
    change ‖C.site i-C.site i‖ < C.radii i+1
    rw [sub_self,norm_zero]
    linarith only [C.positive i]
  simp only [f,g,Layout.patch,he,u,v,sub_self]
  have h := D.middle (rotate i D.unit) rfl (Remote.height q i) (C.speed i)
  rw [ht_weight C.rate] at h
  exact h

lemma next_value (i : ℕ) : C.f (C.site (i+1))=q*C.f (C.site i) := by
  rw [(C.center (i+1)).1,(C.center i).1,pow_succ]
  ring

def test (i : ℕ) (t : ℝ) := C.site i+(t*magnitude D q i) • axis i

lemma short (i : ℕ) : H*magnitude D q i < C.radii i :=
  (D.reach (ht_pos C.rate i) (C.speed i)).2

lemma test_local (i : ℕ) : C.f (C.test i H)=Q*C.f (C.site i) := by
  have he : C.grid.index (C.test i H) = i := by
    apply Layout.index_eq
    change ‖C.site i+(H*magnitude D q i) • axis i-C.site i‖ < C.radii i+1
    rw [add_sub_cancel_left,norm_smul,Remote.unit,mul_one,Real.norm_eq_abs,
      abs_of_pos (mul_pos D.hH (mag_positive D q i))]
    linarith only [C.short i]
  rw [(C.center i).1,← ht_weight C.rate]
  change C.u (C.grid.index _) _=_
  rw [he,u,test,add_sub_cancel_left]
  exact D.near_hit (rotate i D.unit) (ht_pos C.rate i) (C.speed i) rfl

lemma test_exact {D : Window p ℓ H Q θ} (C : Walk D Q) (i : ℕ) :
    C.f (C.test i H)=C.f (C.site (i+1)) := by rw [C.test_local,C.next_value]

def farStep (i : ℕ) := stride C.radii i/magnitude D q i
lemma order (i : ℕ) : H < C.farStep i := by
  rw [farStep,lt_div_iff₀ (mag_positive D q i)]
  linarith only [C.short i,C.positive i,cap_big C.positive (i:=i) (j:=i) (by omega)]
lemma arrive (i : ℕ) : C.test i (C.farStep i)=C.site (i+1) := by
  rw [test,farStep,div_mul_cancel₀ _ (mag_positive D q i).ne']
  rfl
lemma inject (i : ℕ) : Function.Injective (C.test i) := by
  intro s t h
  have h1 := add_left_cancel h
  have hn : axis i ≠ 0 := norm_ne_zero_iff.mp ((Remote.unit i).trans_ne one_ne_zero)
  exact mul_right_cancel₀ (mag_positive D q i).ne' ((smul_left_injective ℝ hn) h1)

end Walk
end PL01.Family.Ties
