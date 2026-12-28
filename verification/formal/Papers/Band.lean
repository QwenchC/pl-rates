import Papers.SplitField
/-! Both quadratic supports after letting the mixing parameter vary. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap

structure Limits (ℓ σ R ε K d c : ℝ) : Prop where
  dpos : d ∈ Ioc (0:ℝ) 1
  up : d ≤ σ
  down : d ≤ -ℓ
  kpos : 0 < K
  charge : 32*K*R^2 ≤ d^2
  amount : ε ∈ Ioc 0 (c/32)
  cap : ε ≤ 1

namespace Limits
variable (H₀ : Limits ℓ σ R ε K d c)
include H₀

lemma coeff (G : Gate V K) (u : V) : ε*G.f u ∈ Icc 0 (c/32) :=
  ⟨mul_nonneg H₀.amount.1.le (G.nn u),
    (mul_le_of_le_one_right H₀.amount.1.le (G.le u)).trans H₀.amount.2⟩

lemma bounded (G : Gate V K) (u : V) : ε*G.f u ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg H₀.amount.1.le (G.nn u),
    (mul_le_of_le_one_right H₀.amount.1.le (G.le u)).trans H₀.cap⟩

lemma band {P T A B a u v : ℝ} (ht : 0 ≤ t) (hn : a=u^2+v^2)
    (hl : P+(1-t)*ℓ/2*v^2 ≤ A) (hh : A ≤ P+(1-σ*t)/2*v^2)
    (he : |B-A-T| ≤ d/2*(u^2+t*v^2)) :
    P+T+ℓ/2*a ≤ B ∧ B ≤ P+T+a/2 := by
  have h1 := mul_nonneg ht (sq_nonneg v)
  rw [hn]
  constructor
  · linarith only [hl,(abs_le.mp he).1,mul_le_mul_of_nonneg_right H₀.down (sq_nonneg u),
      mul_le_mul_of_nonneg_right H₀.down h1]
  linarith only [hh,(abs_le.mp he).2,mul_le_mul_of_nonneg_right H₀.up h1,
    mul_le_mul_of_nonneg_right H₀.dpos.2 (sq_nonneg u)]

end Limits

namespace Matched
variable (D : Matched F J o x p ℓ H Q c σ R Y θ)
include D

lemma mixed_quadratic (A : Coiso W) (P : Limits ℓ σ R ε K d c) (G : Gate V K) (u v : V) :
    mixVal F J x ε W G u+⟪mixVec F J x ε W G u,v-u⟫+ℓ/2*‖v-u‖^2 ≤ mixVal F J x ε W G v ∧
    mixVal F J x ε W G v ≤ mixVal F J x ε W G u+⟪mixVec F J x ε W G u,v-u⟫+‖v-u‖^2/2 := by
  let w := residual W u
  let w' := residual W v
  let y := x+W u
  let z := x+W v
  let t := ε*G.f w
  let T := ε*gap F J y*⟪G.g w,w'-w⟫
  have ht : t ∈ Icc (0:ℝ) 1 := P.bounded G w
  have hu : ‖v-u‖^2=‖w'-w‖^2+‖z-y‖^2 := by
    unfold w' w z y
    rw [A.split_norm (v-u),map_sub,map_sub,add_sub_add_left_eq_sub,add_comm]
  have hh := absorb_error P.dpos P.kpos P.charge ⟨P.amount.1.le,P.cap⟩ (G.nn w)
    (G.self P.kpos G.nn w) (G.quad P.kpos w w') (abs_real_inner_le_norm _ _)
    (D.gap_cost z) (D.gap_diff y z)
  have he : |avg F J (ε*G.f w') z-avg F J t z-T| ≤ d/2*(‖w'-w‖^2+t*‖z-y‖^2) := by
    unfold T t
    convert! hh using 2
    unfold avg gap
    ring
  have h := P.band ht.1 hu (D.lower ht y z) (D.higher ht y z) he
  rw [mix_inner,← add_assoc]
  exact h

lemma supports (A : Coiso W) (P : Limits ℓ σ R ε K d c) (G : Gate V K) :
    Sandwich ℓ (mixVal F J x ε W G) (mixVec F J x ε W G) :=
  ⟨fun u v => (D.mixed_quadratic A P G u v).1,fun u v => (D.mixed_quadratic A P G u v).2⟩
end Matched

end PL01.Family.Ties
