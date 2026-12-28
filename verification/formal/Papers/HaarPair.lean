import Papers.Leak
/-! Paper V. An averaged supporting inequality for two outputs with a known midpoint.
The midpoint may have arbitrarily large coefficients. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {a b x y : E} {θ t ε : ℝ} {m n : ℕ}

variable {B : Fin n → E}

variable {J : Fin 2 → E} {c : ℝ}

variable {A : Fin m → E} {p ℓ e Q r s h d : ℝ}
  {F : Smooth E} {V : E → E} {u z y' : E}


structure Hidden (F : Smooth E) (V : E → E) (J : Fin 2 → E) (A : Fin m → E)
    (B : Fin n → E) (p Q c d : ℝ) : Prop where
  hp : 0 < p
  first : ∀ i, Normal (J i) A
  second : ∀ i, Normal (J i) B
  cert : ∃ u y : E,
    (∀ z, Q+⟪u,z⟫+p/2*‖z-y‖^2 ≤ F.f z) ∧
    (∀ x r s, (r+p*s)^2*mass A x+(r+s)^2*mass B x ≤ ‖r • x+s • V x-y‖^2) ∧
    (∀ x r s, -⟪u,r • x+s • V x⟫ ≤
      c*√(mass J x)*|r+p*s| + d*√(mass J x)*|r+s|)

def pen (p c : ℝ) := c^2/(2*p)

def error (J : Fin 2 → E) (A : Fin m → E) (B : Fin n → E) (p c d : ℝ) (x : E) :=
  leak J A (pen p c) x+leak J B (pen p d) x

omit [FiniteDimensional ℝ E] in
lemma young (hp : 0<p) (hε : 0<ε) (J : Fin 2 → E) (A : Fin m → E) (x : E) (c r : ℝ) :
    c*√(mass J x)*|r| ≤ p/2*r^2*(mass A x+ε)+gross J A (pen p c) ε x := by
  have he := mass_pos A x hε
  unfold gross pen
  field_simp
  have h := sq_nonneg (p*|r| * (mass A x+ε)-c*√(mass J x))
  rw [sub_sq,mul_pow,mul_pow,mul_pow,sq_abs,sq_sqrt (mass_nn _ _)] at h
  linarith only [h]

omit [FiniteDimensional ℝ E] in
lemma pair_norm (hz : z+u=y'+y') (a : E) :
    2*‖y'-a‖^2 ≤ ‖z-a‖^2+‖u-a‖^2 := by
  have he : (z-a)+(u-a) = (2:ℝ) • (y'-a) := by
    rw [two_smul,sub_add_sub_comm,sub_add_sub_comm y',hz]
  have h := parallelogram_law_with_norm ℝ (z-a) (u-a)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith only [h,sq_nonneg ‖z-a-(u-a)‖]

namespace Hidden
variable (H : Hidden F V J A B p Q c d)
include H

lemma fee (hz : z+y=(r • x+s • V x)+(r • x+s • V x)) (hε : 0<ε) :
    2*Q-p*ε*((r+p*s)^2+(r+s)^2) ≤
      F.f z+F.f y+2*(gross J A (pen p c) ε x+gross J B (pen p d) ε x) := by
  obtain ⟨u,w,hf,hn,hl⟩ := H.cert
  have hp := H.hp
  have he := congrArg (fun t => ⟪u,t⟫) hz
  change ⟪u,z+y⟫=⟪u,(r • x+s • V x)+(r • x+s • V x)⟫ at he
  rw [inner_add_right,inner_add_right u (_+_) (_+_)] at he
  linear_combination hf z+hf y-he+p/2*pair_norm hz w + p*(hn x r s)+2*(hl x r s)
    +2*young hp hε J A x c (r+p*s)+2*young hp hε J B x d (r+s)

lemma pair (hz : z+y=(r • x+s • V x)+(r • x+s • V x)) :
    2*ENNReal.ofReal Q ≤ ENNReal.ofReal (F.f z)+ENNReal.ofReal (F.f y)+
      2*error J A B p c d x := by
  let f := fun i => 2*Q-p*reg i*((r+p*s)^2+(r+s)^2)
  have ht : Tendsto f atTop (𝓝 (2*Q)) := by
    simpa [f] using (tendsto_const_nhds (x:=2*Q) |>.sub
      ((reg_top.const_mul p).mul_const ((r+p*s)^2+(r+s)^2)))
  rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num)]
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  apply Eventually.of_forall
  intro i
  apply (ENNReal.ofReal_le_ofReal (H.fee hz (reg_pos i))).trans
  apply ENNReal.ofReal_add_le.trans
  apply add_le_add ENNReal.ofReal_add_le
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_right (ENNReal.ofReal_add_le.trans
    (add_le_add (le_iSup (fun j => ENNReal.ofReal (gross J A (pen p c) (reg j) x)) i)
      (le_iSup (fun j => ENNReal.ofReal (gross J B (pen p d) (reg j) x)) i))) _
end Hidden

end PL01.Family.Relative.OneQuery.Haar
