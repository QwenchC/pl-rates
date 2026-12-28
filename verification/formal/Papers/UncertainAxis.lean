import Papers.SignLine
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

def side (k : ℕ) (e τ c : ℝ) (y : E) :=
  if 2*e^2+20*τ<c then (if k=0 then √c • ray y else y) else 0

def guess (k : ℕ) (e τ : ℝ) (u : E) (f : ℝ) (v : E) :=
  let a := (f-1)/τ
  a • u + side k e τ (2-a^2) (strip u v)

lemma guess_rule (k : ℕ) (e τ : ℝ) {U : A → E} (hU : Measurable U) :
    rule (fun i z v => -guess k e τ (U i) z v) := by
  have hu : Measurable (fun z : A × ℝ × E => U z.1) := hU.comp measurable_fst
  have hr := ray_meas (E:=E)
  unfold rule guess side strip
  dsimp only
  refine Measurable.neg (Measurable.add (by fun_prop)
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const))
  by_cases hk : k=0 <;> simp only [hk,ite_true,ite_false] <;> fun_prop

section
omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E]

lemma side_orth (k : ℕ) (e τ c : ℝ) (hy : ⟪y,u⟫=0) : ⟪side k e τ c y,u⟫=0 := by
  unfold side
  split_ifs <;> simp [ray,hy,real_inner_smul_left]

lemma square_shift (h : |z|≤2) (ht : 0<τ) (ht' : τ≤1) (ha : |c-z|≤τ/2) :
    |z^2-c^2| ≤ 3*τ := by
  have hx : |c+z| ≤ 6 := by
    rw [abs_le] at h ha ⊢
    constructor <;> linarith only [h.1,h.2,ha.1,ha.2,ht']
  rw [abs_sub_comm,show c^2-z^2=(c-z)*(c+z) by ring,abs_mul]
  nlinarith only [mul_le_mul ha hx (abs_nonneg _) (by positivity : 0≤τ/2)]

lemma ray_relation (hu : ‖u‖=1) (hg : ‖g‖^2=2) :
    ‖strip u g‖^2=2*(1-⟪ray g,u⟫^2) := by
  have hv : ‖g‖≠0 := by intro h;rw [h] at hg;norm_num at hg
  rw [strip_sq hu,ray,real_inner_smul_left,mul_pow,inv_pow,hg]
  ring

lemma strip_sub (u x y : E) : strip u (x-y)=strip u x-strip u y := by
  simp only [strip,inner_sub_left];module

lemma transverse (hu : ‖u‖=1) (hg : ‖g‖^2=2) (ht : 0<τ) (ht' : τ≤1)
    (he' : e≤1) (hv : ‖v-g‖≤e*‖g‖+2*τ) :
    ‖strip u v-strip u g‖^2≤2*e^2+12*τ := by
  rw [← strip_sub]
  have hx : e*‖g‖≤2 := (mul_le_of_le_one_left (norm_nonneg g) he').trans (by nlinarith)
  apply (pow_le_pow_left₀ (norm_nonneg _) ((strip_le hu _).trans hv) 2).trans
  nlinarith only [mul_le_mul_of_nonneg_right hx ht.le,
    congrArg (fun z => e^2*z) hg,mul_le_mul_of_nonneg_right ht' ht.le]

lemma split_loss (hu : ‖u‖=1) {b : E} (hb : ⟪b,u⟫=0) (g : E) (c : ℝ) :
    ‖c • u+b-g‖^2=(c-⟪g,u⟫)^2+‖b-strip u g‖^2 := by
  rw [show c • u+b-g=(c-⟪g,u⟫) • u+(b-strip u g) by unfold strip;module,
    norm_add_sq_real,real_inner_comm (b-strip u g),real_inner_smul_right,
    inner_sub_left,hb,orthogonal hu,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  ring

end

end PL01.Family.Relative.OneQuery.Haar.Many
