import Papers.AllImpossible
import Papers.GridBlend
/-! The repaired polygon has speed at most one, with a positive component along the first axis. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}


def Advance (B : Axes E) (x y : E) (s t : ℝ) :=
  ‖y-x‖ ≤ t-s ∧ (t-s)/2 ≤ ⟪B.e,y-x⟫

variable {B : Axes E} {Z W V : E}
lemma Advance.refl (B : Axes E) (Z : E) (s : ℝ) : Advance B Z Z s s := by simp [Advance]
lemma Advance.trans (hu : Advance B Z W s t) (hv : Advance B W V t u) :
    Advance B Z V s u := by
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ W _).trans ?_,?_⟩
  · linarith [hu.1,hv.1]
  rw [show V-Z=(W-Z)+(V-W) by abel,inner_add_right]
  linarith [hu.2,hv.2]

open Ladder (long lat)
namespace Layout
variable (L : Layout a m) (B : Axes E) (R : Repair L.b ε n j)

def polygon (h s : ℝ) := L.point B h s (blend R.F n s) (blend R.G n s)
def speed (h : ℝ) (i : ℕ) :=
  B.vec (1+h^2*(R.F (i+1)-R.F i)) (h*(R.G (i+1)-R.G i))

lemma diff (h : ℝ) (hi : i<n) (hs : s ∈ Icc (i:ℝ) (i+1)) (ht : t ∈ Icc (i:ℝ) (i+1)) :
    L.polygon B R h t-L.polygon B R h s=(h*(t-s)) • L.speed B R h i := by
  rw [polygon,polygon,point,point,B.sub,speed,B.smul]
  have h1 := blend_delta R.F hi hs ht
  have h2 := blend_delta R.G hi hs ht
  congr 1
  · linear_combination h^3*h1
  linear_combination h^2*h2

lemma speed_limit (hi : i<n) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ‖L.speed B R h i‖ ≤ 1 ∧ 1/2 ≤ ⟪B.e,L.speed B R h i⟫ := by
  let x := R.F (i+1)-R.F i
  let y := R.G (i+1)-R.G i
  have he : 2*x+y^2<0 := R.move i hi
  have h1 : Continuous (fun h : ℝ => 2*x+y^2+h^2*x^2) := by fun_prop
  have h2 : Continuous (fun h : ℝ => 1+h^2*x) := by fun_prop
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [(h1.tendsto 0).eventually (gt_mem_nhds (by simpa using he)),
    (h2.tendsto 0).eventually (lt_mem_nhds (show 1/2<1+(0:ℝ)^2*x by norm_num))] with h hh hx
  rw [speed,B.first]
  refine ⟨le_of_sq_le_sq ?_ zero_le_one,hx.le⟩
  rw [B.square]
  change (1+h^2*x)^2+(h*y)^2≤(1:ℝ)^2
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) hh.le]

lemma travel (hh : 0<h) (hp : ∀ i, i<n → ‖L.speed B R h i‖ ≤ 1 ∧
    1/2 ≤ ⟪B.e,L.speed B R h i⟫) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ n) :
    Advance B (L.polygon B R h s) (L.polygon B R h t) (clock h s) (clock h t) := by
  refine concatenate (Q:=fun x y => Advance B (L.polygon B R h x) (L.polygon B R h y)
    (clock h x) (clock h y)) (fun _ => .refl _ _ _) (fun _ _ _ => Advance.trans) ?_ hs hst ht
  intro i hi u v hu huv hv
  unfold Advance
  rw [L.diff B R h hi ⟨hu,huv.trans hv⟩ ⟨hu.trans huv,hv⟩,
    show clock h v-clock h u=h*(v-u) by unfold clock;ring]
  have hn := mul_nonneg hh.le (sub_nonneg.mpr huv)
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg hn]
  exact ⟨mul_le_of_le_one_right hn (hp i hi).1,
    by linarith only [mul_le_mul_of_nonneg_left (hp i hi).2 hn]⟩

end Layout

end PL01.Family.Interp.PlaneTest
