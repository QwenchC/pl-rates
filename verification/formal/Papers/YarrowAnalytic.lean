import Papers.YarrowComing
import Papers.YarrowSwap
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

abbrev Pair := ℝ × ℝ
variable {w₀ h₀ k₀ : Pair → ℝ} {u₀ : Pair}

lemma diff_reach (hw : DifferentiableAt ℝ w₀ u₀) (hh : DifferentiableAt ℝ h₀ u₀) :
    DifferentiableAt ℝ (fun x => Pattern.reach (w₀ x) (h₀ x)) u₀ := by
  unfold Pattern.reach
  fun_prop (disch:=positivity)
lemma diff_angle (hw : DifferentiableAt ℝ w₀ u₀) (hh : DifferentiableAt ℝ h₀ u₀)
    (hk : DifferentiableAt ℝ k₀ u₀) :
    DifferentiableAt ℝ (fun x => Pattern.angle (w₀ x) (h₀ x) (k₀ x)) u₀ :=
  hw.mul (((hw.mul hh).arctan).sub ((hw.mul hk).arctan))

attribute [local fun_prop] diff_reach diff_angle
lemma diff₀ (hw : DifferentiableAt ℝ w₀ u₀) (hh : DifferentiableAt ℝ h₀ u₀)
    (hk : DifferentiableAt ℝ k₀ u₀) :
    DifferentiableAt ℝ (fun x => m₀ (w₀ x) (h₀ x) (k₀ x)) u₀ := by
  unfold m₀;fun_prop
lemma diff₁ (hw : DifferentiableAt ℝ w₀ u₀) (hh : DifferentiableAt ℝ h₀ u₀)
    (hk : DifferentiableAt ℝ k₀ u₀) :
    DifferentiableAt ℝ (fun x => m₁ (w₀ x) (h₀ x) (k₀ x)) u₀ := by
  unfold m₁;fun_prop
lemma diff₂ (hw : DifferentiableAt ℝ w₀ u₀) (hh : DifferentiableAt ℝ h₀ u₀)
    (hk : DifferentiableAt ℝ k₀ u₀) :
    DifferentiableAt ℝ (fun x => m₂ (w₀ x) (h₀ x) (k₀ x)) u₀ := by
  exact (hw.pow 2).mul ((diff_angle hw hh hk).sub (diff₀ hw hh hk))

def center : Pair := (Delta.mark,(low Delta.mark).t)
def K (p : Pair) := key p.1
abbrev DA (f : Pair → ℝ) := DifferentiableAt ℝ f center

namespace DA
lemma a : DA (fun p => (K p).a) :=
  (differentiableAt_fst (𝕜:=ℝ)).pow 2
lemma abcissa : DA (fun p => (K p).x) :=
  by
    have d := Germ.X.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma ordinate : DA (fun p => (K p).y) :=
  by
    have d := Germ.germ_y.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma basis : DA (fun p => (K p).b) :=
  by
    have d := Germ.germ_b.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma level : DA (fun p => (K p).z) :=
  by
    have d := Germ.germ_z.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma w : DA (fun p => (K p).w) :=
  by
    have d := Germ.germ_w.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma o : DA (fun p => (K p).o) :=
  by
    have d := Germ.germ_o.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma τ : DA (fun p => (K p).τ) :=
  by
    have d := Germ.germ_tau.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma β : DA (fun p => (K p).β) :=
  by
    have d := Germ.beta.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma r2 : DA (fun p => (K p).r2) :=
  by
    have d := base.germ_r2.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma R2 : DA (fun p => (K p).R2) :=
  by
    have d := base.germ_R2.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
lemma S : DA (fun p => (K p).S) :=
  by
    have d := Germ.germ_S.differentiableAt.comp center (show DifferentiableAt ℝ Prod.fst center from differentiableAt_fst)
    exact d
end DA

end PL01.Family.TwoQuery.Slate.Boundary

