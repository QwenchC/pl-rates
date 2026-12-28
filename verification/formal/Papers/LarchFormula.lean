import Papers.LarchAtan
import Papers.LarchLocator
import Family.PairSample
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Direct.Decimal
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Bounds
variable {κ : Param} {p ℓ e h z v x y r l u w : ℝ}
variable {a b c d i j : ℤ}

open Check
lemma radius_eq (κ : Param) (z v : ℝ) :
    ratio κ z v=√((κ.b+z^2)/(κ.b+v^2)) := by
  rw [← ratio_sq,Real.sqrt_sq (ratio_pos ..).le]

lemma sin_eq (a z : ℝ) : sin (a+arctan z)=(sin a+z*cos a)/M z := by
  rw [← sin_turn,mul_div_cancel_left₀ _ (Mpos z).ne']
lemma cos_eq (a z : ℝ) : cos (a+arctan z)=(cos a-z*sin a)/M z := by
  rw [← cos_turn,mul_div_cancel_left₀ _ (Mpos z).ne']

lemma bounds_lag {a b : ℝ} (H : Interior p ℓ) (hκ : param H=κ)
    (hz : 0≤z) (ha : z<a) (hab : a≤b)
    (hr : Family.F κ z b<0) (hl : bill κ z (1/10) a<0)
    (hb : 0<bill κ z (1/10) b) :
    terminal H (1/10) z∈Icc a b := by
  subst κ
  exact Roots.check H (by norm_num) (by norm_num) hz ha hab hr hl hb

lemma lift_box (h : x∈Icc (q a) (q b)) : Box x a b := ⟨h.1,h.2⟩
lemma cap (h : Box x a b) (hu : b<0) : x<0 :=
  h.hi.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hu) plus)

lemma link (a b : ℤ) (h : decide (0≤a ∧ a≤b)=true) :
    0≤q a ∧ q a≤q b := by
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true h
  exact ⟨div_nonneg (by exact_mod_cast h₀) plus.le,ord h₁⟩

lemma G_b : G.b=3/2 := by norm_num [Param.b,Param.A,G]
lemma G_k : G.K=√(3/2) := by rw [Param.K,G_b]
lemma C_b : C.b=1 := by norm_num [Param.b,Param.A,C]
lemma C_k : C.K=1 := by rw [Param.K,C_b,Real.sqrt_one]
lemma G_a : G.a=1 := rfl
lemma C_a : C.a=1 := rfl
lemma angle_g (z v : ℝ) :
    angle G z v=arctan z+√(3/2)*(arctan (v/√(3/2))-arctan (z/√(3/2))) := by
  rw [angle,G_k]
lemma angle_c (z v : ℝ) : angle C z v=arctan v := angle_convex C_m z v

end PL01.Family.Relative.Direct.Decimal
