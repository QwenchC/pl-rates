import Papers.WillowReal
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

variable {p q : Pin} {v : ℝ → Point A}

def Pin.central (p : Pin) (D : Patch A) :=
  p.inner D && decide (2*(p.top D).natAbs≤p.bot D)

lemma Pin.central_ok (H : D.Tested F) (h : p.central D=true) : D.core p.val := by
  simp only [Pin.central,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₀ := (of_decide_eq_true h.1).1
  have hd : 0<(p.bot D:ℝ) := by exact_mod_cast denom h.1
  have he : 2*|(p.top D:ℝ)|≤p.bot D := by
    rw [← abs_nat_abs]
    exact_mod_cast h.2
  rw [Patch.core,coord H h₀,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  linarith

lemma Pin.middle (H : D.Tested F) (h : p.central D=true) (j : q.central D=true)
    (hx : x∈Icc p.val q.val) : D.core x := by
  have h₁ := abs_le.mp (central_ok H h)
  have h₂ := abs_le.mp (central_ok H j)
  have hm : Monotone D.coord :=
    fun x y hh => div_le_div_of_nonneg_right (sub_le_sub_right hh _) H.span_pos.le
  exact abs_le.mpr ⟨h₁.1.trans (hm hx.1),(hm hx.2).trans h₂.2⟩

namespace Patch.Tested
variable (H : D.Tested F)
include H

theorem matching (h : p.central D=true) (j : q.central D=true)
    (hr : ∀ t∈Icc p.val q.val,Follows A F P v t)
    (he : v p.val=D.branch F p.val) (hx : x∈Icc p.val q.val) :
    v =ᶠ[𝓝 x] D.branch F := by
  have hp := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hl := Plane.agree_at H (hr _ hp) (Pin.central_ok H h) he
  apply Plane.agree_at H (hr _ hx) (Pin.middle H h j hx)
  funext i
  have ha : AnalyticOnNhd ℝ (fun s => v s i) (Icc p.val q.val) :=
    fun s hs => (hr _ hs).an _
  have hb : AnalyticOnNhd ℝ (fun s => D.branch F s i) (Icc p.val q.val) :=
    fun s hs => H.branch_an (Pin.middle H h j hs).nh i
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_Icc hp
    (hl.mono (fun u hu => congrFun hu i)) hx

lemma expression (he : v =ᶠ[𝓝 x] D.branch F) (e : Expr) :
    Slate.observe v e ∘ D.time =ᶠ[𝓝 (D.coord x)] D.val F e := by
  have hh : ContinuousAt D.time (D.coord x) := by unfold Patch.time;fun_prop
  have ht : Tendsto D.time (𝓝 (D.coord x)) (𝓝 x) := by
    simpa only [H.time_coord] using hh.tendsto
  filter_upwards [ht.eventually he] with s hs
  simp only [Function.comp_apply,Slate.observe,hs,Patch.branch,H.coord_time,Patch.val]
end Patch.Tested

end PL01.Family.TwoQuery.Slate
