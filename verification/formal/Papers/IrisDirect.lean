import Papers.IrisRead
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}

namespace Delta.Data

def Local (Y : Data) (u : ℝ) :=
  0≤Y.eta u → u<Y.lin u ∧ 0≤Y.extra u
def Arm (Y : Data) (p : ℝ → ℝ) :=
  ∀ t∈Icc (0:ℝ) 1,Y.x+p t∈Icc 0 Y.stop → Y.Local (Y.x+p t)
def Low (Y : Data) := ∀ u∈Icc (0:ℝ) Y.stop,Y.Local u

namespace Solved
variable (H : Y.Solved)
include H

lemma normal {p : ℝ → ℝ} (hp : Y.advance p) (h₀ : p 0=0)
    (hd : DifferentiableAt ℝ p 0) (ht : Y.Level) : Y.Arm p := by
  intro t hj _ he
  obtain ⟨hb,hr⟩ := (hp _ hj).resolve_left (not_lt.mpr he)
  have hu : HasDerivAt (fun v => Y.extra (Y.x+v)) 0 (p 0) := h₀.symm ▸ ht
  refine ⟨sub_pos.mp hb,hr (by simp [h₀,H.extra_init]) ?_⟩
  simpa only [zero_mul] using! hu.comp 0 hd.hasDerivAt

lemma short {p : ℝ → ℝ} (hp : Y.localBound p) (h : Y.Small) (ht : Y.Level) : Y.Arm p := by
  intro t hj hx he
  obtain ⟨hb,hr⟩ := (hp _ hj).resolve_left (not_lt.mpr he)
  have hv : |p t|≤1/6 := by nlinarith [sq_abs (p t)]
  exact ⟨sub_pos.mp hb,h.limit H ht hv hx (sub_pos.mp hb) he⟩

lemma combine (hx : Y.x≤h) (ha : Y.Arm (fun t => 0-h*t))
    (hb : Y.Arm (fun t => Y.bound*t)) : Y.Low := by
  intro u hu
  rcases le_total u Y.x with h₁|h₁
  · have hh := H.x.trans_le hx
    have hs : (Y.x-u)/h∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr h₁) hh.le,(div_le_one hh).mpr (by linarith [hu.1])⟩
    have hi : Y.x+(0-h*((Y.x-u)/h))=u := by rw [mul_div_cancel₀ _ hh.ne'];ring
    have ht := ha _ hs
    rw [hi] at ht
    exact ht hu
  have hs : (u-Y.x)/Y.bound∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₁) H.bound_pos.le,(div_le_one H.bound_pos).mpr
      (show u-Y.x≤Y.stop-Y.x from by linarith [hu.2])⟩
  have ht := hb _ hs
  dsimp only at ht
  rw [mul_div_cancel₀ _ H.bound_pos.ne',show Y.x+(u-Y.x)=u by ring] at ht
  exact ht hu
end Solved

theorem routes_sound (H : Y.Solved) (hh : Delta.HasRoutes Y.e Y.v) (ht : Y.Level) : Y.Low := by
  rcases hh with ⟨ha,hb,hc⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · have hj : Y.Small := to_small hc
    exact H.combine le_rfl (H.short (read_ER ha) hj ht) (H.short (read_EL hb) hj ht)
  · have hj := read_NR (Y:=Y) ha
    exact H.combine hj.1.le (H.normal hj.2 (by ring) (by fun_prop) ht)
      (H.normal (read_DL hb) (by ring) (by fun_prop) ht)
  exact H.combine le_rfl (H.normal (read_DR ha) (by ring) (by fun_prop) ht)
    (H.normal (read_DL hb) (by ring) (by fun_prop) ht)
end Delta.Data

theorem Delta.low (hs : s∈Ioc (0:ℝ) Delta.mark) (ht : (Delta.atE Delta.path s).Level) :
    (Delta.atE Delta.path s).Low :=
  Delta.Data.routes_sound (Delta.solved hs) (Delta.routes (Delta.domain (Ioc_subset_Icc_self hs))) ht

end PL01.Family.TwoQuery.Slate
