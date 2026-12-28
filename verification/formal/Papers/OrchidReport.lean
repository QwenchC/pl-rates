import Papers.OrchidScale
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Table
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
open Trails.Arc.Shield
variable {p x y : ℝ} {n : ℕ}

structure Certified (p : ℝ) (n : ℕ) (x y : ℝ) : Prop where
  hp : 0 < p
  hl : p < 1
  valid : Valid (sample p)
  hn : 0 < n
  prev : ((n:ℝ)-1)*(sample p).t < 1
  next : 1 ≤ n*(sample p).t
  cont : evaluation p 0 < x
  mid : evaluation p (mesh (sample p) n) < y

structure Upper (p : ℝ) (n : ℕ) (x y : ℝ) : Prop where
  count : ⌈1/(sample p).t⌉₊=n
  game : scale p (Trails.Arc.Shield.full p) < x
  finite_game : scale p (atoms p (n+2)) < y
  rules : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Smooth E), ConvexPL p F → F.f 0=1 →
      scale p (continuousLoss (sample p) F) < x ∧ scale p (finiteLoss (sample p) F n) < y

namespace Certified
variable (h : Certified p n x y)
include h
theorem count : ⌈1/(sample p).t⌉₊=n := by
  rw [Nat.ceil_eq_iff h.hn.ne',Nat.cast_sub h.hn,Nat.cast_one,
    lt_div_iff₀ h.valid.ready.t,div_le_iff₀ h.valid.ready.t]
  exact ⟨h.prev,h.next⟩

theorem uniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Smooth E) (hf : ConvexPL p F) (h₀ : F.f 0=1) :
    scale p (continuousLoss (sample p) F) < x ∧ scale p (finiteLoss (sample p) F n) < y := by
  have hr := (eta_data h.hp h.hl).2.2
  have hc := scale_mono h.hp (h.valid.uniform hr hf h₀)
  have hm := scale_mono h.hp (h.valid.midpoints hr hf h₀ h.hn)
  rw [rescale h.hp h.hl] at hc hm
  exact ⟨hc.trans_lt h.cont,hm.trans_lt h.mid⟩

theorem report : Upper p n x y := by
  have hr := (eta_data h.hp h.hl).2.2
  have hc := scale_mono h.hp (h.valid.game hr)
  have hm := scale_mono h.hp (h.valid.finite_game hr h.hn)
  rw [rescale h.hp h.hl] at hc hm
  exact ⟨h.count,hc.trans_lt h.cont,hm.trans_lt h.mid,fun F => h.uniform F⟩
end Certified

end PL01.Family.Coin.Seeds.Interval.Table
