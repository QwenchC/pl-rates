import Papers.SpruceUniqueness
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace JoinHalf
local instance : NeZero Upper.cfg.n := ⟨by decide +kernel⟩

lemma repack_cont (i : Fin Alpha.cfg.n) :
    ContinuousAt (fun u => repack (Upper.shape u) i) (1/2) := by
  have h := Upper.regular (s:=1/2) ⟨by norm_num,by norm_num⟩
  have he : ContinuousAt (fun t => (Upper.atE Upper.path t).e) (1/2) := continuousAt_id
  have hv (j : Fin Upper.cfg.n) :
      ContinuousAt (fun t => (Upper.atE Upper.path t).v j) (1/2) :=
    (Follows.an h j).continuousAt
  change Fin 6 at i
  fin_cases i
  · exact h.germ_x.continuousAt
  · exact (he.mul (hv 1)).pow 2
  · exact ((he.pow 2).mul (hv 2)).pow 2
  · have hh := h.germ_R2.continuousAt.sub ((he.pow 2).mul h.germ_r2.continuousAt)
    exact (he.mul hh).div (h.germ_p.continuousAt.const_mul (2:ℝ)) (mul_pos two_pos endData.p).ne'
  · exact hv 4
  exact (he.pow 2).mul (hv 5)
lemma lifted (i : Fin Alpha.cfg.n) : ContinuousAt (fun p => (around p).v i) (1/2) := by
  have hx : ContinuousAt (fun u => repack (Upper.shape u) i) (1-1/2) := by
    rw [show (1:ℝ)-1/2=1/2 by norm_num]
    exact repack_cont i
  exact hx.comp (continuousAt_const.sub (continuousAt_id' _))
lemma nearby : chosen =ᶠ[𝓝 (1/2:ℝ)] Alpha.shape ∘ coordinate := by
  have h₀ : coordinate (1/2)∈Icc (6387/16384:ℝ) (16384/16384) := by rw [half_coord];norm_num
  have h₁ := (coordinate_an (p:=1/2) ⟨by norm_num,by norm_num⟩).continuousAt
  have he : (around (1/2)).v=Alpha.path (coordinate (1/2)) := by rw [core,half_coord,same]
  have hu := Follows.local_unique (L:=fun p => (around p).v) (Alpha.regular h₀) h₁ lifted he
  have hm := pOrder.2.2.2.1.trans pOrder.2.2.2.2
  filter_upwards [hu,Ioo_mem_nhds hm (by norm_num : (1:ℝ)/2<1)] with p hp hi
  change chosen p=Alpha.shape (coordinate p)
  rcases le_total p (1/2) with h|h
  · have hx := pOrder.1.trans (pOrder.2.1.trans pOrder.2.2.1)
    exact fourthMatch ⟨⟨hi.1.le,h⟩,hx.trans hi.1,hi.2⟩
  obtain ⟨hs,hd⟩ := reverse ⟨h,hi.2⟩
  have hb : around p=Alpha.atE Alpha.path (coordinate p) := by
    change Alpha.Data.mk (coordinate p) (around p).v=_
    rw [hp hd];rfl
  rw [lastMatch (show p∈partI (1/2) 1 from ⟨⟨h,hi.2.le⟩,by linarith,hi.2⟩),← hs,hb]
  rfl
end JoinHalf

end PL01.Family.TwoQuery.Slate
