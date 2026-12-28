import Papers.TwinUniform
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

lemma neighbor (D : EvenPair p i) (K : Couple N p.val) (S : Device N i)
    (hf : Follows K p η c ε) (he : 0<ε)
    (hc : edgeRate N p.val^2*widthL p<4*c*leadA N p.val) :
    Works K.toGerm S p η := by
  have ht := (continuousAt_fst (p:=((0,0):ℝ × ℝ))).eventually
    (eventually_nhdsWithin_iff.mp K.points)
  filter_upwards [hf,uniform_offset D K S η he hc,ht,
    data_near K.toGerm p η S,data_near K.toGerm p η K.test] with x h₀ h₁ hp h₂ h₃ Z hZ hd
  have e := surplus_eq K S p η (x,Z) (h₂ Z hZ hd) (h₃ Z hZ hd)
  have H := hp hd
  have h := h₁ Z hZ hd
  have h' := h₀ Z hZ hd
  unfold offsetPay at h
  change 0<x.1*(earn (K.block x.1)*surplus K S p η (x,Z))+x.2^2*(c*units Z p+ε) at h
  have hv : energyAt K.toGerm p.val x.1=(K.row x.1).t^2/2 := H.height
  simp only [hv] at e
  apply sub_nonneg.mp
  rw [e]
  have ha := H.earn_pos
  apply nonneg_of_mul_nonneg_left _ ha
  change earn (K.block x.1)*((K.row x.1).t^2/2-
    height K.test (data K.toGerm p.val p η (x,Z)))≤_ at h'
  linarith only [h,h']

def Rate (K : Couple N (N/2)) (η : ℝ) :=
  ∃ b ε : ℝ,0≤b ∧ 0<ε ∧ Follows K (mid N) η b ε ∧
    ∀ i<N,∃ S : Device N i,Works K.toGerm S (mid N) η

theorem all_rows (K : Couple N (N/2)) : ∃ η>0,Rate K η := by
  have hn := K.hn
  by_cases hw : N=2*(N/2)
  · let i := N/2-1
    have h : EvenPair (mid N) i := ⟨hw,by change N/2=i+1;unfold i;omega⟩
    obtain ⟨b,hb,hu,hh⟩ := h.choose
    obtain ⟨η,hη,ε,hε,hf,hs⟩ := nearby K hb hu
    refine ⟨η,hη,b,ε,hb,hε,hf,?_⟩
    intro j hj
    by_cases he : j+1=N/2
    · have hi : EvenPair (mid N) j := ⟨hw,he.symm⟩
      obtain ⟨S⟩ := init_device hj
      exact ⟨S,neighbor hi K S hf hε hh⟩
    exact hs j hj (by tauto)
  have hp := half_pos (slopeK_pos (show 0<N by omega) (mid N))
  obtain ⟨η,hη,ε,hε,hf,hs⟩ := nearby K (b:=0) le_rfl hp
  exact ⟨η,hη,0,ε,le_rfl,hε,hf,fun j hj => hs j hj (by tauto)⟩

end PL01.Family.Coin.Fixed.Core.Star
