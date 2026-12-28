import Papers.NettleEnd
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {t s u v x : ℝ} {b : Bool}
namespace Slide
variable (H : Y.Good)
include H

lemma orig (off : Bool) : path Y 0 0=origin (Y.row off) := (linked H off).along.root
lemma initial (T : (Y.row off).Root) : act Y 0 0=Y.d := by
  rw [act,orig H off]
  change (origin (Y.row off)).paid (Y.row off)=(Y.row off).d
  rw [Node.Good.keep (by rw [Seed.t,Seed.τ T];exact T.before.le)
    (by rw [Seed.β,Seed.l T];exact T.order),Seed.d T]
lemma initialFee (T : (Y.row off).Root)
    (h : bill Y.z Y.W (Y.row off).R=(Y.row off).F₂) : Enough Y Y.x := by
  have he := firstWidth H (left_mem_Icc.mpr H.xB.le) off
  rw [h] at he
  exact he.trans (sub_nonneg.mp T.match₂)

lemma gammaBill (hk : Y.k≤Y.alpha) :
    bill Y.z Y.W (Y.row true).R=(Y.row true).F₂ := by
  have ht : (Y.row true).R=Pattern.reach Y.W Y.κ := (H.cap_end hk).symm
  rw [ht,bill_end (k:=Y.κ) H.z H.W ⟨sqrt_nonneg _,(H.cap_lt hk).le⟩]
  change _=Pattern.f₂ Y.z Y.W Y.κ Y.alpha Y.alpha
  simp [Pattern.f₂]
lemma betaBill (T : (Y.row false).Root) (hs : Y.s=0) :
    bill Y.z Y.W (Y.row false).R=(Y.row false).F₂ := by
  have hk : Y.alpha≤Y.k := T.long.trans_eq (H.L_start hs)
  have hw : Pattern.reach 1 Y.k=Y.W := Seed.width T
  change bill _ _ (Pattern.reach 1 Y.alpha)=Pattern.f₂ Y.z Y.W Y.s Y.L Y.alpha
  rw [H.L_start hs,hs]
  exact bill_second H.z H.W ⟨H.alpha.le,hk⟩ hw

lemma tail_ref (T : (Y.row off).Root) (li : bill Y.z Y.W (Y.row off).R=(Y.row off).F₂)
    (ht : tested Y 0) : tail (Y.row off) Y.d := by
  have hr := end_reached H T (le_refl (0:ℝ)) (by simpa using H.xB.le)
    (by rw [add_zero];exact initialFee H T li) ht
  rwa [initial H T] at hr

theorem gamma_end (T : (Y.row true).Root) (hk : Y.k≤Y.alpha) (hp : proofG Y) :
    tail (Y.row true) Y.d :=
  tail_ref H T (gammaBill H hk) (testedG H T hk hp)

theorem beta_end (T : (Y.row false).Root) (hs : Y.s=0) (hp : proofB Y) :
    tail (Y.row false) Y.d :=
  tail_ref H T (betaBill H T hs) (testedB H T hs hp)
end Slide

end PL01.Family.TwoQuery.Slate.Motion
