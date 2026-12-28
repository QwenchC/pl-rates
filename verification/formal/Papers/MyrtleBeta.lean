import Papers.MyrtleTestCore
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {M : Way} {c a t s : ℝ} {b : Bool}
namespace Way

lemma fund (H : Y.Good) (T : (Y.row false).Root)
    (h₀ : M.lift Y a 0=Y.s)
    (hb : Y.s=0 ∨ HasDerivAt (fun v => (M.path Y v).balance (Y.row false) (M.lift Y a v)) 0 0)
    (h : meritTest Y M a t) : (M.row Y t).Funded (M.lift Y a t) := by
  rcases h with hr|hc
  · exact .inl ((M.linked H false).rise H T h₀ (M.diff Y a) hb hr)
  exact .inr ⟨hc.1,hc.2.le⟩

lemma beta_safe (H : Y.Good) (T : (Y.row false).Root) (hs : Y.s=0)
    (hM : M=plain ∨ ∃ c,M=early c) (ha : 0≤a)
    (h : ∀ t∈Icc (0:ℝ) 1,betaTest Y M a t) :
    feasible Y M a := by
  intro t ht
  have hh := h t ht
  have hz : M.lift Y a 0=Y.s := by
    rcases hM with rfl|⟨c,rfl⟩
    · exact start (M:=plain) rfl Y a
    rw [hs]
    simp [early,lift,dist]
  have hu : 0≤M.lift Y a t := by
    rcases hM with rfl|⟨c,rfl⟩
    · change 0≤Y.s+a*(Y.x*t)
      rw [hs]
      exact add_nonneg le_rfl (mul_nonneg ha (mul_nonneg H.x0.le ht.1))
    exact early_sign H ha ht
  rcases hM with rfl|⟨c,rfl⟩
  · rcases hh with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    have hn := (sub_pos.mp h₆).le
    obtain ⟨he,hm,hf⟩ := extract (Y:=Y) (R:=plain.step Y t) (s:=plain.lift Y a t)
      (q:=meritTest Y plain a t ∧ feeTest (plain.row Y t) (plain.lift Y a t)) ⟨h₁,h₂,h₃,h₄,h₅,h₇⟩
    exact ⟨he.valid,charge_ready H he hn (fund H T hz (.inl hs) hm) hf hu⟩
  obtain ⟨he,hm,hf⟩ := extract (Y:=Y) (R:=(early c).step Y t)
    (s:=(early c).lift Y a t) (q:=meritTest Y (early c) a t ∧
      feeTest ((early c).row Y t) ((early c).lift Y a t)) hh
  exact ⟨he.valid,charge_ready H he (order H ht) (fund H T hz (.inl hs) hm) hf hu⟩
end Way

end PL01.Family.TwoQuery.Slate.Motion
