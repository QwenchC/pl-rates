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

lemma gamma_fund (H : Y.Good) (T : (Y.row true).Root) (hk : Y.k≤Y.alpha)
    (D : ((early c).row Y t).Proper) (h :
       let F := (early c).row Y
       let q := (early c).lift Y a
       let P := F t
       (P.cap (q t)<0 ∧ Plane.Rise (fun v => (F v).free) t) ∨
       0<P.merit (q t) ∨ (0<P.lifted (q t) ∧ Plane.Rise (fun v => (F v).compare (q v)) t)) :
    ((early c).row Y t).Funded ((early c).lift Y a t) := by
  have N := (early c).linked H true
  have hs : (early c).lift Y a 0=0 := by simp [lift,early,dist]
  rcases h with ⟨hc,hf⟩|hm|⟨hu,hr⟩
  · exact .inr ⟨hc,N.rise_free H T hf⟩
  · exact .inl hm.le
  have he := N.rise_compare H T hs ((early c).diff Y a) hr
  let q := (early c).lift Y a t
  let P := (early c).row Y t
  change 0≤P.compare q at he
  rw [D.compare H true hu] at he
  rcases lt_or_ge (P.cap q) 0 with h₁|h₁
  · right
    refine ⟨h₁,?_⟩
    rw [D.free H true]
    exact D.good.omit_fee T hk he
  left
  rw [D.merit H true]
  rw [Sample.Proper.cap,sub_nonneg] at h₁
  exact D.good.replace T hk he h₁

lemma gamma_safe (H : Y.Good) (T : (Y.row true).Root) (hk : Y.k≤Y.alpha)
    (ha : 0≤a) (h : ∀ t∈Icc (0:ℝ) 1,gammaTest Y (early c) a t) :
    feasible Y (early c) a := by
  intro t ht
  obtain ⟨hh,hm,hf⟩ := extract (h t ht)
  have hd := hh.valid.proper H
  exact ⟨hh.valid,charge_ready H hh (order H ht) (gamma_fund H T hk hd hm) hf
    (early_sign H ha ht)⟩
end Way

end PL01.Family.TwoQuery.Slate.Motion
