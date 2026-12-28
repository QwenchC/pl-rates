import Papers.MyrtleBeta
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

lemma no_transition {p : Prop} (h : transition Y M a p) : p := by
  unfold transition at h
  split at h
  · exact h.2.2
  exact h

lemma vary_safe (H : Y.Good) (T : (Y.row false).Root) (hM : M.bend=none)
    (hc : Chosen (M.bill Y) a) (h : ∀ t∈Icc (0:ℝ) 1,varyTest Y M a t) :
    feasible Y M a := by
  intro t ht
  rcases h t ht with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have hn := (sub_pos.mp h₆).le
  let P := M.row Y t
  let q := M.lift Y a t
  obtain ⟨he,hk,hm,hf⟩ := extract (Y:=Y) (R:=M.step Y t) (s:=q)
    (q:=0<P.k-Raw.alpha Y ∧ meritTest Y M a t ∧ Plane.Rise (M.bill Y a) t)
      ⟨h₁,h₂,h₃,h₄,h₅,no_transition h₇⟩
  have L := M.linked H false
  have hb := L.fixed_balance H T (start hM Y) (derivative hM Y) hc
  have hM₀ := start hM Y a
  have hp := L.price H T hM₀ (M.diff Y a).continuousAt hb hf
  have hs := fund H T hM₀ (.inr hb) hm
  rw [Raw.alpha_eq] at hk
  have hu := sub_pos.mp hk
  refine ⟨he.valid,he.valid.proper H,he.strict,he.valid.order hn,he.range,he.turn,hs,
    fun _ => hu.le,.inr hp,.inl ?_⟩
  rw [Sample.Proper.cap,sub_pos]
  exact hu.trans_le ((Sample.Proper.k _).trans_le (cornerLength_ge _ _))

lemma reduction_eq (b : Bool) :
    reduction b=coeffStep b*(reachStep b*reachStep b) := by
  cases b <;> norm_num [reduction,coeffStep,reachStep]
lemma shift_pos (b : Bool) : 0<reachStep b := by cases b <;> norm_num [reachStep]

lemma terminal (h : varyTest Y (shoulder b) a 1) :
    Y.x+reachStep b<Y.B ∧ (shoulder b).lift Y a 1≤0 := by
  have hp : 0<Y.B-Y.x-reachStep b ∧ 0<a*reachStep b-reduction b-Y.s := by
    exact ⟨h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩
  rw [reduction_eq] at hp
  simp only [shoulder,lift,dist,mul_one]
  constructor <;> linarith [hp.1,hp.2]
end Way

end PL01.Family.TwoQuery.Slate.Motion
