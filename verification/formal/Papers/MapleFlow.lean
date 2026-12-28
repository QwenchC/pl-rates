import Papers.MapleGood
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

variable {F : ℝ → Node} {z u : ℝ}
structure Flow (F : ℝ → Node) (u : ℝ) : Prop where
  x : ContinuousAt (fun s => (F s).x) u
  B : ContinuousAt (fun s => (F s).B) u
  β : ContinuousAt (fun s => (F s).β) u
  t : ContinuousAt (fun s => (F s).t) u

namespace Flow
variable (L : Flow F u) (G : (F u).Good z)
include L
lemma b : ContinuousAt (fun s => (F s).b) u := L.B.sqrt
lemma y : ContinuousAt (fun s => (F s).y) u := (L.B.sub (L.x.pow 2)).sqrt
end Flow

lemma angle_ct {U V W : ℝ → ℝ} (hU : ContinuousAt U u) (hV : ContinuousAt V u)
    (hW : ContinuousAt W u) : ContinuousAt (fun s => Pattern.angle (U s) (V s) (W s)) u := by
  unfold Pattern.angle
  fun_prop
lemma reach_ct {V W : ℝ → ℝ} (hV : ContinuousAt V u) (hW : ContinuousAt W u) :
    ContinuousAt (fun s => Pattern.reach (V s) (W s)) u := by
  unfold Pattern.reach
  fun_prop (disch:=positivity)

lemma price_ct {U V W Q A B : ℝ → ℝ}
    (hU : ContinuousAt U u) (hV : ContinuousAt V u) (hW : ContinuousAt W u)
    (hQ : ContinuousAt Q u) (hA : ContinuousAt A u) (hB : ContinuousAt B u)
    {T : ℝ → ℝ} (hT : ContinuousAt T u) (hp : 0<B u) :
    ContinuousAt (fun s => j₀ (U s) (V s) (W s) (Q s) (A s) (B s) (T s)) u := by
  have h₀ := angle_ct hV hW hQ
  have h₁ := angle_ct hA hB hT
  have h₂ := reach_ct hV hQ
  have h₃ := reach_ct hA hB
  have h₄ := reach_ct hA hT
  unfold j₀ Pattern.gap sag m₁
  fun_prop (disch:=positivity)

end PL01.Family.TwoQuery.Slate.Motion
