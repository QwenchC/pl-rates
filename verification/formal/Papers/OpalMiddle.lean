import Papers.OpalDouble
import Papers.OpalFirst
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

namespace Chart
def Working (X : Chart) : Prop := X.Root ∧ (X.g=0 ∨ X.β<X.l)
lemma Working.strict {X : Chart} (h : X.Working) : h.1.fit.strictContact := h.2
end Chart
namespace Beta
def shape (e : ℝ) := (Runs.common path e).row false
lemma domain (h : x∈Icc Gamma.mark mark) :
    x∈Icc (3694/16384:ℝ) (6390/16384) :=
  ⟨JoinTwo.crosses.inside.1.trans h.1,h.2.trans atMark.inside.2⟩
theorem solve (h : x∈Icc Gamma.mark mark) : (shape x).Working := by
  have ht := domain h
  have hv := regular ht
  have hu := JoinTwo.crosses.after ht h.1
  have hm := atMark.before ht h.2
  rw [Pi.neg_apply,neg_nonpos] at hm
  exact ⟨hv.root (by linarith [ht.1]) hu hm,
    .inr (sub_pos.mp (show 0<(atE path x).post from hv.post_pos))⟩
end Beta

namespace Alpha
def shape (e : ℝ) := (atE path e).row false
lemma domain (h : x∈Icc Beta.mark 1) : x∈Icc (6387/16384:ℝ) (16384/16384) :=
  ⟨JoinOne.crosses.inside.1.trans h.1,h.2.trans (by norm_num)⟩
theorem solve (h : x∈Icc Beta.mark 1) : (shape x).Working := by
  have ht := domain h
  have hv := regular ht
  exact ⟨hv.root (by linarith [ht.1]) (JoinOne.crosses.after ht h.1),
    .inr (sub_pos.mp (show 0<(atE path x).post from hv.post_pos))⟩
end Alpha
theorem sameFirst : Beta.shape Beta.mark=Alpha.shape Beta.mark := by
  unfold Beta.shape Alpha.shape Beta.Runs.common Alpha.atE
  rw [JoinOne.same]

namespace Gamma
def shape (e : ℝ) := (Runs.common path e).row true
lemma domain (h : x∈Icc Delta.mark mark) :
    x∈Icc (1816/16384:ℝ) (3696/16384) := by
  have hi := Delta.window
  norm_num [thirdL,thirdR,Pin.val,mem_Ioo] at hi
  exact ⟨by linarith [h.1],h.2.trans atMark.inside.2⟩
theorem solve_if (h : x∈Icc Delta.mark mark) (hp : 0≤readpost x) : (shape x).Working := by
  have ht := domain h
  have hv := regular ht
  have hm := atMark.before ht h.2
  rw [Pi.neg_apply,neg_nonpos] at hm
  exact ⟨hv.root (by linarith [ht.1]) hp hm,.inl rfl⟩
end Gamma

end PL01.Family.TwoQuery.Slate
