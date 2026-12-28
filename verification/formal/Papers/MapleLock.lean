import Papers.MapleLoose
import Papers.MapleSolve
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
namespace Along
variable {F : ℝ → Node}
variable (H : X.Root) (N : Along X F)
include H N

variable {s : ℝ → ℝ → ℝ} {a d : ℝ}
lemma lock (h₀ : ∀ u,s u 0=X.s) (hs : ∀ u,HasDerivAt (s u) (d*u) 0)
    (hc : Chosen (fun u t => (F t).balance X (s u t)) a) :
    HasDerivAt (fun t => (F t).balance X (s a t)) 0 0 := by
  apply hc.zero (b:=-(X.z*X.k*velocity X.z X.α X.k X.s (rate F Node.k) 0))
    (c:=X.z*X.k*X.k*d*m₀ 1 (cornerLength X.k X.s) X.α/(cornerLength X.k X.s)^3)
  intro u
  convert! N.balance H (h₀ u) (hs u) using 1
  unfold velocity
  ring

lemma both (hj : X.j=0) (hg : X.g≠0) (h₀ : ∀ u,s u 0=X.s)
    (hs : ∀ u,HasDerivAt (s u) (d*u) 0)
    (hc : Chosen (fun u t => (F t).balance X (s u t)) a) :
    HasDerivAt (fun t => (F t).margin X (s a t)) 0 0 ∧
    HasDerivAt (fun t => (F t).balance X (s a t)) 0 0 := by
  have hb := N.lock H h₀ hs hc
  exact ⟨N.stationary H hj hg (h₀ a) (hs a).differentiableAt (.inr hb),hb⟩
end Along

end PL01.Family.TwoQuery.Slate.Motion
