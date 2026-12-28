import Papers.MapleLock
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

namespace Node
def room (P : Node) (X : Chart) (d : ℝ) := X.a*(P.S X-d*P.x-P.B)
def first (P : Node) (X : Chart) (d : ℝ) :=
  Affordable P.x P.y X.z X.R (P.room X d) (X.R2/2-X.q)
def showAt (P : Node) (X : Chart) (d : ℝ) := Available X.a X.R P.r d P.x P.y X.z X.q
def Released (P : Node) (X : Chart) := P.S X-P.x+(1-P.x/P.B)*P.J₂ X.z/X.a
end Node
variable {P : Node} {F : ℝ → Node}
namespace Node.Good
variable (H : X.Root) (G : P.Good X.z)
include H G

lemma scale : Pattern.scale X.a X.R P.r=P.S X := by
  rw [Pattern.scale,H.Rsq,G.r2,Node.S]
lemma room (d : ℝ) : capacity X.a X.R P.r d P.x P.y=P.room X d := by
  rw [capacity,G.scale H,G.ellipse,Node.room]
lemma step_max (ht : P.τ≤P.t) (hb : P.x≤P.B) (hl : P.β≤P.l X.z) :
    P.paid X≤P.Released X := by
  have he := (G.side_of hb).price ht G.tail hl
  rw [G.b2] at he
  exact add_le_add_right (div_le_div_of_nonneg_right he H.pos.le) _
omit H G in
lemma keep (ht : P.t≤P.τ) (hl : P.β≤P.l X.z) : P.paid X=P.d X := by
  rw [Node.paid,Node.d,Node.trimmed,clipped_keep ht hl]
  rfl
lemma available (hb : P.x≤P.B) (ht : 0≤P.t) (hl : P.β≤P.l X.z)
    (hq : P.before X) (h : P.first X (P.paid X)) :
    P.showAt X (P.paid X) := by
  obtain ⟨T,hT⟩ := (G.side_of hb).realize ht G.tail hl
  have he : P.r^2/2-X.q=P.J₂ X.z := by rw [G.r2,← (show _=X.q from hq),sub_sub_cancel]
  refine ⟨?_,P.trimmed X.z,T,?_,?_⟩
  · rw [G.room H,H.Rsq];exact h
  · rw [he];exact hT
  rw [G.scale H];rfl

lemma take (ht : P.t∈Icc (0:ℝ) P.τ) (hb : P.x≤P.B) (hl : P.β≤P.l X.z)
    (hq : P.before X) (h : P.first X (P.d X)) :
    P.showAt X (P.d X) := by
  rw [← keep ht.2 hl] at h ⊢
  exact G.available H hb ht.1 hl hq h

lemma cover {d : ℝ} (h : P.showAt X d) :
    Planar.covered X.a X.R X.z X.terminalRadius (1+d) :=
  Available.cover h H.pos G.y H.last_cost
end Node.Good

end PL01.Family.TwoQuery.Slate.Motion
