import Papers.MapleFirst
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {P : Node} {F : ℝ → Node}
namespace Node.Good
variable (H : X.Root) (G : P.Good X.z)
include H G

omit H in
lemma stop (he : P.x=P.B) : P.τ=0 := by
  rw [Node.τ,he,div_self G.pos.ne',sub_self,zero_div]
omit H in
lemma top (he : P.x=P.B) (ht : 0≤P.t) : P.trimmed X.z=0 := by
  rw [Node.trimmed,G.stop he,clipped_cut ht,mul_zero,zero_mul]
lemma end_step (he : P.x=P.B) (ht : 0≤P.t) : P.paid X=Pattern.scale X.a X.R P.r-P.x := by
  rw [Node.paid,G.top he ht,zero_div,add_zero,G.scale H]
omit H in
lemma baseWidth (he : P.x=P.B) : Pattern.width P.k=P.b := by
  have hl := G.free.landing (G.ellipse.trans he.symm)
  exact (sq_eq_sq₀ G.free.side.le G.b.le).mp (hl.target.symm.trans (he.trans G.b2.symm))

lemma dock (he : P.x=P.B) (ht : 0≤P.t) (hl : P.β≤P.l X.z)
    (hr : P.r≤X.R) (hq : P.before X)
    (hm : (1-P.x)*bill (1/P.k) 1 X.R≤P.room X (P.paid X)) :
    Docked X.a X.R X.z X.terminalRadius (1+P.paid X) := by
  have hb := reach_le G.b P.β
  have hc : X.q≤P.r^2/2-bill X.z (Pattern.width P.k) P.r := by
    rw [G.baseWidth he,G.r2,← (show _=X.q from hq)]
    exact sub_le_sub_left (bill_compare H.height G.b G.tail hl) _
  rw [← G.room H] at hm
  exact G.free.dock H.pos ⟨(reach_pos one_pos _).le,reach_le one_pos _⟩
    ⟨G.r.le,hr⟩ (hb.trans_eq (G.baseWidth he).symm) (G.ellipse.trans he.symm)
    (G.end_step H he ht) hm hc H.last_cost

omit H in
lemma first_cap {d : ℝ} (hf : bill X.z (Pattern.width P.k) X.R≤X.R2/2-X.q)
    (h : (1-P.x)*bill (1/P.k) 1 X.R≤P.room X d) : P.first X d :=
  ⟨_,_,_,G.free.first (R:=X.R) ⟨(reach_pos one_pos _).le,reach_le one_pos _⟩,h,hf⟩
end Node.Good

end PL01.Family.TwoQuery.Slate.Motion
