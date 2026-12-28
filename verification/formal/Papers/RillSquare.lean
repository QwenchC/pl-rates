import Papers.RillApply
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable {D : Batch} (F : D.Beam r v)

namespace Beam
variable (I : Tag)

lemma complete (s t : ℝ) :
    2*(s*F.wP I+t*F.wQ I)≤F.wSq+s^2*D.radius I ^2+t^2*D.qSq I+2*s*t*D.product I := by
  have hp : Near (D.perp I ⬝ D.perp I) (D.radius I ^2) := by
    rw [dot_sq];exact (D.radius_lim I).pow 2
  have h₀ := F.motion_lim (D.safe r)
  have h₁ : Near (F.drift ⬝ D.perp I) (F.wP I) := (h₀.dot (D.perp_lim I)).near
  have h₂ : Near (F.drift ⬝ D.vecQ I) (F.wQ I) := (h₀.dot (D.vecQ_lim I)).near
  have hv := (((F.sq_w.add (((const s).pow 2).mul hp)).add
      (((const t).pow 2).mul (D.q_sq_lim I))).add
      (((two.mul (const s)).mul (const t)).mul (D.prod_lim I))).sub
      (two.mul (((const s).mul h₁).add ((const t).mul h₂)))
  apply sub_nonneg.mp
  apply hv.nn
  have he := dot_nn (F.drift-s • D.perp I-t • D.vecQ I)
  simp only [dot_sub,sub_dot,smul_left,smul_right,dot_sym F.drift (D.vecQ I),
    dot_sym F.drift (D.perp I),dot_sym (D.vecQ I) (D.perp I)] at he ⊢
  linear_combination he

lemma eliminate :
    F.wP I+F.wQ I/W-a*D.product I-a*D.qSq I/(2*W) ≤
    β*D.radius I ^2+F.wSq/(2*a*W) := by
  have he := F.complete I (a*W) a
  have h : β=a*W/2 := by rw [β,aW]
  have ha := ap
  have hw := wp
  rw [h]
  field_simp
  linarith only [he]

def overhead := F.sB+(F.sC+a*D.ell₂)/W+F.wSq/(2*a*W)+D.refund

lemma overhead_nn : 0≤F.overhead := by
  have hc := F.snC
  have hb := F.snB
  have ha := ap
  have hw := wp
  have he := D.ell₂_nn
  have h₁ := D.refund_nn
  rw [overhead,wSq]
  positivity

lemma target : D.law I.idx≤D.principal I+F.overhead+β*D.radius I ^2+I.idx*F.sA := by
  rw [overhead]
  linarith only [D.noise_le I,F.before_square I,F.eliminate I]

lemma source (t : ℝ) : -β*D.radius (bend t)^2≤D.principal (bend t)+F.overhead := by
  have h := F.target (bend t)
  rw [Tag.idx_b,D.zero_law] at h
  linarith only [h]
end Beam
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
