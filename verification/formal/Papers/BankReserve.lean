import Papers.BankSlope
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave
open Cert
namespace Node
variable (N : Node B t q y)
include N

def reserve (B : Seed p ℓ β L) (t q y : ℝ) :=
  gamma ℓ B.z*(R ℓ t*(gg q y*n ℓ t*B.U B.tiltMap t))/B.F (-B.z)

lemma reserve_id : reserve B t q y*B.F (-B.z)=
    gamma ℓ B.z*(gg q y*ww q y*R ℓ t*P ℓ B.S B.F t+cc q ℓ y*B.z*(R ℓ t*B.S t)) := by
  have he : B.tiltMap t=B.z*(8*(1+y)/gg q y) := by rw [N.hq,N.hy];rfl
  have hn := npos B.run.lt N.it
  have hg := N.box.gp
  rw [reserve,div_mul_cancel₀ _ B.fp.ne',U,rv,rwgt,he,cc,N.we,N.ne,P]
  field_simp
  linear_combination -gamma ℓ B.z*R ℓ t*gg q y*w t*ℓ*B.S t*N.ty

lemma price_id (a : ℝ) : Cert.price q ℓ y (height B) (R ℓ t) (gamma ℓ B.z) a*B.F (-B.z)=
    gamma ℓ B.z*((gg q y*ww q y*R ℓ t+wc q ℓ y*a)*Mirror.origin B+
      cc q ℓ y*B.z*(R ℓ B.z*B.S (-B.z))) := by
  rw [Cert.price,head,← N.gz]
  linear_combination cc q ℓ y*gamma ℓ B.z*R ℓ B.z*height_eq B

lemma link (a : ℝ) :
    wc q ℓ y*a=cc q ℓ y*B.z*((t+B.z)*a) := by
  rw [wc,N.tz,N.hq]
  ring

lemma from_left (hc : 0≤cc q ℓ y) :
    Cert.price q ℓ y (height B) (R ℓ t) (gamma ℓ B.z) ((gamma ℓ B.z+gamma ℓ t)/2) ≤
      reserve B t q y := by
  have hz := B.run.hz
  have hg := N.box.gp
  have hw := N.box.wp
  have hr := Rp B.run.lt N.it
  apply le_of_mul_le_mul_right _ B.fp
  rw [N.price_id,N.reserve_id,N.link]
  apply mul_le_mul_of_nonneg_left _ (gp B.run.lt B.run.right).le
  have he : Mirror.origin B ≤ P ℓ B.S B.F t := B.run.end_P N.ht
  linear_combination gg q y*ww q y*R ℓ t*he +
    cc q ℓ y*B.z*avg_lower N.box.lnn N.kind N.ht

lemma from_right (hc : cc q ℓ y≤0) :
    Cert.price q ℓ y (height B) (R ℓ t) (gamma ℓ B.z) (gamma ℓ ((t-B.z)/2)) ≤
      reserve B t q y := by
  have hz := B.run.hz
  have hm := B.run.inside_arc (mid_in N.ht)
  have hf := N.floor_pos (gp B.run.lt hm).le (Cutoff.gamma_le B.run.lt hm)
  have hneg := neg_nonneg.mpr hc
  apply le_of_mul_le_mul_right _ B.fp
  rw [N.price_id,N.reserve_id]
  apply mul_le_mul_of_nonneg_left _ (gp B.run.lt B.run.right).le
  have he : Mirror.origin B ≤ P ℓ B.S B.F t := B.run.end_P N.ht
  have h := mul_le_mul_of_nonneg_left he hf
  rw [N.link] at h ⊢
  linear_combination h+(-cc q ℓ y)*B.z*avg_upper N.box.lnn N.kind N.ht

end Node

end PL01.Family.PG.Transfer.Seed.Bank
