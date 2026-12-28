import Papers.ReturnFormula
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

open Cutoff
namespace Bend
variable (Z : Polys.Zone (B.z^2) (t/B.z) ℓ)
include Z

omit Z in
lemma w_eq (B : Seed p ℓ β L) (t : ℝ) : Polys.W (B.z^2) (t/B.z)=w t := by
  have := B.run.hz
  unfold Polys.W w
  field_simp
omit Z in
lemma n_eq (B : Seed p ℓ β L) (t : ℝ) : Polys.nu (B.z^2) (t/B.z) ℓ=n ℓ t := by
  have := B.run.hz
  unfold Polys.nu n
  field_simp
lemma formula : Ω p ℓ B.tiltMap t=Polys.Om (B.z^2) (t/B.z) ℓ p := by
  rw [Ω,(der Z).deriv,Polys.Om,w_eq,n_eq,tiltMap,rwgt]
  have h := B.run.hz
  ring_nf
  field_simp

lemma omega : 0≤Ω p ℓ B.tiltMap t := by
  rw [formula Z]
  have h := (Polys.polynomial_signs Z).omega
  have hs := div_nonneg (mul_nonneg (sub_nonneg.mpr B.run.gap.le) Z.wpos.le) Z.npos.le
  rw [Polys.Om] at h ⊢
  change 0≤(p-ℓ)*Polys.W (B.z^2) (t/B.z)/Polys.nu (B.z^2) (t/B.z) ℓ at hs
  linear_combination h+hs

omit Z in
lemma price_eq (B : Seed p ℓ β L) (t : ℝ) :
    B.z*B.term B.tiltMap t=Polys.Bbar (B.z^2) (t/B.z) B.lineFactor := by
  have := B.run.hz
  have := B.vp'
  rw [term,tiltMap,Polys.Bbar,lineFactor]
  field_simp

lemma beta_eq :
    B.bulk B.tiltMap t=Polys.Jone (B.z^2) (t/B.z) ℓ p B.lineFactor := by
  rw [bulk,formula Z,tiltMap,rwgt,Polys.Jone,w_eq,n_eq,← price_eq,lineFactor]
  have := B.run.hz
  field_simp

lemma angle (h : t∈B.arcSet) : B.tiltMap t*B.term B.tiltMap t+
    (1-t/B.v)*Ω p ℓ B.tiltMap t≥0 := by
  have he := (tip Z h).le
  have h1 : 0≤B.term B.tiltMap t := add_nonneg (sub_nonneg.mpr (high Z h))
    (div_nonneg he B.vp'.le)
  have h2 : t/B.v≤1 := (div_le_iff₀ B.vp').mpr (by rw [one_mul];exact h.2.trans B.hv)
  exact add_nonneg (mul_nonneg (low Z) h1) (mul_nonneg (sub_nonneg.mpr h2) (omega Z))
end Bend
end Seed
end PL01.Family.PG.Transfer
