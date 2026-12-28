import Papers.BankBand
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

/-- The common numerator of both errors is an even fourth power. -/
lemma radical (hw : 0 < w) (hn : 0 < x) (hg : 0 ≤ g) (he : g^2*x=w) :
    w*eR w x/pR w x ≤ g ∧ g ≤ pR w x/(x*eR w x) := by
  have hp : g*(x*eR w x) ≤ pR w x := by
    rw [← he,eR,pR]
    linear_combination sq_nonneg (x*(4-5*g)^2)
  refine ⟨(div_le_iff₀ (ppos hw hn)).mpr ?_, (le_div_iff₀ (mul_pos hn (epos hw hn))).mpr hp⟩
  calc
    _ = g*(g*(x*eR w x)) := by rw [← he];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hg

def price (q ℓ y h r g a : ℝ) :=
  (1+ℓ*h)*g*(gg q y*ww q y*r+wc q ℓ y*a)+cc q ℓ y*(1-q)*h

def baseL (q ℓ y : ℝ) := (fz q ℓ/pz q ℓ+ft q ℓ y/pt q ℓ y)/2
def baseH (q ℓ y : ℝ) := pm q ℓ y/fm q ℓ y

lemma unpackL (D : Box q ℓ y) (h : ℝ) :
    lowL q ℓ y h = price q ℓ y h (nn q ℓ y*(ft q ℓ y/pt q ℓ y))
      (fz q ℓ/pz q ℓ) (baseL q ℓ y)*denL q ℓ y := by
  have hz := D.pzp
  have ht := D.ptp
  unfold lowL price baseL denL vg
  field_simp

lemma unpackH (D : Box q ℓ y) (h : ℝ) :
    lowH q ℓ y h = price q ℓ y h (nn q ℓ y*(ft q ℓ y/pt q ℓ y))
      (fz q ℓ/pz q ℓ) (baseH q ℓ y)*denH q ℓ y := by
  have hz := D.pzp
  have ht := D.ptp
  have hm := D.fmp
  unfold lowH price baseH denH vg
  field_simp

end PL01.Family.PG.Transfer.Seed.Bank.Cert
