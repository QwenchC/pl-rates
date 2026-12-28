import Papers.BankChord
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

def bank (B : Seed p ℓ β L) (b t : ℝ) :=
  gamma ℓ B.z*(R ℓ t*B.F t)+(b-t)*Q B.S B.F t

lemma drift (ht : t∈B.arcSet) (hg : 3/5≤gamma ℓ B.z) (hb : 0<b) (hu : b≤1/B.z) :
    ∃ d,HasDerivAt (bank B b) d t ∧ d≤0 := by
  have hi := B.run.inside_arc ht
  have h := (B.run.rfd hi).const_mul (gamma ℓ B.z)
  refine ⟨_,h.add (((hasDerivAt_id' t).const_sub b).mul (B.run.dQ hi)),?_⟩
  have h1 : (b-t)*t≤gamma ℓ B.z*R ℓ t := by
    rcases le_total 0 t with hh|hh
    · linarith only [cant ht hg,show 1/B.z*t=t/B.z by ring,mul_le_mul_of_nonneg_right hu hh]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hh.trans hb.le)) hh).trans
      (mul_pos (gp B.run.lt B.run.right) (Rp B.run.lt hi)).le
  have h2 := Orbit.gamma_min B.run.lt B.run.ht ht
  have e := Orbit.gamma_R B.run.lt hi
  have h3 : gamma ℓ B.z/gamma ℓ t≤1 := (div_le_one (gp B.run.lt hi)).mpr h2
  have h4 : (b-t)*t/w t≤gamma ℓ B.z/gamma ℓ t := by
    rw [div_le_div_iff₀ (wpos hi) (gp B.run.lt hi),← e]
    linarith only [mul_le_mul_of_nonneg_right h1 (gp B.run.lt hi).le]
  have h5 := Q_nn ht
  rw [Q] at h5
  have h6 := mul_nonneg (sub_pos.mpr B.run.hu).le (B.run.nn t ht).1
  rw [Q]
  linear_combination (B.S t-t*B.F t)*h3+((1-p)*B.S t)*h4

lemma endpoint (B : Seed p ℓ β L) (hg : 3/5≤gamma ℓ B.z) (hb : 0<b) (hu : b≤1/B.z) :
    bank B b B.z≤bank B b (-B.z) := by
  have h (t : ℝ) (ht : t∈B.arcSet) := drift ht hg hb hu
  apply neg_le_neg_iff.mp
  refine increase (u:=fun t => -bank B b t) B.span.le ?_ ?_
  · intro t ht
    obtain ⟨_,he,_⟩ := h _ ht
    exact he.neg.continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨_,he,hz⟩ := h _ (Ioo_subset_Icc_self ht)
  exact ⟨_,he.neg,neg_nonneg.mpr hz⟩

lemma travel (B : Seed p ℓ β L) (hg : 3/5≤gamma ℓ B.z) :
    w B.z*B.F B.z≤(1+B.z^2)*B.F (-B.z)+2*B.z*B.S (-B.z) ∧
    w B.z*B.S B.z≤(1+B.z^2)*B.S (-B.z)+2*B.z*B.F (-B.z) := by
  have hz := B.run.hz
  have h1 := endpoint B hg hz ((le_div_iff₀ hz).mpr (by linarith only [zp B]))
  have h2 := endpoint B hg (one_div_pos.mpr hz) le_rfl
  simp only [bank,Q,R_even,← mul_assoc,Orbit.gamma_R B.run.lt B.run.right] at h1 h2
  constructor
  · rw [w] at h1 ⊢
    linarith only [h1]
  rw [w] at h2 ⊢
  field_simp at h2
  linarith only [h2]

end PL01.Family.PG.Transfer.Seed.Bank
