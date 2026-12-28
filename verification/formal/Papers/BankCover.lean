import Papers.BankPlots
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

structure Band (q ℓ : ℝ) : Prop where
  hq : 0 < q
  tq : q < 1
  hl : 3/4 ≤ ℓ
  tl : ℓ < 1
  corner : 7/8 ≤ q → 1-ℓ ≤ 2*(1-q)

def arg (q y : ℝ) := (1+q)*(1+y)/(2*(1+q*y))

def ClearAt (q ℓ y h m w : ℝ) : Prop :=
  0 ≤ w ∧ nRaw q ℓ y m*denL q ℓ y ≤ dRaw q ℓ y m*lowL q ℓ y h*w ∧
    nRaw q ℓ y m*denH q ℓ y ≤ dRaw q ℓ y m*lowH q ℓ y h*w

def Cover (q ℓ h m k : ℝ) : Prop :=
  ∃ (P J : ℝ → ℝ), Continuous P ∧ (∀ s, HasDerivAt J (P s) s) ∧ J 1-J 0 ≤ k ∧
    ∀ y∈Icc (-1:ℝ) 1, ClearAt q ℓ y h m (P (arg q y))

lemma unsign (hb : 0 < b) (ha : a=w*b) (hw : 0 ≤ w)
    (hl : 0 ≤ signL q ℓ y h m a b) (hu : 0 ≤ signH q ℓ y h m a b) :
    ClearAt q ℓ y h m w := by
  rw [signL,ha,← mul_assoc] at hl
  rw [signH,ha,← mul_assoc] at hu
  exact ⟨hw,le_of_mul_le_mul_right (sub_nonneg.mp hl) hb,
    le_of_mul_le_mul_right (sub_nonneg.mp hu) hb⟩

lemma arg_pos (hq : 0 < q) (ht : q < 1) (hy : y∈Icc (-1:ℝ) 1) :
    0 < 1+q*y := by nlinarith only [hq,ht,hy.1]

lemma coords (hq : 0 < q) (ht : q < 1) (hy : y∈Icc (-1:ℝ) 1) :
    0 < 2*(1+q*y) ∧ 0 ≤ arg q y ∧ 0 ≤ 1-arg q y ∧
    (1+q)*(1+y)=arg q y*(2*(1+q*y)) ∧
    (1-q)*(1-y)=(1-arg q y)*(2*(1+q*y)) := by
  have hp := mul_pos (by norm_num : (0:ℝ)<2) (arg_pos hq ht hy)
  have he : (1+q)*(1+y)=arg q y*(2*(1+q*y)) := (div_mul_cancel₀ _ hp.ne').symm
  have hf : (1-q)*(1-y)=(1-arg q y)*(2*(1+q*y)) := by rw [sub_mul 1 (arg q y),← he];ring
  refine ⟨hp,?_,?_,he,hf⟩
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith [hy.1])) hp.le
  apply nonneg_of_mul_nonneg_left _ hp
  rw [← hf]
  exact mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hy.2)

lemma param (ha : a ≤ q) (hb : q ≤ a+b) (hp : 0 < b) :
    ∃ x∈Icc (0:ℝ) 1, q=a+b*x := by
  refine ⟨(q-a)/b,⟨div_nonneg (sub_nonneg.mpr ha) hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  rw [mul_div_cancel₀ _ hp.ne'];ring

lemma Band.small (D : Band q ℓ) : ∃ r∈Icc (0:ℝ) 1, ℓ=1-1/4*r := by
  exact ⟨4*(1-ℓ),⟨by linarith [D.tl],by linarith [D.hl]⟩,by ring⟩

lemma Band.large (D : Band q ℓ) (hq : 7/8 ≤ q) :
    ∃ r∈Icc (0:ℝ) 1, ℓ=1-2*r*(1-q) := by
  have ht := sub_pos.mpr D.tq
  have hp : 0 < 2*(1-q) := by positivity
  refine ⟨(1-ℓ)/(2*(1-q)),⟨div_nonneg (sub_nonneg.mpr D.tl.le) hp.le,
    (div_le_iff₀ hp).mpr (by linarith [D.corner hq])⟩,?_⟩
  field_simp
  ring

end PL01.Family.PG.Transfer.Seed.Bank.Cert
