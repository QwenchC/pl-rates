import Papers.NoiseFinite
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}

def budget (c : ℝ) := 2*C+c*B
def scaleT (c : ℝ) := 8*budget c/κ

lemma below_square (x : ℝ) : x≤1+x^2 := by nlinarith only [sq_nonneg (x-1/2)]
lemma cpos : 0<C := div_pos (mul_pos (mul_pos (by norm_num) lp) rpos) (by norm_num)

namespace Part
variable (F : Part c J A)
include F

lemma nnT : 0≤A.T := (by positivity : 0≤A.root^4).trans F.bound

lemma anchor : κ*A.T ≤ 4*A.fee := by
  have hu : uses J (1/2) := Or.inl rfl
  have hv : (1/2:ℚ)∈Ioo (0:ℚ) 1 := by norm_num
  have h1 := F.rate _ hu hv
  have h2 := F.tip _ hu hv
  have h3 := F.floor _ hu hv
  simp only [Plan.bend,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h1 h2 h3
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right au.le (sq_nonneg (A.turn (1/2)).r)]

lemma revenue (hc : 0≤c) : score c A + A.fee/2 + A.α ≤ budget c := by
  have h₀ : 1≤2*a := by nlinarith only [aa,ap]
  have ht : g₀*A.root^4≤4*A.fee := by
    have hg : g₀≤κ := by unfold g₀;linarith only [mul_pos kp ap]
    exact (mul_le_mul hg F.bound (by positivity) kp.le).trans F.anchor
  have h1 := disk_le F.disk hc
  unfold score budget gain B
  linarith only [ht,tangent (A.root/2),h1,mul_le_mul_of_nonneg_right h₀ F.extra]

lemma size (hc : 0≤c) (hs : 0≤ score c A) :
    A.root∈Icc (0:ℝ) (2+scaleT c) ∧ A.T∈Icc (0:ℝ) (scaleT c) ∧
    A.fee∈Icc (0:ℝ) (2*budget c) ∧ A.α∈Icc (0:ℝ) (budget c) ∧
    A.U∈Icc (-c) c ∧ A.Xc∈Icc (-c) c := by
  have hf : A.fee≤2*budget c := by linarith only [F.revenue hc,hs,F.extra]
  have ht : A.T≤ scaleT c := by
    rw [scaleT,le_div_iff₀ kp]
    linarith only [F.anchor,hf]
  have hr : A.root^2≤1+A.root^4 := by linarith only [below_square (A.root^2)]
  have hu : |A.U|≤c := le_of_sq_le_sq (by rw [sq_abs];linarith only [F.disk,sq_nonneg A.Xc]) hc
  have hx : |A.Xc|≤c := le_of_sq_le_sq (by rw [sq_abs];linarith only [F.disk,sq_nonneg A.U]) hc
  exact ⟨⟨F.root,by linarith only [below_square A.root,hr,F.bound,ht]⟩,⟨F.nnT,ht⟩,⟨F.cost,hf⟩,
    ⟨F.extra,by linarith only [F.revenue hc,hs,F.cost]⟩,abs_le.mp hu,abs_le.mp hx⟩
end Part

lemma part_bdd (hc : 0≤c) (J : Finset ℚ) : BddAbove (partialValues c J) := by
  refine ⟨budget c,?_⟩
  rintro _ ⟨A,F,rfl⟩
  linarith only [F.revenue hc,F.cost,F.extra]

lemma part_live (hc : 0≤c) (J : Finset ℚ) : (partialValues c J).Nonempty :=
  ⟨_,_,(idle_ok hc).part J,rfl⟩

lemma upper_mono (hc : 0≤c) : Antitone (upperValue c) := by
  intro J K h
  refine csSup_le (part_live hc K) ?_
  rintro _ ⟨A,F,rfl⟩
  exact le_csSup (part_bdd hc J) ⟨_,F.less h,rfl⟩

lemma from_above (hc : 0≤c) (J : Finset ℚ) : H c ≤ upperValue c J :=
  H_bound hc fun _ F => le_csSup (part_bdd hc J) ⟨_,F.part J,rfl⟩

end PL01.Family.Coin.Noise
