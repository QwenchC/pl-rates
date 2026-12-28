import Papers.AsterSeam
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

lemma area_split {g' h' : ℝ → ℝ} (hl : s≤b) (hr : b≤r) (h : ContinuousOn f (Icc s r))
    (he : EqOn f g' (Icc s b)) (he' : EqOn f h' (Icc b r)) :
    area s r f=area s b g'+area b r h' := by
  have hi : IntervalIntegrable f volume s b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hl];exact h.mono (Icc_subset_Icc_right hr))
  have hj : IntervalIntegrable f volume b r :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hr];exact h.mono (Icc_subset_Icc_left hl))
  rw [area,area,area,← intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_congr (show EqOn f g' (uIcc s b) from (uIcc_of_le hl).symm ▸ he),
    intervalIntegral.integral_congr (show EqOn f h' (uIcc b r) from (uIcc_of_le hr).symm ▸ he')]
namespace Seam
variable (E : Seam s b r W W' Ω Ω')
include E

lemma products (i j : Fin 3) :
    area s r (prod (glue b W W') (glue b Ω Ω') i j)=
      area s b (prod W Ω i j)+area b r (prod W' Ω' i j) := by
  apply area_split E.lhs.sorted E.rhs.sorted (E.both.product i j)
  · intro x hx
    simp only [prod,glue_l _ _ hx.2]
  intro x hx
  simp only [prod,glue_r E.eqw hx.1,glue_r E.eqo hx.1]
lemma steps (i : Fin 3) :
    area s r (step (glue b W W') (glue b Ω Ω') i)=
      area s b (step W Ω i)+area b r (step W' Ω' i) := by
  apply area_split E.lhs.sorted E.rhs.sorted (E.both.rate i)
  · intro x hx
    simp only [step,glue_l _ _ hx.2]
  intro x hx
  simp only [step,glue_r E.eqw hx.1,glue_r E.eqo hx.1]
lemma work (i : Fin 3) :
    area s r (energy (glue b W W') i)=area s b (energy W i)+area b r (energy W' i) := by
  apply area_split E.lhs.sorted E.rhs.sorted (E.both.work i)
  · intro x hx
    simp only [energy,glue_l _ _ hx.2]
  intro x hx
  simp only [energy,glue_r E.eqw hx.1]
lemma fees : fee s r (glue b W W') (glue b Ω Ω')=fee s b W Ω+fee b r W' Ω' := by
  have h := area_split E.lhs.sorted E.rhs.sorted E.both.co
    (g':=Ω) (h':=Ω') (fun _ ht => glue_l _ _ ht.2) (fun _ ht => glue_r E.eqo ht.1)
  simp only [fee,E.work,h,Finset.sum_add_distrib]
  ring
lemma telescope (hl : fee s b W Ω=loadAt W Ω b-loadAt W Ω s)
    (hr : fee b r W' Ω'=loadAt W' Ω' r-loadAt W' Ω' b) :
    fee s r (glue b W W') (glue b Ω Ω')=
      loadAt (glue b W W') (glue b Ω Ω') r-loadAt (glue b W W') (glue b Ω Ω') s := by
  rw [E.fees,hl,hr]
  simp only [loadAt,glue_l _ _ E.lhs.sorted,glue_r E.eqw E.rhs.sorted,
    glue_r E.eqo E.rhs.sorted,E.eqw,E.eqo]
  ring
end Seam

end PL01.Family.TwoQuery.Pattern
