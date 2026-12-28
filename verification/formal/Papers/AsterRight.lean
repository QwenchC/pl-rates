import Papers.AsterLaw
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def cdf (P : Law a) (i : Fin 3) (t : ℝ) := (P.law i).μ.real (Iic t)
lemma cdf_mono (P : Law a) (i : Fin 3) : Monotone (cdf P i) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
lemma cdf_nn (P : Law a) (i : Fin 3) (t : ℝ) : 0≤cdf P i t := measureReal_nonneg

lemma Ramp.real (M : Ramp s u f) (x : ℝ) : M.make.μ.real (Iic x)=M.cdf x := by
  change (M.cdf.measure (Iic x)).toReal=_
  have he : 0≤M.cdf x := by
    rcases lt_or_ge x s with h|h
    · exact (cum_before h u f).ge
    rcases lt_or_ge x 1 with h'|h'
    · exact (M.above ⟨h,h'.le⟩).trans_eq (cum_middle ⟨h,h'⟩ u f).symm
    exact M.positive.trans_eq (M.after h').symm
  rw [M.cdf.measure_Iic M.bot,sub_zero,ENNReal.toReal_ofReal he]
namespace Roll
variable (F : Roll s r U W Ω)
include F

lemma cdf_eq (ha : 0<a) (i : Fin 3) : cdf (F.law ha) i=(F.ramp i).cdf :=
  funext (F.ramp i).real
lemma right_cont (ha : 0<a) (i : Fin 3) (x : ℝ) :
    ContinuousWithinAt (cdf (F.law ha) i) (Ici x) x := by
  rw [F.cdf_eq]
  exact (F.ramp i).cdf.right_continuous _
lemma right_before (ha : 0<a) (i : Fin 3) (hx : x< s/r) :
    cdf (F.law ha) i x=0 := by rw [F.cdf_eq];exact cum_before hx (U i) (fun t => W (r*t) i)
lemma right_inside (ha : 0<a) (i : Fin 3) (hx : x∈Ico (s/r) 1) :
    cdf (F.law ha) i x=W (r*x) i := by rw [F.cdf_eq];exact cum_middle hx (U i) (fun t => W (r*t) i)
lemma right_after (ha : 0<a) (i : Fin 3) (hx : 1≤x) :
    cdf (F.law ha) i x=U i := by rw [F.cdf_eq];exact (F.ramp i).after hx
lemma leftLimit (ha : 0<a) (i : Fin 3) (hx : x≤1) :
    leftLim (cdf (F.law ha) i) x=(F.law ha).W i x := by
  rw [F.cdf_eq]
  rcases le_or_gt x (s/r) with h|h
  · exact ((F.ramp i).left_zero h).trans ((F.ramp i).empty h).symm
  exact ((F.ramp i).left_at ⟨h,hx⟩).trans (F.value i ⟨h,hx⟩).symm
end Roll
def lawRegular (P : Law a) := ∀ i t,0≤cdf P i t ∧ Monotone (cdf P i) ∧
  ContinuousWithinAt (cdf P i) (Ici t) t ∧ (t≤1 → leftLim (cdf P i) t=P.W i t) ∧
  (1≤ t → cdf P i t=P.U i)
lemma Roll.regular (F : Roll s r U W Ω) (ha : 0<a) : lawRegular (F.law ha) := by
  intro i t
  refine ⟨cdf_nn _ _ _,cdf_mono _ _,F.right_cont ha i t,F.leftLimit ha i,?_⟩
  rw [F.U_eq]
  exact F.right_after ha i

end PL01.Family.TwoQuery.Pattern
