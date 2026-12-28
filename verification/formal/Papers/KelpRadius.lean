import Papers.JettyGauge
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}
variable {M N O S₀ V₀ L₀ W₀ : ℝ → ℝ} {s' L' k' W' b' c' p' r' d' x' y' J' : ℝ}

def cornerLength (k s : ℝ) := √(k^2+s^2)
lemma cornerLength_sq (k s : ℝ) : cornerLength k s ^ 2=k^2+s^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
lemma cornerLength_ge (k s : ℝ) : k≤cornerLength k s := by
  have : 0≤cornerLength k s := sqrt_nonneg _
  nlinarith [cornerLength_sq k s,sq_nonneg s]
lemma cornerLength_pos (hk : 0<k) (s : ℝ) : 0<cornerLength k s := hk.trans_le (cornerLength_ge _ _)
lemma cornerLength_zero (hk : 0≤k) : cornerLength k 0=k := by
  simp [cornerLength,Real.sqrt_sq hk]
lemma cornerLength_rate (hk : 0<M t) (h₁ : HasDerivAt M k' t) (h₂ : HasDerivAt N s' t) :
    HasDerivAt (fun v => cornerLength (M v) (N v))
      ((M t*k'+N t*s')/cornerLength (M t) (N t)) t := by
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos hk) (sq_nonneg (N t))
  have hd := ((h₁.pow 2).add (h₂.pow 2)).sqrt (show (M^2+N^2) t≠0 from hp.ne')
  convert! hd using 1
  simp only [Pi.add_apply,Pi.pow_apply,cornerLength]
  ring_nf
lemma width_diff (hm : DifferentiableAt ℝ M t) :
    DifferentiableAt ℝ (fun v => width (M v)) t := by
  unfold width reach
  fun_prop (disch:=positivity)
lemma corner_sq (k s : ℝ) : reach (width k) s^2=reach 1 (cornerLength k s)^2 := by
  rw [reach_sq (width_pos _),reach_sq one_pos,width_eq,cornerLength_sq]
  ring
lemma corner_diff (hm : DifferentiableAt ℝ M t) :
    DifferentiableAt ℝ (fun v => reach 1 (M v)^2) t := by
  unfold reach
  fun_prop (disch:=positivity)

end PL01.Family.TwoQuery.Pattern
