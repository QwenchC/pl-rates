import Papers.TransferBoundary
/-! Removable singularities at z = 0. The functions G and J correspond to G and pB. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def G := dslope L.top 0
def J := dslope L.bot 0

lemma initial : L.G 0=2 ∧ L.J 0=2*p := by
  simp only [G,J,dslope_same,(L.dtop az).deriv,(L.dbot az).deriv,L.unit.1,w,n]
  simp

lemma top_eq (t : ℝ) : L.top t=t*L.G t := by
  by_cases ht : t=0
  · simp [ht,L.unit.2.1]
  rw [G,dslope_of_ne _ ht,slope_def_field,L.unit.2.1,sub_zero,sub_zero,mul_div_cancel₀ _ ht]
lemma bot_eq (t : ℝ) : L.bot t=t*L.J t := by
  by_cases ht : t=0
  · simp [ht,L.unit.2.2]
  rw [J,dslope_of_ne _ ht,slope_def_field,L.unit.2.2,sub_zero,sub_zero,mul_div_cancel₀ _ ht]

lemma cA (ht : |t|<1) : ContinuousAt L.diag t := (L.ddiag ht).continuousAt

lemma slope_deriv {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt (fun t => t*f t) d z) (hz : 0<z) :
    HasDerivAt f ((d-f z)/z) z := by
  have he : f =ᶠ[𝓝 z] (fun t => t*f t/t) := by
    filter_upwards [eventually_ne_nhds hz.ne'] with u hu
    field_simp
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! h.div (hasDerivAt_id' z) hz.ne' using 1
  field_simp

lemma dG (hz : 0<z) (hu : z<1) :
    HasDerivAt L.G
      ((2*L.diag z/n ℓ z+z^2*(1-ℓ)*L.G z/(w z*n ℓ z)-L.G z)/z) z := by
  apply slope_deriv _ hz
  have h := L.dtop (regular hz hu)
  rw [show L.top=(fun t => t*L.G t) from funext L.top_eq] at h
  convert! h using 1;ring

lemma dJ (hz : 0<z) (hu : z<1) :
    HasDerivAt L.J
      ((2*p*L.diag z/w z-z^2*(1-ℓ)*L.J z/(w z*n ℓ z)-L.J z)/z) z := by
  apply slope_deriv _ hz
  have h := L.dbot (regular hz hu)
  rw [show L.bot=(fun t => t*L.J t) from funext L.bot_eq] at h
  convert! h using 1;ring

lemma cG (h : t∈Ico (0:ℝ) 1) : ContinuousAt L.G t := by
  rcases h.1.eq_or_lt with e|e
  · subst t
    exact continuousAt_dslope_same.mpr (L.dtop az).differentiableAt
  exact (L.dG e h.2).continuousAt
lemma cJ (h : t∈Ico (0:ℝ) 1) : ContinuousAt L.J t := by
  rcases h.1.eq_or_lt with e|e
  · subst t
    exact continuousAt_dslope_same.mpr (L.dbot az).differentiableAt
  exact (L.dJ e h.2).continuousAt

lemma signs' (h : t∈Ico (0:ℝ) 1) : 1≤L.diag t ∧ 0<L.G t ∧ 0<L.J t := by
  rcases h.1.eq_or_lt with e|e
  · subst t
    rw [L.initial.1,L.initial.2,L.unit.1]
    exact ⟨le_rfl,by norm_num,mul_pos (by norm_num) L.hp⟩
  obtain ⟨a,b,c⟩ := L.signs e h.2
  rw [L.top_eq] at b
  rw [L.bot_eq] at c
  exact ⟨a.le,pos_of_mul_pos_right b e.le,pos_of_mul_pos_right c e.le⟩
end Frame
end PL01.Family.PG.Transfer
