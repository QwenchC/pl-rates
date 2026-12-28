import Papers.FlaxJoin
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def firstHalf (e : ℝ) :=
  if e≤Delta.mark then Delta.shape e else
  if e≤Gamma.mark then Gamma.shape e else midShape e
lemma half_work {e : ℝ} (h : e∈Ioc (0:ℝ) 1) : (firstHalf e).Working := by
  rw [firstHalf]
  split
  next he => exact Delta.solve ⟨h.1,he⟩
  next he =>
    split
    next h₁ => exact Gamma.solve ⟨le_of_not_ge he,h₁⟩
    next h₂ => exact mid_works ⟨le_of_not_ge h₂,h.2⟩
lemma first_cost (e : ℝ) : (firstHalf e).a=e^2 := by
  unfold firstHalf
  split
  · rfl
  split
  · rfl
  apply mid_cost
def coordinate (p : ℝ) := √(p/(1-p))
lemma coordinate_pos {p : ℝ} (hp : 0<p) (hu : p<1) : 0<coordinate p :=
  Real.sqrt_pos.mpr (div_pos hp (sub_pos.mpr hu))
lemma coordinate_sq {p : ℝ} (hp : 0≤p) (hu : p<1) : coordinate p^2=p/(1-p) :=
  Real.sq_sqrt (div_nonneg hp (sub_pos.mpr hu).le)
lemma inverse {p : ℝ} (hp : 0≤p) (hu : p<1) : ratio (coordinate p)=p := by
  have ht := sub_pos.mpr hu
  rw [ratio,coordinate_sq hp hu]
  rw [show 1+p/(1-p)=1/(1-p) by field_simp;ring]
  field_simp
lemma half_coord {p : ℝ} (hp : 0<p) (hu : p≤1/2) : coordinate p∈Ioc (0:ℝ) 1 := by
  have hl : p<1 := by linarith
  have hc := coordinate_pos hp hl
  refine ⟨hc,(sq_le_sq₀ hc.le zero_le_one).mp ?_⟩
  rw [one_pow,coordinate_sq hp.le hl,div_le_one (sub_pos.mpr hl)]
  linarith
def lowChart (p : ℝ) := firstHalf (coordinate p)
lemma low_work {p : ℝ} (hp : 0<p) (hu : p≤1/2) : (lowChart p).Working :=
  half_work (half_coord hp hu)

universe u
theorem lower_half_rates {p : ℝ} (hp : 0<p) (hu : p≤1/2) :
    ∃ b δ : ℝ, PolicyBound.{u} p (lowChart p).Q (lowChart p).d b δ := by
  have hl : p<1 := by linarith
  exact ⟨_,_,(low_work hp hu).bound hp hl
    ((first_cost _).trans (coordinate_sq hp.le hl))⟩

end PL01.Family.TwoQuery.Slate
