import Papers.ShortPolygon
/-! The slack is quadratic away from a sampling time and has a strict
third-order term at each retained sampling time. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
open Ladder (long lat)
namespace Layout
variable (L : Layout a m) (B : Axes E)
variable (R : Repair L.b ε n j)


lemma slack (h t x y : ℝ) (i : ℕ) :
    a*t^2/2-(L.wall B i h).test m (B.vec (L.u+(t-1)+x) (-L.c+y)) =
      (a+m)/2*(t-clock h i)^2+a*h^3*Ladder.level L.b i-
      (a*clock h i-m*(t-clock h i))*x-h*L.rise i h*y+m/2*(x^2+y^2) := by
  have he := L.readout B i h (B.vec (t-clock h i+x) y)
  have h1 : L.foot B h i+B.vec (t-clock h i+x) y = B.vec (L.u+(t-1)+x) (-L.c+y) := by
    rw [foot,B.add,clock];congr 1;ring
  rw [h1,B.first,B.second,B.square] at he
  rw [he];ring

def gapFactor (i : ℕ) (h s : ℝ) :=
  let x := blend R.F n s
  let y := blend R.G n s
  a*Ladder.level L.b i - (a*clock h i-m*(clock h s-clock h i))*x - L.rise i h*y +
    m/2*(h^3*x^2+h*y^2)

lemma gap_identity (i : ℕ) (h s : ℝ) :
    a*(clock h s)^2/2-(L.wall B i h).test m (L.polygon B R h s) =
      h^2*((a+m)/2*(s-i)^2+h*L.gapFactor R i h s) := by
  have he := L.slack B h (clock h s) (h^3*blend R.F n s) (h^2*blend R.G n s) i
  rw [show clock h s-1=h*s by unfold clock;ring] at he
  rw [polygon,point,he]
  unfold gapFactor clock;ring

lemma gap_cont (i : ℕ) : Continuous (fun w : ℝ × ℝ => L.gapFactor R i w.1 w.2) := by
  have hf := blend_cont R.F n
  have hg := blend_cont R.G n
  unfold gapFactor clock rise adjust;dsimp only;fun_prop

lemma strict_gap (hi : i<n) (he : i≠j) : 0 < L.gapFactor R i 0 i := by
  simp only [gapFactor,blend_at _ hi.le,rise,clock,zero_mul,add_zero,
    sub_self,mul_zero,sub_zero,zero_pow (by decide : 3≠0)]
  linarith only [mul_lt_mul_of_pos_left (R.wall i hi he) L.ha]

lemma polygon_wall (hi : i<n) (he : i≠j) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) n,
      (L.wall B i h).test m (L.polygon B R h s) ≤ a*(clock h s)^2/2 := by
  have hc := L.gap_cont R i
  have hd : Continuous (fun w : ℝ × ℝ =>
      (a+m)/2*(w.2-i)^2+w.1*L.gapFactor R i w.1 w.2) := by fun_prop
  have hh : ∀ᶠ h in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) n,
      0 < L.gapFactor R i h s ∨ 0 < (a+m)/2*(s-i)^2+h*L.gapFactor R i h s := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    by_cases h : s=i
    · subst s
      exact ((hc.tendsto (0,i)).eventually (lt_mem_nhds (L.strict_gap R hi he))).mono
        (fun _ e => .inl e)
    have hp : 0 < (a+m)/2*(s-i)^2+0*L.gapFactor R i 0 s := by
      rw [zero_mul,add_zero];exact mul_pos (div_pos L.pos two_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    exact ((hd.tendsto (0,s)).eventually (lt_mem_nhds hp)).mono (fun _ e => .inr e)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h hv hp s hs
  apply sub_nonneg.mp
  rw [L.gap_identity B R]
  apply mul_nonneg (sq_nonneg _)
  exact (hv s hs).elim (fun e => add_nonneg (mul_nonneg (div_nonneg L.pos.le two_pos.le) (sq_nonneg _))
    (mul_nonneg (show 0<h from hp).le e.le)) le_of_lt

end Layout

end PL01.Family.Interp.PlaneTest
