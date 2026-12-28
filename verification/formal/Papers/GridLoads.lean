import Papers.PlaneData
/-! The two sequences of coefficients used to sum the upper bounds. -/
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

def denom (_L : Layout a m) (n i : ℕ) (h : ℝ) :=
  a*clock h i-2*max m 0*h*n

def side (n i : ℕ) (h : ℝ) := L.rise i h/L.denom n i h
def center (n : ℕ) (ε : ℝ) (i : ℕ) (h : ℝ) :=
  (a*Ladder.level L.b i - 2*max m 0*h*n*(long L.b n+ε)+
    max m 0*h*((lat L.b n)^2+h^2*(long L.b n+ε)^2))/L.denom n i h

def loadY (n : ℕ) : ℕ → ℝ → ℝ
  | 0,_ => 0
  | i+1,h => loadY n i h+L.side n i h
def loadX (n : ℕ) (ε : ℝ) : ℕ → ℝ → ℝ
  | 0,_ => 0
  | i+1,h => loadX n ε i h+L.center n ε i h+L.loadY n (i+1) h ^ 2/(2*(i+1:ℝ))

lemma den_zero (n i : ℕ) : L.denom n i 0=a := by simp [denom,clock]
lemma den_pos (n i : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < L.denom n i h := by
  have hc : Continuous (L.denom n i) := by unfold denom clock;fun_prop
  exact ((hc.tendsto _).eventually (lt_mem_nhds (show 0 < L.denom n i 0 by rw [L.den_zero];exact L.ha))).filter_mono nhdsWithin_le_nhds

lemma side_zero (n i : ℕ) : L.side n i 0=2*L.b*i := by
  rw [side,rise,L.den_zero];field_simp [L.ha.ne'];ring

lemma center_zero (n i : ℕ) (ε : ℝ) : L.center n ε i 0=Ladder.level L.b i := by
  simp [center,L.den_zero,L.ha.ne']

lemma loadY_zero (n i : ℕ) : L.loadY n i 0=L.b*i*(i-1:ℝ) := by
  induction i with
  | zero => simp [loadY]
  | succ i ih => rw [loadY,ih,L.side_zero];push_cast;ring

lemma loadX_zero (n i : ℕ) (ε : ℝ) :
    L.loadX n ε i 0=i*long L.b i+L.loadY n i 0*lat L.b i := by
  induction i with
  | zero => simp [loadX,loadY]
  | succ i ih =>
    rw [loadX,ih,L.center_zero,L.loadY_zero,L.loadY_zero]
    unfold Ladder.level long lat
    push_cast
    field_simp
    ring

lemma side_cont (n i : ℕ) : ContinuousAt (L.side n i) 0 := by
  unfold side
  apply ContinuousAt.div
  · unfold rise adjust;fun_prop
  · unfold denom clock;fun_prop
  rw [L.den_zero];exact L.ha.ne'

lemma center_cont (n i : ℕ) (ε : ℝ) : ContinuousAt (L.center n ε i) 0 := by
  unfold center
  apply ContinuousAt.div
  · fun_prop
  · unfold denom clock;fun_prop
  rw [L.den_zero];exact L.ha.ne'

lemma loadY_cont (n i : ℕ) : ContinuousAt (L.loadY n i) 0 := by
  induction i with
  | zero => exact continuousAt_const
  | succ i ih => exact ih.add (L.side_cont n i)

lemma loadX_cont (n i : ℕ) (ε : ℝ) : ContinuousAt (L.loadX n ε i) 0 := by
  induction i with
  | zero => exact continuousAt_const
  | succ i ih =>
    exact (ih.add (L.center_cont n i ε)).add (((L.loadY_cont n (i+1)).pow 2).div_const (2*(i+1:ℝ)))

lemma shortage (hn : 0<n) (he : 0<ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      L.loadX n ε n h < n*(long L.b n+ε)+L.loadY n n h*lat L.b n := by
  have h0 : L.loadX n ε n 0 < n*(long L.b n+ε)+L.loadY n n 0*lat L.b n := by
    rw [L.loadX_zero]
    linarith only [mul_pos (Nat.cast_pos.mpr hn : (0:ℝ)<n) he]
  exact ((L.loadX_cont n n ε).tendsto.eventually_lt
    (((L.loadY_cont n n).tendsto.mul_const (lat L.b n)).const_add (n*(long L.b n+ε))) h0).filter_mono
    nhdsWithin_le_nhds

end Layout

end PL01.Family.Interp.PlaneTest
