import Papers.OpalDZero
import Papers.OpalGZero
import Papers.OpalBZero
import Papers.OpalAZero
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

def ratio (x : ℝ) := x^2/(1+x^2)
lemma ratio_mono (hx : 0≤x) (hy : x<y) : ratio x<ratio y := by
  have he := pow_lt_pow_left₀ hy hx (by decide : (2:ℕ)≠0)
  rw [ratio,ratio,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith
lemma ratio_interval (hx : x∈Ioo a b) (ha : 0≤a)
    (hl : u≤ratio a) (hu : ratio b≤v) : ratio x∈Ioo u v :=
  ⟨hl.trans_lt (ratio_mono ha hx.1),(ratio_mono (ha.trans hx.1.le) hx.2).trans_le hu⟩

theorem thirdDigits : ratio Delta.mark∈Ioo
    (1214845168393/10^14) (1214845168394/10^14) := by
  apply ratio_interval Delta.window <;> norm_num [ratio,Pin.val,thirdL,thirdR]

theorem secondDigits : ratio Gamma.mark∈Ioo
    (4840499616941/10^14) (4840499616942/10^14) := by
  apply ratio_interval Gamma.window <;> norm_num [ratio,Pin.val,secondL,secondR]

theorem firstDigits : ratio Beta.mark∈Ioo
    (13196539675140/10^14) (13196539675141/10^14) := by
  apply ratio_interval Beta.window <;> norm_num [ratio,Pin.val,firstL,firstR]

theorem stepDigits : ratio Alpha.mark∈Ioo
    (19270929762650/10^14) (19270929762651/10^14) := by
  apply ratio_interval Alpha.window <;> norm_num [ratio,Pin.val,stepL,stepR]

theorem ordered : 0<Delta.mark ∧ Delta.mark<Gamma.mark ∧ Gamma.mark<Beta.mark ∧
    Beta.mark<Alpha.mark ∧ Alpha.mark<1 := by
  have h₁ := Delta.window
  have h₂ := Gamma.window
  have h₃ := Beta.window
  have h₄ := Alpha.window
  norm_num [mem_Ioo,Pin.val,thirdL,thirdR,secondL,secondR,firstL,firstR,stepL,stepR] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end PL01.Family.TwoQuery.Slate
