import Papers.CairnProfit
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Ladder
variable {p ε η b c d q r s t x y z u v w : ℝ}

lemma r₀_eq : r₀^3=W*(1+a)*L := by
  have h := cube
  rw [g_eq,β,κ,M] at h
  have := ap
  have := wp
  field_simp at h
  linarith only [h]

lemma trial_cube : Trails.K₃^3=4*W/a := Trails.k₃cube
lemma L_sq : L^2=16*W^3*a := by
  rw [L,mul_pow,sq_sqrt (div_pos ap wp).le]
  have := wp
  field_simp
  ring

lemma correction_eq : Trails.C₃=C := by
  have h₀ : Trails.C₃=3/2*a*W^2*Trails.K₃^2 := rfl
  have he : 1+a=a*W := by rw [W];linarith only [aa]
  have hp := ap
  have ht := lp
  have hr := rpos
  rw [h₀,C]
  apply le_antisymm
  all_goals
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    apply le_of_eq
    have h :
        (3/2*a*W^2*Trails.K₃^2)^3=(3*L*r₀/4)^3 := by
      rw [mul_pow,←pow_mul,show (2:ℕ)*3=3*2 from rfl,pow_mul,trial_cube,
        show (3*L*r₀/4)^3=27/64*(L^2)^2*W^2*a from by
          rw [div_pow,mul_pow _ r₀,r₀_eq,he];ring]
      rw [L_sq,mul_pow (16*W^3) a,aa]
      field_simp
      ring
    first | exact h | exact h.symm

lemma seed_rate :
    (fun p => Trails.Arc.Shield.full p-(1-K*p+C*p^(5/3:ℝ))) =O[𝓝[>] (0:ℝ)] (fun p => p^2) := by
  rw [←correction_eq]
  exact Trails.Arc.Shield.full_sharp

lemma h_zero : H 0=C := by
  have h := (initial_interval (c:=0) le_rfl).mpr end_mem.1
  simpa using h

end PL01.Family.Coin.Noise.OracleGame
