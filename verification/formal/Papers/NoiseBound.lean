import Papers.NoiseRoot
import Papers.NoiseBend
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

theorem upper (F : Valid c A) (hc : 0 ≤ c) : score c A ≤ C+c*B := by
  have ha := ap
  have hg := gp
  unfold score
  linear_combination tangent A.root+g₀*F.bound+F.geocost+2*a*F.extra+gain_le F hc

lemma bounded (hc : 0 ≤ c) : BddAbove (values c) := by
  refine ⟨C+c*B,?_⟩
  rintro x ⟨A,F,rfl⟩
  exact upper F hc

lemma score_le (F : Valid c A) (hc : 0≤c) : score c A ≤ H c := by
  exact le_csSup (bounded hc) ⟨A,F,rfl⟩

theorem H_le (hc : 0≤c) : H c ≤ C+c*B := by
  refine Real.sSup_le ?_ ?_
  · rintro x ⟨A,F,rfl⟩
    exact upper F hc
  have hl := lp
  have hr := rpos
  have hm := mpos
  have hh := len
  unfold C B
  positivity

def idle (c : ℝ) : Plan :=
  ⟨0,0,0,0,c,0,fun _ => ⟨0,0,0,0⟩,fun _ => ⟨0,0,0⟩⟩

lemma idle_ok (hc : 0≤c) : Valid c (idle c) := by
  have aux (i : ℚ) : Y ≤ √(Y^2+(i:ℝ)^2*X^2) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  constructor <;> try simp [idle,Cross,Plan.far,Plan.bend]
  intro i _
  simp [Target]
  apply mul_nonpos_of_nonneg_of_nonpos (mul_pos ap xp).le
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (aux i) hc)

lemma live (hc : 0≤c) : (values c).Nonempty := ⟨_,_,idle_ok hc,rfl⟩

lemma floor_gain (hc : 0≤c) : 2*m*c ≤ H c := by
  apply le_trans _ (score_le (idle_ok hc) hc)
  simp only [score,gain,idle]
  exact le_of_eq (by ring)

end PL01.Family.Coin.Noise
