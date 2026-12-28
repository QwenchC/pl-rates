import Papers.BerylSearch
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

/-- A name answers rational tolerance requests. -/
def Names (f : ℚ → ℚ) (x : ℝ) : Prop :=
  ∀ e : ℚ,0<e → |(f e:ℝ)-x|≤(e:ℝ)

/-- One oracle call followed by exhaustive search over two kinds of finite
rational certificates. This is a computability bound with no efficiency claim. -/
def compute (f : ℚ → ℚ) (e : ℚ) : ℚ :=
  eval (f (e/128)+2*(e/128)) (e/8)

theorem effective {f : ℚ → ℚ} (hx : 0≤x) (hf : Names f x) :
    Names (compute f) (H x) := by
  intro e he
  let t := e/128
  let q := f t+2*t
  have ht : 0< t := by unfold t;positivity
  obtain ⟨ha,hb⟩ := abs_le.mp (hf t ht)
  have h₀ : (0:ℝ)< t := by exact_mod_cast ht
  have h₁ : x<(q:ℝ) := by unfold q;push_cast;linarith only [ha,h₀]
  have h₂ : (q:ℝ)≤x+3*t := by unfold q;push_cast;linarith only [hb]
  have hp : 0<q := by exact_mod_cast hx.trans_lt h₁
  have h₃ := strict.monotoneOn (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans h₁.le)) h₁.le
  have h₄ : H q-H x≤30*((q:ℝ)-x) := by
    have h := dist_bound hx h₁.le
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₃),
      dist_comm x,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₁.le)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (show B≤30 by linarith only [Price.values.2.2.2.1]) (sub_nonneg.mpr h₁.le))
  obtain ⟨hl,hu⟩ := eval_bounds hp (show 0<e/8 by positivity)
  have h₅ : (e:ℝ)=128*t := by unfold t;push_cast;ring
  push_cast at hu
  change |(eval q (e/8):ℝ)-H x|≤(e:ℝ)
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,hl,hu,h₅]

theorem all_precisions (p : ℚ) (hp : 0≤p) :
    ∀ e : ℚ,0<e → |(compute (fun _ => p) e:ℝ)-H p|≤(e:ℝ) :=
  effective (by exact_mod_cast hp) (fun _ he => by simp;exact_mod_cast he.le)

end PL01.Family.Coin.Noise.Compute
