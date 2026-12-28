import Papers.JuncoSeries
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}
variable {f g : ℕ → ℝ}

def value (f : ℕ → ℝ) (z : ℝ) := ∑' n,f n*z^n
def derived (f : ℕ → ℝ) (n : ℕ) := f (n+1)*((n:ℝ)+1)

lemma weighted (hr : |r|<1) : Summable (fun n : ℕ => (n+1:ℝ)*|r|^n) := by
  have hs : ‖|r|‖<1 := by simpa using hr
  have h : Summable (fun n : ℕ => (n:ℝ)*|r|^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hs
  simpa only [add_mul,one_mul] using h.add (summable_geometric_of_lt_one (abs_nonneg _) hr)

lemma conv (hf : ∀ i,|f i|≤(i:ℝ)+1) (hz : |z|<1) :
    Summable (fun i => f i*z^i) := by
  apply Summable.of_norm_bounded (weighted hz)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (hf i) (by positivity)

lemma bounded_conv (hf : ∀ i,|f i|≤1) (hz : |z|<1) :
    Summable (fun i => f i*z^i) :=
  conv (fun i => (hf i).trans (by simp)) hz

lemma derivative_bound (hf : ∀ i,|f i|≤1) (i : ℕ) : |derived f i|≤(i:ℝ)+1 := by
  rw [derived,abs_mul,abs_of_pos (by positivity : (0:ℝ)< i+1)]
  exact mul_le_of_le_one_left (by positivity) (hf _)

lemma differentiate (hf : ∀ i,|f i|≤1) (hz : |z|<1) :
    HasDerivAt (value f) (value (derived f) z) z := by
  obtain ⟨r,hl,hr⟩ := exists_between hz
  have hp := (abs_nonneg _).trans_lt hl
  let v (i : ℕ) (x : ℝ) := f (i+1)*x^(i+1)
  let dv (i : ℕ) (x : ℝ) := derived f i*x^i
  have hd (i : ℕ) (x : ℝ) (_ : x∈Ioo (-r) r) : HasDerivAt (v i) (dv i x) x := by
    convert! (((hasDerivAt_id' x).pow (i+1)).const_mul (f (i+1))) using 1
    simp [dv,derived]
    ring
  have hb (i : ℕ) (x : ℝ) (hx : x∈Ioo (-r) r) : ‖dv i x‖≤(i+1:ℝ)*|r|^i := by
    dsimp only [dv]
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hp]
    exact mul_le_mul (derivative_bound hf _) (pow_le_pow_left₀ (abs_nonneg _)
      (abs_lt.mpr hx).le i) (by positivity) (by positivity)
  have h₀ : Summable (fun i => v i 0) := by simp [v]
  have ha := hasDerivAt_tsum_of_isPreconnected (weighted ((abs_of_pos hp).trans_lt hr))
    isOpen_Ioo isPreconnected_Ioo hd hb (show (0:ℝ)∈Ioo (-r) r from ⟨neg_lt_zero.mpr hp,hp⟩) h₀ (abs_lt.mp hl)
  apply (ha.const_add (f 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with t ht
  rw [value,(bounded_conv hf (abs_lt.mpr ht)).tsum_eq_zero_add,pow_zero,mul_one]

end PL01.Family.PG.Transfer.Columns
