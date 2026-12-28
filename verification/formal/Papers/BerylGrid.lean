import Papers.BerylConstants
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

def pin (n : ℕ) (k : Fin (n+1)) : ℚ := k.val/((n:ℚ)+1)
def Block (x : ι → ℝ) := ∀ i,x i∈Set.Icc (0:ℝ) 1

lemma pins (n : ℕ) (k : Fin (n+1)) : (pin n k:ℝ)∈Set.Icc (0:ℝ) 1 := by
  rw [pin]
  push_cast
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    ((show (k.val:ℝ)≤ n by exact_mod_cast Nat.le_of_lt_succ k.isLt).trans (le_add_of_nonneg_right zero_le_one))⟩

lemma cover (n : ℕ) (hx : x∈Set.Icc (0:ℝ) 1) :
    ∃ k : Fin (n+1),|x-(pin n k:ℝ)|≤(step n:ℝ) := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have h₀ := mul_nonneg hx.1 hn.le
  let f := x*((n:ℝ)+1)
  let k : Fin (n+1) := ⟨min n ⌊f⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hh : (k.val:ℝ)≤f := (show (k.val:ℝ)≤⌊f⌋₊ by exact_mod_cast min_le_right _ _).trans
    (Nat.floor_le h₀)
  have ht : f≤(k.val:ℝ)+1 := by
    change f≤((min n ⌊f⌋₊:ℕ):ℝ)+1
    rw [Nat.cast_min,←min_add_add_right]
    refine le_min (mul_le_of_le_one_left hn.le hx.2) ?_
    simpa only [Nat.cast_succ] using (Nat.lt_succ_floor f).le
  refine ⟨k,?_⟩
  rw [pin,step]
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn).mpr hh)),sub_le_iff_le_add,←add_div,le_div_iff₀ hn,
    add_comm 1]
  exact ht

theorem compact_block : IsCompact {x : ι → ℝ | Block x} := by
  have he : {x : ι → ℝ | Block x}=Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) := by
    ext x;simp [Block,Pi.le_def,forall_and]
  rw [he]
  exact isCompact_univ_pi fun _ => isCompact_Icc

noncomputable def sample (n : ℕ) (k : ι → Fin (n+1)) (i : ι) : ℝ := pin n (k i)
lemma cluster (k : ∀ n,ι → Fin (n+1)) :
    ∃ x,Block x ∧ Tendsto (fun n => sample n (k n)) net (𝓝 x) := by
  let f := fun n => sample n (k n)
  have he : (↑((hyperfilter ℕ).map f) : Filter (ι → ℝ)) ≤ 𝓟 {x : ι → ℝ | Block x} := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr (Eventually.of_forall (fun _ _ => pins _ _))
  obtain ⟨x,hx,ht⟩ := compact_block.ultrafilter_le_nhds _ he
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x,hx,ht⟩

end PL01.Family.Coin.Noise.Compute
