import Papers.HawthornExecute
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Star.Play Finset
variable {N i j k l : ℕ} {δ x y : ℝ} {p q : Ix N} {D M : Mat N}
  {U : Block (N+1)} {s : Source (N+1)}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Ix N → E} {F : Smooth E}

def policy (s : Source (N+1)) := absolute (lift s.table)
def Lower (s : Source (N+1)) (v : ℝ) : Prop :=
  ∃ F : Smooth (EuclideanSpace ℝ (Ix N)), ConvexPL s.p F ∧ F.f 0=1 ∧
      v < Fixed.output F (policy s) N

theorem Available.function (h : Available s) (hg : Gram s.bigger G) :
    ∃ F : Smooth E, ConvexPL s.p F ∧ F.f 0=1 ∧
      prize s.delta s.table s.bigger ≤ Fixed.output F (policy s) N := by
  obtain ⟨F,hF,hs⟩ := (h.fits h.pos hg).realize h.verified.hd
  have read (i : ℕ) (hi : i < N) : Trails.Reads s.delta F
      (input s.table G i) 0 (spread G i) (-debitAt i s.table s.bigger) :=
    hs.read (Set.mem_singleton 0) (h.fits hi hg) rfl
      (on_wall hi.le s.table s.bigger G) rfl
  have h₀ := (read 0 h.pos).2
  have he : debitAt 0 s.table s.bigger=⟪spread G 0,spread G 0⟫/2 := by
    simp [debitAt,debit,full_model hg N 0 (Nat.zero_le N) 0 (Nat.zero_le N)]
  simp only [he,input,place,sum_range_zero,smul_zero,zero_add,zero_sub,
    Trails.level,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_self_eq_norm_sq] at h₀
  refine ⟨F,by rw [h.verified.p];exact hF,by linarith only [h₀],?_⟩
  have hy : ∀ i < N,F.g (s.delta • input s.table G i)= -(s.delta • spread G i) := by
    intro i hi
    simpa only [zero_add,zero_sub] using (read i hi).1
  rw [Fixed.output,policy,plays hy le_rfl]
  exact terminal hg hs

theorem Available.lower (h : Available s) (hx : x < prize s.delta s.table s.bigger) :
    Lower s x := by
  obtain ⟨G,hG⟩ := h.verified.big.positive.formed
  obtain ⟨F,hF,h₀,hy⟩ := h.function hG
  exact ⟨F,hF,h₀,hx.trans_le hy⟩

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
