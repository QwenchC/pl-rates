import Papers.OpenArc
/-! The point expression really is the final correction stated in Paper I, §15. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Ultra.Critical
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (κ : Branch) (N : ℕ) (c : ℕ → ℝ)

lemma correction_eq (F : Smooth E) (x : E) :
    (correction κ c N).offset F x =
      -(∑ i ∈ Finset.range N, c i • F.g ((step F (1+κ.d))^[i] x)) := by
  induction N with
  | zero => simp [correction,Point.offset]
  | succ n ih =>
    rw [correction,Point.offset,Point.offset,Point.offset,ih,opt_offset,Finset.sum_range_succ,
      neg_smul,neg_add]

theorem corrected_point (F : Smooth E) (x : E) (t : ℝ) :
    x + (terminal κ N c t).offset F x =
      (step F (1+κ.d))^[N] x - t • ∑ i ∈ Finset.range N, c i • F.g ((step F (1+κ.d))^[i] x) := by
  rw [terminal,Point.shift,Point.offset,Point.offset,← add_assoc,opt_offset,
    correction_eq,smul_neg,sub_eq_add_neg]

lemma overlap_formula {j : ℕ} (hj : j < N) :
    overlap κ N j = 2*κ.energy*κ.r^(N+j)*(if (N-j)%2=0 then 1 else cos κ.theta) := by
  rw [overlap,Branch.Q,← pow_mul]
  split_ifs with h
  · rw [show 2*((N+j)/2)=N+j by omega,mul_one]
  rw [mul_assoc (2*κ.energy) _ κ.r,← pow_succ,show 2*((N+j)/2)+1=N+j by omega]

theorem first_variation :
    (∀ t, IsGreatest (ratios.{0} κ.param.p κ.param.lower (terminal κ N c t))
      (performance κ N c t)) ∧ performance κ N c 0=κ.r^(2*N) ∧
    HasDerivAt (performance κ N c)
      (-(2*κ.energy) * ∑ i ∈ Finset.range N, c i*κ.r^(N+i)*
        (if (N-i)%2=0 then 1 else cos κ.theta)) 0 := by
  refine ⟨max_terminal κ N c,by rw [start_rate,Branch.Q,pow_mul],?_⟩
  convert sensitivity κ N c using 1
  rw [neg_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [overlap_formula _ _ (Finset.mem_range.mp hi)]
  ring
end PL01.Family.Ultra.Critical
