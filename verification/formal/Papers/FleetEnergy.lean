import Papers.FleetPlan
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {K : Couple N (N/2)}

lemma rate_cont (K : Couple N (N/2)) (p : Ix N) :
    ContinuousAt (fun δ => rateAt (K.block δ) p) 0 := by
  have hd := K.d_cda
  have hm := K.mat_cda
  change ContinuousAt (fun δ => rowCost p (K.scheme δ) (K.mat δ)) 0
  apply ContDiffAt.continuousAt (𝕜:=ℝ) (n:=ω)
  unfold rowCost dot lift
  fun_prop

lemma rate_ref (hn : 0<N) (p : Ix N) : 0<rateAt (initial N) p := by
  rw [rateAt,table_initial,matrix_initial,rowCost,dot_fin,firstSum,sum_eq_zero,add_zero]
  · rw [seed,Saddle.diag,ite_eq_left rfl];exact inv_pos.mpr (share_pos hn _)
  intro j _
  split
  next e => simp [seed,Saddle.diag,e.ne']
  rfl

lemma rates_positive (K : Couple N (N/2)) :
    ∀ᶠ δ in 𝓝 (0:ℝ),∀ i, 0<rateAt (K.block δ) i := by
  rw [eventually_all]
  intro i
  exact (rate_cont K i).eventually (lt_mem_nhds
    (show 0<rateAt (K.block 0) i by rw [K.initial_eq];exact rate_ref K.npos _))

lemma bill_zero (B : Slot N) : billAt B 0=matrix B 0 0/2 := by
  have h := lift_val (matrix B) 0 0
  simpa [billAt,debitAt,debit] using congrArg (fun r : ℝ => r/2) h

lemma cost_zero (B : Slot N) : rateAt B 0=matrix B 0 0 := by
  rw [rateAt,rowCost,dot_fin]
  simp [firstSum]

lemma bill_step (B : Slot N) (hi : i<N) :
    billAt B (i+1)=billAt B i+rateAt B ⟨i+1,Nat.succ_lt_succ hi⟩ := by
  simp only [billAt,debitAt,debit,sum_range_succ,rateAt,rowCost]
  ring

lemma bill_mono (h : ∀ p,0<rateAt B p) (hi : i≤j) (hj : j≤N) :
    billAt B i≤billAt B j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [bill_step B hj]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (h _).le)

lemma bill_nn (h : ∀ p,0<rateAt B p) (hi : i≤N) : 0≤billAt B i := by
  apply le_trans _ (bill_mono h (Nat.zero_le _) hi)
  rw [bill_zero,←cost_zero]
  exact div_nonneg (h _).le (by norm_num)

lemma height_le (h : ∀ p,0<rateAt B p) (hi : i≤j) (hj : j≤N) (δ : ℝ) :
    heightAt B δ j≤heightAt B δ i :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (bill_mono h hi hj) (sq_nonneg _)) _

lemma bill_last (K : Point k δ B A) (hk : k<N) (h : n+1=N) :
    earn B=billAt B n+rateAt B (Fin.last N)-matrix B (Fin.last N) (Fin.last N)/2 := by
  have hn : 0<N := by omega
  have hv : lift (matrix B) N N=matrix B (Fin.last N) (Fin.last N) := lift_val _ (Fin.last N) (Fin.last N)
  rw [←K.score hk.le,meanLoss,score_eq hn,hv]
  change billAt B N-_=_
  have he := bill_step B (show n<N by omega)
  rw [show (⟨n+1,by omega⟩ : Ix N)=Fin.last N from Fin.ext h,h] at he
  rw [he]

end PL01.Family.Coin.Fixed.Core.Star
