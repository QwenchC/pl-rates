import Papers.SpireUpdate
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

structure Local (B : Slot N) : Prop where
  pos : ∀ i,0<B.1 i
  reg : regular (matrix B) Finset.univ

structure Stage (B : Slot N) (A : Jet (Ix N)) : Prop where
  near : Local B
  flat : Cold (matrix B) A
  start : A.t=Saddle.speed (matrix B)
  len : 0<A.len

lemma init_local (h : 0<N) : Local (initial N) :=
  ⟨share_pos h,by rw [matrix_initial];exact regular_diag (share_pos h) _⟩

lemma Local.mu (h : Local B) : Saddle.mass (matrix B)=Saddle.total B.1 := mass_eq h.pos h.reg
lemma Local.eq (h : Local B) : Saddle.coef (matrix B) Finset.univ=B.1 := weights h.pos h.reg
lemma Local.mp (h : Local B) : 0<Saddle.mass (matrix B) := by
  rw [h.mu]
  exact sum_pos (fun i _ => h.pos i) univ_nonempty

lemma Local.start (h : Local B) (hn : 2≤N) (w : Word (free N k)) (hp : ∀ i∈free N k,0<H i) :
    Stage B (Saddle.branch (share N) w (matrix B) 0 H) := by
  have hs : 0<Saddle.speed (matrix B) := one_div_pos.mpr (sqrt_pos.mpr h.mp)
  have hh := run_flat (matrix B) Finset.univ (launch (matrix B)) (piece (share N) w H) w.val
  refine ⟨h,(Cold.init _).run hs _ _ _,hh.1,?_⟩
  rw [Saddle.branch,hh.2.2.2]
  change 0<0+_
  rw [zero_add]
  exact peak_piece_pos (share_pos (by omega)) (exists_free hn k) hp w

namespace Stage
variable (K : Stage B A)
include K

lemma gain0 (k : ℕ) (p q : Ix N) : gain k 0 B A p q=0 := by
  rw [gain,cost,←K.near.mu,tariff_eq K.flat K.near.mp K.len K.start,K.near.eq,sub_self,mul_zero]
lemma load0 (k : ℕ) : load k 0 B A=coeff N := by
  funext p
  rw [load,K.gain0,sub_zero,sqrt_sq (coeff_pos _).le]
lemma factor0 (hn : 0<N) (k : ℕ) : factor k 0 B A=2*weight N := by
  rw [factor,K.load0,total_coeff hn,startT]
  norm_num
lemma update0 (hn : 0<N) (k : ℕ) : update k 0 B A=initial N := by
  simp only [update,K.load0,K.factor0 hn,taxD_zero,K.gain0,mul_zero,ite_self,add_zero]
  unfold initial share base
  simp
  rfl
end Stage

end PL01.Family.Coin.Fixed.Core.Star
