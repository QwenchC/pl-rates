import Papers.FixedTransfer
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

variable {G M T S H J : ℕ → E} {d : ℝ}

lemma small_rem (h : Supports F) (x V : E) :
    rem F x (x-V) ≤ ‖negGrad F (x-V)-negGrad F x‖*‖V‖ := by
  have hv := rem_add F x (x-V) x
  rw [sub_sub_cancel,show rem F x x=0 by simp [rem]] at hv
  linarith only [hv,rem_nonneg h (x-V) x,real_inner_le_norm (negGrad F (x-V)-negGrad F x) V]

lemma perturbed (ha : Mode α) (hi : 1 ≤ i) (ht : i<n)
    (h : Supports F) (hv : ‖V‖ ≤ L) (hd : 0 ≤ d)
    (hs : α=0 → ‖negGrad F (x-V)-negGrad F x‖ ≤ d) :
    shiftRate n α i*rem F x (x-V) ≤ L*d := by
  have hb := less ha hi ht
  rcases ha with ho|ho
  · exact (mul_le_of_le_one_left (rem_nonneg h _ _) hb.2.le).trans ((small_rem h x V).trans
      (by rw [mul_comm L];exact mul_le_mul (hs ho) hv (norm_nonneg _) hd))
  rw [ho,shiftRate,sub_self,zero_mul,zero_div,zero_mul]
  exact mul_nonneg ((norm_nonneg _).trans hv) hd

structure Trial (F : Smooth E) (n : ℕ) (δ d L α : ℝ)
    (G M T S H : ℕ → E) (V Z : E) : Prop where
  ok : Supports F
  scale : ‖V‖ ≤ L
  err : 0 ≤ d
  len : 0<n
  mode : Mode α
  orig : ∀ i ≤ n, negGrad F (T i)=G i
  diff : ∀ i<n, negGrad F (S i)-G i=H i
  tail : ∀ i<n, M i=node n (i+1) • G (i+1)+M (i+1)
  stop : M n=0
  prev : ∀ i, 1 ≤ i → i<n →
    tip F (T i)-tip F (T (i-1))=G i+(2:ℝ) • (Z-G i-M i)
  pos : ∀ i, 1 ≤ i → i ≤ n →
    S i=T i-shiftRate n α i • V+offset n α H i
  tight : ∀ i<n, fee F (T i) (T (i+1)) ≤ L*√δ
  shift : α=0 → ∀ i, 1 ≤ i → i<n → ‖negGrad F (T i-V)-G i‖ ≤ d
  small : ∀ i, 1 ≤ i → i<n → ⟪G i-G (i+1),V⟫ ≤ L*√δ
  mass : ∀ i, 1 ≤ i → i<n → -‖H i‖^2/4-L*√δ ≤ ⟪Z,H i⟫
  common : F.f (T n) ≤ F.f (S n)+L*√δ

namespace Trial
variable (m : Trial F n δ d L α G M T S H V Z)
include m
lemma valid : Suffix F n (L*(√δ+d)) α G M T S H V Z := by
  have hl := (norm_nonneg _).trans m.scale
  have hd := m.err
  have hu := mul_nonneg hl hd
  have hb : L*√δ ≤ L*(√δ+d) := by linarith
  refine ⟨m.ok,by positivity,m.len,m.mode,m.orig,m.diff,m.tail,m.stop,m.prev,m.pos,
    fun _ hi => (m.tight _ hi).trans hb,?_,?_,?_,m.common.trans (by gcongr)⟩
  · intro i hi ht
    apply le_trans (perturbed m.mode hi ht m.ok m.scale hd ?_)
    · linarith only [mul_nonneg hl (sqrt_nonneg δ)]
    intro h
    rw [m.orig i ht.le]
    exact m.shift h i hi ht
  · intro i hi ht
    have hh := less m.mode hi ht
    exact (mul_le_mul_of_nonneg_left (m.small i hi ht) hh.1).trans
      ((mul_le_of_le_one_left (by positivity) hh.2.le).trans hb)
  intro i hi ht
  exact le_trans (by linarith only [hb]) (m.mass i hi ht)

theorem transfer :
    ⟪α • G 1+factor n α • M 0,H 0⟫ ≤ 25^n*‖H 0‖^2+(9*25^n*L)*(√δ+d) := by
  linarith only [m.valid.transfer]
end Trial

end Coin.Fixed
end PL01.Family
