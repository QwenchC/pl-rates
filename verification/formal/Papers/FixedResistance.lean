import Papers.FixedProtocol
import Papers.FixedUniform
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

variable {N : ℕ} {G H M T S : ℕ → E}

open Module Ill Batch
variable {p : ℝ}
lemma total_weight (n : ℕ) : weight (n+1)=mass n := by
  have hv : 2*half=√2 := by
    apply (sq_eq_sq₀ (by linarith only [mid.1]) (sqrt_nonneg _)).mp
    rw [mul_pow,half_sq,sq_sqrt (by norm_num)]
    norm_num
  rw [weight,Nat.cast_add,Nat.cast_one,hv,mass]
  ring

def bottom (N : ℕ) (δ : ℝ) := 1-2*weight N^2*δ^2
theorem resistance [FiniteDimensional ℝ E] (hn : 0<N) (hd : 0<δ) (he : p=δ^2/(1+δ^2))
    (hm : N+1 ≤ finrank ℝ E) :
    ∃ F : Smooth E, ConvexPL p F ∧ F.f 0=1 ∧ ∀ A : Table, bottom N δ ≤ output F A N := by
  have hp : 0<p := by rw [he];positivity
  have ht : p<1 := by rw [he,div_lt_one (by positivity)];linarith
  have hv : p/(1-p)=δ^2 := by rw [he];field_simp;ring
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨F,hF,h0,_,hx⟩ := all_span (M:=fun A : Table => strategy (E:=E) A) hp ht
    (fun A => inside A) hm
  refine ⟨F,hF,h0,fun A => ?_⟩
  have hh := hx A
  rw [execution,floorRate,hv,←total_weight] at hh
  exact hh

def values (p : ℝ) (N m : ℕ) : Set ℝ :=
  {r | ∃ A c, Guaranty.{0} p N m A c r}

def Wm (p : ℝ) (N m : ℕ) := sInf (values p N m)

lemma universal (hn : 0<N) (hd : 0<δ) (he : p=δ^2/(1+δ^2))
    {m : ℕ} (hr : r ∈ values p N m) : bottom N δ ≤ r := by
  obtain ⟨A,c,hc,hq,h⟩ := hr
  obtain ⟨F,hF,h0,ha⟩ := resistance hn hd he (E:=EuclideanSpace ℝ (Fin (N+1))) (by simp)
  apply le_trans _ (h _ _ hF h0)
  have hv := Finset.sum_le_sum (s:=Finset.univ) (fun i => fun _ =>
    mul_le_mul_of_nonneg_left (ha (A i)) (hc i))
  rwa [←Finset.sum_mul,hq,one_mul] at hv

theorem many_tables (hn : 2 ≤ N) (hd : 0<δ) (hu : δ ≤ 1/4)
    (he : p=δ^2/(1+δ^2)) (hg : Grid δ r k) :
    bottom N δ ≤ Wm p N (budget N k) ∧ Wm p N (budget N k) ≤ top N δ r := by
  have h : top N δ r ∈ values p N (budget N k) := many hn hd hu he hg
  have hx : ∀ s ∈ values p N (budget N k),bottom N δ ≤ s := fun _ => universal (by omega) hd he
  exact ⟨le_csInf ⟨_,h⟩ hx,csInf_le ⟨_,hx⟩ h⟩

end Coin.Fixed
end PL01.Family
