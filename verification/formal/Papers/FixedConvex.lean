import Papers.FixedMix
import Papers.FixedHomogeneous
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

variable {G : Smooth D}

lemma combine (hδ : 0<δ) (hf : State F δ) (hg : State G δ) (ha : 0<a) (hb : 0<b) (he : a+b=1) :
    ∃ K : Smooth (WithLp 2 (E × D)), State K δ ∧ ∀ A : Table, ∀ i,
      output K A i=a*output F A i+b*output G A i := by
  have a₀ := inv_pos.mpr (sqrt_pos.mpr ha)
  have b₀ := inv_pos.mpr (sqrt_pos.mpr hb)
  obtain ⟨K,hK,hh⟩ := simultaneous (sq_pos_of_pos hδ) (transformed hf.law a₀) (transformed hg.law b₀)
  have hx (A : Table) (i : ℕ) : output K A i=a*output F A i+b*output G A i := by
    rw [hh,scaled_out,scaled_out,inv_pow,inv_pow,sq_sqrt ha.le,sq_sqrt hb.le,div_inv_eq_mul,
      div_inv_eq_mul]
    ring
  refine ⟨K,⟨hK,?_⟩,hx⟩
  have hh' := hx unitRow 0
  simp only [output,start] at hh'
  rw [hh',mul_add,mul_left_comm _ a,mul_left_comm _ b,hf.norm,hg.norm]
  linarith only [he]

variable {ι : Type} {A : ι → Table}

def scores (δ : ℝ) (N : ℕ) (A : ι → Table) : Set (ι → ℝ) :=
  {z | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : CompleteSpace E) (F : Smooth E), State F δ ∧ ∀ i,z i=output F (A i) N}

theorem score_convex (hδ : 0<δ) :
    Convex ℝ (scores.{u} δ N A) := by
  intro x hx y hy a b ha hb he
  rcases ha.eq_or_lt with h|ha
  · rw [←h,zero_add] at he
    simpa only [←h,he,zero_smul,zero_add,one_smul] using hy
  rcases hb.eq_or_lt with h|hb
  · rw [←h,add_zero] at he
    simpa only [←h,he,zero_smul,add_zero,one_smul] using hx
  obtain ⟨E,sE,iE,cE,F,hf,ht⟩ := hx
  obtain ⟨D,sD,iD,cD,G,hg,hu⟩ := hy
  obtain ⟨K,hk,hout⟩ := combine hδ hf hg ha hb he
  refine ⟨_,_,_,_,K,hk,fun i => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ht,hu,hout]

end Coin.Fixed
end PL01.Family
