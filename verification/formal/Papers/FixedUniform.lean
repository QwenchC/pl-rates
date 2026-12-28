import Papers.FixedLottery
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

variable {p : ℝ}
def top (N : ℕ) (δ r : ℝ) := 1-2*weight N^2*δ^2+meshError N*δ^3*r^(chi N/2)
def Guaranty (p : ℝ) (N : ℕ) (m : ℕ) (A : Fin m → Table) (c : Fin m → ℝ) (s : ℝ) :=
  (∀ i,0 ≤ c i) ∧ ∑ i,c i=1 ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (F : Smooth E), ConvexPL p F → F.f 0=1 → ∑ i,c i*output F (A i) N ≤ s

lemma prepare (hd : 0<δ) (hp : p=δ^2/(1+δ^2)) (hF : ConvexPL p F)
    (h0 : F.f 0=1) : State (scaled F hd) δ := by
  rw [hp] at hF
  exact ⟨transformed hF hd,by rw [scaled_f,smul_zero,h0];field_simp⟩

theorem many (hn : 2 ≤ N) (hd : 0<δ) (hu : δ ≤ 1/4)
    (hp : p=δ^2/(1+δ^2)) (hg : Grid δ r k) :
    ∃ (A : Fin (budget N k) → Table) (c : Fin (budget N k) → ℝ),
      Guaranty.{u} p N (budget N k) A c (top N δ r) := by
  rw [←size_pile hn k δ]
  obtain ⟨c,hc,hq,hm⟩ := probabilities.{u} hn hd hu hg
  let L := pile N k δ
  refine ⟨L.get,c,hc,hq,?_⟩
  intro E _ _ _ F hF h0
  have hs := hm E _ (prepare hd hp hF h0)
  simp only [scaled_out,←mul_div_assoc,←Finset.sum_div] at hs
  rw [div_le_iff₀ (by positivity)] at hs
  refine hs.trans_eq ?_
  unfold target top baseline
  field_simp

end Coin.Fixed
end PL01.Family
