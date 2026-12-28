import Papers.FixedPile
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

variable {o : ℕ}

variable {s : ℕ}
variable {d : ℝ}

structure State (F : Smooth E) (δ : ℝ) : Prop where
  law : Model (δ^2) F
  norm : δ^2*F.f 0=1

lemma all_cost (h : State F δ) (hn : 2 ≤ N) (hd : 0<δ) (hu : δ ≤ 1/4)
    (hh : ∀ A ∈ pile N k δ, costly F N A) :
    Scene F N δ ∧ Done F N k (schedule N) := by
  refine ⟨⟨hn,hd,hu,h.law,h.norm,hh _ (by simp [pile]),hh _ (by simp [pile]),?_⟩,?_⟩
  · intro i hi j hj t ht
    exact hh _ (by simp only [pile,List.mem_cons,List.mem_append];exact Or.inr (Or.inr
      (Or.inl (pokes hi hj ht))))
  intro o i ho j hj
  apply hh
  simp only [pile,List.mem_cons,List.mem_append]
  refine Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨(o,i),ho,?_⟩)))
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

def target (N : ℕ) (δ r : ℝ) := 1/δ^2-baseline N+meshError N*δ*r^(chi N/2)
theorem some_table (h : State F δ) (hn : 2 ≤ N) (hd : 0<δ) (hu : δ ≤ 1/4)
    (hg : Grid δ r k) :
    ∃ A ∈ pile N k δ, output F A N ≤ target N δ r := by
  have h0 : F.f 0=1/δ^2 := (eq_div_iff (by positivity : δ^2≠0)).mpr (by rw [mul_comm,h.norm])
  by_contra! bad
  have hh : ∀ A ∈ pile N k δ, costly F N A := by
    intro A ha
    have hs := bad _ ha
    have hp := hg.pos
    rw [target,←h0,baseline] at hs
    unfold costly
    have hm := mesh_nn N
    linarith only [hs,show 0 ≤ meshError N*δ*r^(chi N/2) by positivity]
  obtain ⟨s,t⟩ := all_cost h hn hd hu hh
  have hx := s.resolution hg t
  rw [h0] at hx
  exact (bad (ideal N) (by simp [pile])).not_ge hx

end Coin.Fixed
end PL01.Family
