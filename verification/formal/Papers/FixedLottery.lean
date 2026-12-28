import Papers.FixedMass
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

variable {ι : Type} [Fintype ι] [Nonempty ι] {S : Set (ι → ℝ)}
theorem separate (h : Convex ℝ S) (hm : ∀ x ∈ S,∃ i, x i ≤ r) :
    ∃ c : ι → ℝ, (∀ i,0 ≤ c i) ∧ ∑ i,c i=1 ∧ ∀ x ∈ S, ∑ i,c i*x i ≤ r := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨g,a,hg,ha⟩ := hyperplane h hm
    exact lottery hg ha hn
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fun j => if j=i then 1 else 0,fun j => by dsimp;split <;> norm_num,
    by simp,fun x hx => (hn ⟨x,hx⟩).elim⟩

theorem probabilities (hn : 2 ≤ N) (hd : 0<δ) (hu : δ ≤ 1/4) (hg : Grid δ r k) :
    let L := pile N k δ
    ∃ c : Fin L.length → ℝ, (∀ i,0 ≤ c i) ∧ ∑ i,c i=1 ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (F : Smooth E), State F δ → ∑ i,c i*output F (L.get i) N ≤ target N δ r := by
  let L := pile N k δ
  have : Nonempty (Fin L.length) := ⟨⟨0,by simp [L,pile]⟩⟩
  have hh : ∀ x ∈ scores.{u} δ N L.get, ∃ i,x i ≤ target N δ r := by
    rintro x ⟨E,a,b,c,F,hF,he⟩
    obtain ⟨A,hA,hx⟩ := some_table hF hn hd hu hg
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hA
    exact ⟨i,by rw [he,hi];exact hx⟩
  obtain ⟨c,hc,hq,hm⟩ := separate (score_convex hd) hh
  exact ⟨c,hc,hq,fun _ _ _ _ F hF => hm (fun i => output F (L.get i) N)
    ⟨_,_,_,_,F,hF,fun _ => rfl⟩⟩

end Coin.Fixed
end PL01.Family
