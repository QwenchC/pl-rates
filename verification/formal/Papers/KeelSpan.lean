import Papers.FleetParameters
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}

def spread (G : Ix N → E) (i : ℕ) := G (Fin.ofNat _ i)
def entered (G : Ix N → E) (n : ℕ) :=
  Submodule.span ℝ (Set.range fun i : Fin (n+1) => spread G i.val)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma spread_eq (G : Ix N → E) (p : Ix N) : spread G p.val=G p := by
  rw [spread,show Fin.ofNat (N+1) p.val=p by ext;simp [Fin.ofNat,Nat.mod_eq_of_lt p.isLt]]

omit [FiniteDimensional ℝ E] in section
lemma old (G : Ix N → E) (hi : i≤ n) : spread G i∈entered G n :=
  subset_span (Set.mem_range.mpr ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩)

lemma index (G : Ix N → E) (hp : p.val≤ n) : G p∈entered G n :=
  by rw [←spread_eq G p];exact old G hp

lemma entered_zero (G : Ix N → E) : entered G 0=ℝ ∙ G 0 := by
  have he : (Set.range fun p : Fin (0+1) => spread G p.val)={G 0} := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      have h : i=0 := by ext;omega
      rw [h]
      exact spread_eq G 0
    rintro rfl
    exact ⟨0,spread_eq G 0⟩
  rw [entered,he]

lemma entered_succ (G : Ix N → E) (n : ℕ) :
    entered G (n+1)=extended (entered G n) (spread G (n+1)) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    dsimp only
    rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with h|h
    · rw [h]
      exact mem_sup_right (mem_span_singleton_self _)
    exact mem_sup_left (old G (Nat.le_of_lt_succ h))
  refine sup_le (span_le.mpr ?_) (span_le.mpr (Set.singleton_subset_iff.mpr (old _ le_rfl)))
  rintro _ ⟨i,rfl⟩
  exact old _ i.isLt.le

lemma fix_prefix (h : ∀ i≤ n,spread H i=spread G i) :
    entered H n=entered G n := by
  have he : (fun i : Fin (n+1) => spread H i.val)=fun i => spread G i.val :=
    funext fun _ => h _ (Nat.le_of_lt_succ (Fin.isLt _))
  rw [entered,entered,he]

lemma expanded (hx : x∈entered G n) :
    ∃ f : ℕ → ℝ,∑ j∈Finset.range (n+1),f j • spread G j=x := by
  obtain ⟨c,h⟩ := (mem_span_range_iff_exists_fun ℝ).mp hx
  let f := fun i => c (Fin.ofNat (n+1) i)
  refine ⟨f,?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  apply Eq.trans _ h
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [show Fin.ofNat (n+1) j.val=j by ext;simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt]]

lemma proper_span (hg : LinearIndependent ℝ G) (hn : n<N) :
    spread G (n+1)∉entered G n := by
  let p : Ix N := ⟨n+1,Nat.succ_lt_succ hn⟩
  have hp : p∉{q : Ix N | q.val≤ n} := Nat.not_succ_le_self _
  have sub : entered G n ≤ span ℝ (G '' {q : Ix N | q.val≤ n}) := by
    apply span_mono
    rintro y ⟨i,rfl⟩
    exact ⟨⟨i.val,by have := i.isLt;omega⟩,Nat.le_of_lt_succ i.isLt,
      (spread_eq G ⟨i.val,by have := i.isLt;omega⟩).symm⟩
  change spread G p.val∉_
  rw [spread_eq]
  exact fun h => hg.notMem_span_image hp (sub h)
end

end PL01.Family.Coin.Fixed.Core.Star.Play
