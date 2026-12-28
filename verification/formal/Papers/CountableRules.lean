import Family.IPTree
/-! Paper II §2. Countability of the witness and the infimum over the original family. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Interp

lemma level_countable (ι : Type*) [Countable ι] (n : ℕ) :
    Set.Countable {u : Req ι | level u ≤ n} := by
  have hh : Set.Countable (range (Req.start (ι:=ι))) := countable_range _
  induction n with
  | zero =>
    apply hh.mono
    rintro (_|_|_) hu
    · exact mem_range_self _
    · simp [level] at hu
    · simp [level] at hu
  | succ n ih =>
    have hc := (ih.prod ih).image (fun q => Req.combine q.1 q.2)
    have hd := (ih.prod (Set.finite_Iic n).countable).image (fun q => Req.refine q.1 q.2)
    apply (hh.union (hc.union hd)).mono
    rintro (i|⟨u,v⟩|⟨u,j⟩) hu
    · exact Or.inl (mem_range_self i)
    · simp only [mem_ofPred_eq,level,Nat.succ_le_succ_iff,max_le_iff] at hu
      exact Or.inr (Or.inl ⟨(u,v),hu,rfl⟩)
    · simp only [mem_ofPred_eq,level,Nat.succ_le_succ_iff,max_le_iff] at hu
      exact Or.inr (Or.inr ⟨(u,j),hu,rfl⟩)

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)}

omit [CompleteSpace E] in
lemma countable_witness {ι : Type*} [Countable ι] {d : ι → Site E}
    (h : Rules a m (range d) K) : ∃ U : Set (E × ℝ), U.Countable ∧ Rules a m (range d) U := by
  obtain ⟨y,hy⟩ := h.tree
  have hu := countable_iUnion (fun n => (level_countable ι n).image y)
  refine ⟨range y,hu.mono ?_,Window.rules hy⟩
  rintro _ ⟨u,rfl⟩
  exact mem_iUnion.mpr ⟨level u,u,show level u ≤ level u from le_rfl,rfl⟩

lemma Rules.original_inf (h : Rules a m S K) (hs : S.Nonempty) (hm : m≤1/2) (x : E) :
    IsGLB (cost m x '' K) ((smooth (h.model hs hm)).f x) := by
  let M := h.model hs hm
  refine ⟨?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact isMinOn_iff.mp (M.minimal x) y (subset_closure hy)
  intro v hv
  have hc : Continuous (cost m x) := by unfold cost energy;fun_prop
  have he : K ⊆ {w | v ≤ cost m x w} := fun _ hy => hv (mem_image_of_mem _ hy)
  exact closure_minimal he (isClosed_le continuous_const hc) (M.mem x)
end Interp
end PL01.Family
