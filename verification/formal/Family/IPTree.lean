import Family.IPResult
/-! An explicit grammar. Every finite prefix uses only finitely many constraints for finite input. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

inductive Req (ι : Type*) where
  | start (i : ι)
  | combine (u v : Req ι)
  | refine (u : Req ι) (n : ℕ)

def level {ι : Type*} : Req ι → ℕ
  | .start _ => 0
  | .combine u v => max (level u) (level v) + 1
  | .refine u n => max (level u) n + 1

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {z : Req ι → E × ℝ} {N : ℕ}

structure Window (a m : ℝ) (d : ι → Site E) (z : Req ι → E × ℝ) (N : ℕ) : Prop where
  root : ∀ i, z (.start i) = (d i).lift m
  nn : ∀ u, level u ≤ N → 0 ≤ energy m (z u)
  obs : ∀ i u, level u ≤ N →
    ((d i).lift m).2 + ⟪(d i).g + m • (d i).y,(z u).1-(d i).y⟫ ≤ (z u).2
  combine : ∀ u v, level (.combine u v) ≤ N → z (.combine u v) = half (z u) (z v)
  descend : ∀ u n, level (.refine u n) ≤ N → Next a m (time n) (z u) (z (.refine u n))

def Rules.eval (H : Rules a m (range d) K) (f : K → ℕ → E × ℝ)
    (hf : ∀ u n, f u n ∈ K) : Req ι → K
  | .start i => ⟨_, H.first _ (mem_range_self i)⟩
  | .combine u v => ⟨_,H.midpoint _ (H.eval f hf u).property _ (H.eval f hf v).property⟩
  | .refine u n => ⟨_,hf (H.eval f hf u) n⟩

omit [CompleteSpace E] in
lemma Rules.tree (H : Rules a m (range d) K) :
    ∃ y, ∀ n, Window a m d y n := by
  choose f hf hg using fun u : K => H.step u.val u.property
  let R := H.eval f hf
  refine ⟨fun u => (R u).val,fun n =>
    ⟨?_,fun u _ => H.nn _ (R u).property,fun i u _ =>
    H.contact _ (mem_range_self i) _ (R u).property,?_,?_⟩⟩
  · intro i
    simp [R,Rules.eval]
  · intro u v _
    simp [R,Rules.eval]
  · intro u k _
    simpa [R,Rules.eval] using hg (R u) k

omit [CompleteSpace E] in
lemma Window.rules (H : ∀ n, Window a m d z n) : Rules a m (range d) (range z) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,(H 0).root i⟩
  · rintro _ ⟨u,rfl⟩
    exact (H _).nn _ (le_refl (level u))
  · rintro _ ⟨i,rfl⟩ _ ⟨u,rfl⟩
    exact (H _).obs i _ (le_refl (level u))
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact ⟨_,(H _).combine u v (le_refl _)⟩
  · rintro _ ⟨u,rfl⟩ n
    exact ⟨_,mem_range_self _,(H _).descend u n (le_refl _)⟩

theorem tree_equiv [Nonempty ι] (ha : 0 < a) (hm : m ≤ 1/2) (d : ι → Site E) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) (range d)) ↔
      ∃ y, ∀ n, Window a m d y n :=
  (interpolation ha hm (range_nonempty d)).trans
    ⟨fun ⟨_,h⟩ => h.tree,fun ⟨_,h⟩ => ⟨_,Window.rules h⟩⟩

lemma level_finite (ι : Type*) [Finite ι] (n : ℕ) :
    Set.Finite {u : Req ι | level u ≤ n} := by
  have hh : Set.Finite (range (Req.start (ι:=ι))) := finite_range _
  induction n with
  | zero =>
    apply hh.subset
    rintro (_|_|_) hu
    · exact mem_range_self _
    · simp [level] at hu
    · simp [level] at hu
  | succ n ih =>
    have hc := (ih.prod ih).image (fun q => Req.combine q.1 q.2)
    have hd := (ih.prod (Set.finite_Iic n)).image (fun q => Req.refine q.1 q.2)
    apply (hh.union (hc.union hd)).subset
    rintro (i|⟨u,v⟩|⟨u,j⟩) hu
    · exact Or.inl (mem_range_self i)
    · simp only [mem_ofPred_eq,level,Nat.succ_le_succ_iff,max_le_iff] at hu
      exact Or.inr (Or.inl ⟨(u,v),hu,rfl⟩)
    · simp only [mem_ofPred_eq,level,Nat.succ_le_succ_iff,max_le_iff] at hu
      exact Or.inr (Or.inr ⟨(u,j),hu,rfl⟩)
