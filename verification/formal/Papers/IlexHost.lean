import Papers.DefinableMaximum
import Family.IPFinite
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped Classical RealInnerProductSpace
open Interp Module
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Logic} {ι : Type} {l p u : ℝ} {f g : α → ℝ}

namespace Charts
/-- Interpolation after an arbitrary isometric linear embedding of the data. -/
def FitsAfter (p l : ℝ) (D : ι → Site E) :=
  ∃ J : Host E, ∃ F : Smooth J.V, Realizes F p l (range (J.post ∘ D))
def DescribesAfter (L : Logic) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : Type) (p l : ℝ) :=
  ∀ {α : Type} {R : Subring (α → ℝ)} [Full R] {D : α → ι → Site E},
    Samples L R D → Good L R (fun z => FitsAfter p l (D z))

variable [FiniteDimensional ℝ E] {i j₀ : ι} {t q : ℝ}

lemma enlarge {D : ι → Site E} (H : Fits p l D) : FitsAfter p l D := by
  let J : Host E := {V:=E,send:=LinearIsometry.id}
  have he : J.post ∘ D=D := by rfl
  exact ⟨J,by rw [he];exact H⟩

def Can (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (i : ι) (p l t q : ℝ) :=
  ∃ x g v : E, ∃ b, 0<b ∧ FitsAfter p l (duo i x g v b t q)

lemma achieved_after (H : Valid p l) (hd : 2≤finrank ℝ E) (h : ℝ) (i : ι) :
    Can E i p l h (rate p l h) := by
  obtain ⟨x,g,v,b,hb,he⟩ := achieved H hd h i
  exact ⟨x,g,v,b,hb,enlarge he⟩

omit [FiniteDimensional ℝ E] in
lemma ceiling_after (H : Valid p l) (hne : j₀≠i) (hv : Can E i p l t q) : q≤rate p l t := by
  obtain ⟨x,g,v,b,hb,J,F,hl,hf,he,hs⟩ := hv
  have h₀ := hs _ (mem_range_self i)
  have h₁ := hs _ (mem_range_self j₀)
  simp only [Function.comp_apply,duo,ite_true,ite_eq_right hne,Host.post] at h₀ h₁
  have hu := (exact_rate H t).upper F hf hl (fun y => he.1 (mem_range_self y)) (J.send x) 1
  rw [Function.iterate_one,step,h₀.2,h₀.1,pow_one,← map_smul,← map_sub,h₁.1] at hu
  exact le_of_mul_le_mul_right hu hb

lemma can_test [Full R] (H : DescribesAfter L E ι p l) (i : ι)
    (hh : Scalar L R f) (hq : Scalar L R g) :
    Good L R (fun z => Can E i p l (f z) (g z)) := by
  unfold Can
  apply Good.vex
  intro β S _ j e X hx
  apply Good.vex
  intro γ T _ k h Y hy
  apply Good.vex
  intro δ U _ l a W hw
  apply Good.ex
  have hb := Scalar.snd L U
  have I := (e.comp h).comp a
  exact (Scalar.zero.lt hb).both (H (data_duo i ((hx.comp (h.comp a)).fst) (hy.comp a).fst hw.fst
    hb (hh.comp I).fst (hq.comp I).fst))

theorem obstruction_after (H : Interior p l) (hd : 2≤finrank ℝ E) (hne : j₀≠i)
    (h : DescribesAfter poly E ι p l) : Rates.Accept (√((p-l)/(p*(1-l)))) := by
  apply (Rates.classification H (show 0<1 by decide)).mp
  simp only [pow_one]
  apply map_graph.mpr
  intro α R _ f g hf hg
  let M (z : α) (y : ℝ) := Can E i p l (f z) y → y≤g z
  have hm := Good.all (D:=M)
    ((can_test h i hf.fst (Scalar.snd _ _)).implies ((Scalar.snd _ _).le hg.fst))
  refine ((can_test h i hf hg).both hm).iff fun z => ?_
  constructor
  · rintro ⟨a,b⟩
    exact le_antisymm (b _ (achieved_after H.valid hd _ i)) (ceiling_after H.valid hne a)
  intro he
  refine ⟨by rw [← he];exact achieved_after H.valid hd _ i,?_⟩
  intro y hy
  exact (ceiling_after H.valid hne hy).trans_eq he
end Charts

end PL01.Family.RealSigns
