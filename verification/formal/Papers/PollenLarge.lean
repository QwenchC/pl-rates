import Papers.PollenCapacity
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Oracle
theorem arena (hh : Permit q ε ξ ω) (hr : Room ε ω R) (hd : 4 ≤ finrank ℝ E) :
    Nonempty (Haven E q ε ξ ω R) := by
  obtain ⟨A,ha,_⟩ := axis (⊥ : Submodule ℝ E) (by simp;omega) hh.good.x
  obtain ⟨f,_⟩ := extend_axes hh.good (ℝ ∙ A) (mem_span_singleton_self _) ha
    (by have := one_dim A;omega)
  have hz (z : E) : Perp {(0:E)} z := by simp [Perp]
  exact ⟨⟨⟨f.A,f.B,f.C,f.D,f.h,⟨⟨f.axes.aa,f.axes.bb,f.axes.ab,f.axes.cc,
    f.axes.ac,f.axes.bc,hz _,hz _,hz _⟩,f.h.x,f.h.m⟩,
    f.ad,f.bd,f.cd,f.dd,hz _⟩,hh,hr⟩⟩

lemma rank_side (f : Haven E q ε ξ ω R) (hd : finrank ℝ E=(k+1)+2) :
    finrank ℝ (side f.A)=k+2 := by
  have h : f.A ≠ 0 := by
    intro ho
    have hn := f.axes.aa
    rw [ho,inner_zero_left] at hn
    exact f.h.x.ne hn
  have hh := finrank_add_finrank_orthogonal (ℝ ∙ f.A)
  rw [finrank_span_singleton h] at hh
  unfold side
  omega

variable [MeasurableSpace E] [BorelSpace E]
theorem shared (f : Haven E q ε ξ ω R) (hd : finrank ℝ E=(k+1)+2)
    (hp : p=ε/(1+ε)) (hδ : 0 < δ) (hε : δ^2=ε) (hv : Precision δ ξ R ν)
    (hn : ∀ n ≥ k, allowance ν n ≤ ENNReal.ofReal (ξ^2/7)) (hr : r ∈ allRisks E p) :
    1-ε*(q.cost+30*ξ)-2*ξ^2 ≤ r := by
  obtain ⟨F,run⟩ := f.build_model hδ hε
  obtain ⟨hr,Ω,s,μ,P,hμ,hP,hg⟩ := hr
  exact reduce hr hn (integrated run hv hp hd (rank_side f hd) hP hg)

theorem universal (hh : Permit q ε ξ ω) (hp : p=ε/(1+ε)) :
    ∃ d : ℕ, ∀ r ∈ allRisks (Space d) p, 1-ε*(q.cost+30*ξ)-2*ξ^2 ≤ r := by
  obtain ⟨R,hR⟩ := Shield.room hh.ep hh.pos
  have hd := sqrt_pos.mpr hh.ep
  obtain ⟨ν,hν⟩ := precision hd hh.xp hR.pos
  obtain ⟨k,hk,hn⟩ := dimension hh.xp hν.pos
  have he : finrank ℝ (Space (k+1+2))=(k+1)+2 := by simp [Space]
  obtain ⟨f⟩ := arena hh hR (E:=Space (k+1+2)) (by omega)
  exact ⟨_,fun _ h => shared f he hp hd (sq_sqrt hh.ep.le) hν hn h⟩

end PL01.Family.Coin.Trails.Arc.Shield.Haven
