import Papers.TwoSites
import Papers.RateDecision
/-! A quantified maximum recovers the entire step graph from any fixed-dimensional data predicate. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {Q : α → Prop} {x y : ℝ}
open scoped RealInnerProductSpace
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {X Y W : α → E}
open Interp Interp.Billiard
namespace Charts
variable {a l d s t w r : α → ℝ}
variable {P : α → Arena E ι}

variable {D : α → ι → Site E}
variable {p b : ℝ} [FiniteDimensional ℝ E] 
variable {ℓ q h : ℝ} {i j₀ : ι}

omit [FiniteDimensional ℝ E] in
lemma data_duo (i : ι) (hx : Vec L R X) (hg : Vec L R Y) (hv : Vec L R W)
    (hb : Scalar L R t) (hh : Scalar L R f) (hq : Scalar L R g) :
    Samples L R (fun z => duo i (X z) (Y z) (W z) (t z) (f z) (g z)) := by
  constructor <;> intro j <;> by_cases e : j=i <;> simp only [duo,e,ite_true,ite_false]
  · exact hx
  · exact hx.sub (hg.smul hh)
  · exact hb
  · exact hq.mul hb
  · exact hg
  · exact hv

lemma possible [Full R] (H : Describes L E ι p ℓ) (i : ι) (hh : Scalar L R f) (hq : Scalar L R g) :
    Good L R (fun z => Possible E i p ℓ (f z) (g z)) := by
  unfold Possible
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

theorem extract (H : Valid p ℓ) (hd : 2≤finrank ℝ E) (hne : j₀≠i)
    (h : Describes L E ι p ℓ) : Map L (rate p ℓ) := by
  apply map_graph.mpr
  intro α R _ f g hf hg
  have hc := possible h i hf hg
  let M (z : α) (y : ℝ) := Possible E i p ℓ (f z) y → y≤g z
  let y := Scalar.snd L R
  have hm := Good.all (D:=M) ((possible h i hf.fst y).implies (y.le hg.fst))
  apply (hc.both hm).iff
  intro z
  constructor
  · rintro ⟨a,b⟩
    exact le_antisymm (b _ (achieved H hd _ i)) (ceiling H hne a)
  intro he
  refine ⟨by rw [← he];exact achieved H hd _ i,?_⟩
  intro u hu
  exact (ceiling H hne hu).trans_eq he

theorem obstruction (H : Interior p ℓ) (hd : 2≤finrank ℝ E) (hne : j₀≠i)
    (h : Describes poly E ι p ℓ) : Rates.Accept (√((p-ℓ)/(p*(1-ℓ)))) := by
  apply (Rates.classification H (show 0<1 by decide)).mp
  simp only [pow_one]
  exact extract H.valid hd hne h

theorem classification [Fintype ι] (hp : 0<p) (hu : p<1) (hl : 0≤ℓ) (hb : ℓ<p)
    (hd : 2≤finrank ℝ E) (hm : 2≤Fintype.card ι) :
    Describes poly E ι p ℓ ↔ Rates.Accept (√((p-ℓ)/(p*(1-ℓ)))) := by
  have := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1<Fintype.card ι)
  obtain ⟨i,j,e⟩ := exists_pair_ne ι
  exact ⟨obstruction ⟨hp,hu,by linarith,hb⟩ hd e,rational hp hu hl hb⟩

end Charts

end PL01.Family.RealSigns
