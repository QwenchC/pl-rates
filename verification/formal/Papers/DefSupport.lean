import Papers.ArcSlopes
/-! Incidence with an interior supporting line requires only ordered-field quantifiers. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

variable {F : ℝ → ℝ} [Full R]

lemma support_good (h : Map L F) (κ : Param) (d c : α → ℝ)
    (hd : Scalar L R d) (hc : Scalar L R c) :
    Good L R (fun z => Support κ F (d z) (c z)) := by
  unfold Support
  refine Good.both ((Scalar.zero.lt hd).both (hd.lt (.cst _))) ?_
  apply Good.all
  let e := Scalar.snd L R
  exact ((Scalar.zero.lt e).both (e.lt (.cst _))).implies
    (((h hd.fst).add (((Scalar.cst (-κ.p)).mul hc.fst).mul (e.sub hd.fst))).le (h e))

omit [Full R] in
lemma positive_root (h : Scalar L R f) (hn : 0<n) (ha : ∀ x, 0≤g x)
    (he : ∀ x, g x^n=f x) : Scalar L R g := by
  apply Scalar.of_graph
  let v := Scalar.snd L R
  refine ((Scalar.zero.le v).both ((v.pow n).eq h.fst)).iff fun z => ?_
  rw [← he]
  refine ⟨fun e => ?_,fun e => ?_⟩
  · exact (pow_left_inj₀ (ha _) e.1 hn.ne').mp e.2.symm
  rw [← e];exact ⟨ha _,rfl⟩

lemma powers {F : ℝ → ℝ} (hn : 0<n) (h : ∀ x, 0≤F x) :
    Map L (fun x => F x^n) ↔ Map L F := by
  constructor
  · intro hF α S _ u hu
    exact positive_root (hF hu) hn (fun z => h _) (fun _ => rfl)
  intro hF α S _ u hu
  exact (hF hu).pow n

end Rates

end PL01.Family.RealSigns
