import Papers.Polar
/-! Paper IV. Horizontal minimization uses coercivity only on one line at a time.
Upper semicontinuity of the value suffices. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

open Metric
variable {S : Set R2} {d n g : R2} {m : ℝ}

variable {F : R2 → ℝ} {Y : R2 → Set R2}


def atY (x y : ℝ) : R2 := !₂[x,y]

lemma of_coords (P : R2) : atY (P 0) (P 1)=P := by
  ext i;fin_cases i <;> rfl

def floor (F : R2 → ℝ) (u : ℝ) := sInf (range (fun x => F (atY x u)))

def Support (F : R2 → ℝ) (ℓ : ℝ) (P g : R2) : Prop :=
  ∀ Q, F P + ⟪Q-P,g⟫ + Motion.quad (ℓ:=ℓ) (Q-P) ≤ F Q

structure Landscape (F : R2 → ℝ) (Y : R2 → Set R2) (ℓ p : ℝ) : Prop where
  low : -1 ≤ ℓ
  hp : 0<p
  at0 : F 0 ≤ 0
  cont : Continuous F
  base : ∀ P,Motion.quad (ℓ:=ℓ) P ≤ F P
  compact : ∀ P,IsCompact (Y P)
  nonempty : ∀ P,(Y P).Nonempty
  support : ∀ P, ∀ g ∈ Y P, Support F ℓ P g
  pair : ∀ P,P≠0 → PairBound (Y P) (2*p*F P)
  horizontal : ∀ P,(∀ x : ℝ,F P ≤ F (atY x (P 1))) →
    ∃ g ∈ Y P, ∃ d ∈ Y P, g 0 ≤ 0 ∧ 0 ≤ d 0

namespace Landscape
variable (L : Landscape F Y ℓ p)
include L

lemma bottom_at (y : ℝ) : ∃ x : ℝ,F (atY x y)=floor F y ∧
    ∀ u : ℝ, F (atY x y) ≤ F (atY u y) := by
  let c := F (atY 0 y)
  let R := √|2*c-ℓ*y^2|
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hx : (Icc (-R) R).Nonempty := ⟨0,neg_nonpos.mpr hr,hr⟩
  have h : Continuous (fun x : ℝ => F (atY x y)) := by
    apply L.cont.comp
    unfold atY
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  obtain ⟨x,_,hm⟩ := isCompact_Icc.exists_isMinOn hx h.continuousOn
  have hu (u : ℝ) : F (atY x y) ≤ F (atY u y) := by
    by_cases hi : u ∈ Icc (-R) R
    · exact hm hi
    have hh : R < |u| := lt_of_not_ge (fun he => hi (abs_le.mp he))
    have hb : (u^2+ℓ*y^2)/2 ≤ F (atY u y) := L.base (atY u y)
    have h0 : F (atY x y) ≤ c := hm (show (0:ℝ) ∈ Icc (-R) R from ⟨neg_nonpos.mpr hr,hr⟩)
    have ht := pow_le_pow_left₀ hr hh.le 2
    rw [sq_abs,show R^2=|2*c-ℓ*y^2| from sq_sqrt (abs_nonneg _)] at ht
    linarith only [h0,hb,ht,le_abs_self (2*c-ℓ*y^2)]
  refine ⟨x,?_,hu⟩
  have hg : IsLeast (range (fun u => F (atY u y))) (F (atY x y)) :=
    ⟨mem_range_self x,by rintro _ ⟨u,rfl⟩;exact hu u⟩
  exact hg.csInf_eq.symm

lemma below (P : R2) : floor F (P 1) ≤ F P := by
  obtain ⟨x,hx,h⟩ := L.bottom_at (P 1)
  simpa only [hx,of_coords] using h (P 0)

lemma upper : UpperSemicontinuous (floor F) := by
  intro y z hz
  obtain ⟨x,hx,_⟩ := L.bottom_at y
  have hc : Continuous (fun t : ℝ => F (atY x t)) := by
    apply L.cont.comp
    unfold atY
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  filter_upwards [(hc.tendsto y).eventually (gt_mem_nhds (hx.trans_lt hz))] with t ht
  exact lt_of_le_of_lt (L.below (atY x t)) ht

end Landscape

end PL01.Family.PG.Fan
