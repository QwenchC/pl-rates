import Papers.PathError
/-! Paper III §8. Charging a whole path, one plane, or one contact atom. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


def debt (g : Data E) (Z : Fin 3 → ℝ → E) (i j : Fin 3) (t : ℝ) :=
  Gauge.slack g (g i).rest (Z i) j t

def fee (P : Law a) (g : Data E) (Z : Fin 3 → ℝ → E) (i j : Fin 3) :=
  ∫ t, debt g Z i j t ∂(P.law j).μ

def cost (P T : Law a) (g : Data E) (Z : Fin 3 → ℝ → E) :=
  charge P g 0 (Z 0) + charge T g 1 (Z 1)

def atom (T : Law a) (j : Fin 3) (t : ℝ) := (T.law j).μ.real {t}

omit [CompleteSpace E]
lemma travel (H : Walks a 0 g Z) (i : Fin 3) : Travel a (g i) (Z i) :=
  ⟨H.nn i,H.tip i,(g i).radius_nn a,H.travel i⟩

lemma nonneg (H : Walks a 0 g Z) (i j : Fin 3) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ debt g Z i j u := sub_nonneg.mpr (H.test i u hu j)

lemma debt_integrable (P : Law a) (H : Walks a 0 g Z) (i j : Fin 3) :
    Integrable (debt g Z i j) (P.law j).μ :=
  ((P.second j).mul_const _).sub ((P.law j).parts ((travel H i).speed.ac (g j))).1

lemma fee_pos (P : Law a) (H : Walks a 0 g Z) (i j : Fin 3) : 0 ≤ fee P g Z i j :=
  integral_nonneg_of_ae ((P.law j).range.mono (fun _ hu => nonneg H i j hu))

lemma atom_le (P : Law a) (H : Walks a 0 g Z) (i j : Fin 3) (t : ℝ) :
    atom P j t * debt g Z i j t ≤ fee P g Z i j := by
  have h := setIntegral_le_integral (s:={t}) (debt_integrable P H i j)
    ((P.law j).range.mono (fun _ hu => nonneg H i j hu))
  rw [integral_singleton,smul_eq_mul] at h
  exact h

lemma fee_le (P : Law a) (H : Walks a 0 g Z) (ha : 0<a) (i j : Fin 3) :
    fee P g Z i j ≤ charge P g i (Z i) := by
  apply le_trans _ (le_add_of_nonneg_right (integral_nonneg_of_ae
    (P.rest_pos g (travel H i).speed ha (Site.height ha (H.nn i)))))
  exact Finset.single_le_sum (f:=fee P g Z i) (fun l _ => fee_pos P H i l) (Finset.mem_univ j)

lemma charge_pos (P : Law a) (H : Walks a 0 g Z) (ha : 0<a) (i : Fin 3) :
    0 ≤ charge P g i (Z i) := (fee_pos P H i 0).trans (fee_le P H ha i 0)

lemma cost_pos (P T : Law a) (H : Walks a 0 g Z) (ha : 0<a) :
    0 ≤ cost P T g Z := add_nonneg (charge_pos P H ha _) (charge_pos T H ha _)

lemma fee0 (P T : Law a) (H : Walks a 0 g Z) (ha : 0<a) (j : Fin 3) :
    fee P g Z 0 j ≤ cost P T g Z :=
  (fee_le P H ha 0 j).trans (le_add_of_nonneg_right (charge_pos T H ha _))

lemma fee1 (P T : Law a) (H : Walks a 0 g Z) (ha : 0<a) (j : Fin 3) :
    fee T g Z 1 j ≤ cost P T g Z :=
  (fee_le T H ha 1 j).trans (le_add_of_nonneg_left (charge_pos P H ha _))

lemma paid (P T : Law a) (H : Walks a 0 g Z) (ha : 0<a)
    (hu : u ∈ Icc (0:ℝ) 1) (hb : 0<b) (hw : ∀ t ∈ Ioc u 1,b ≤ T.ω t) :
    a*b/2*‖T.err g (Z 1) u‖^2 ≤ cost P T g Z := by
  apply le_trans (T.error_bound g (travel H 1).speed ha (Site.height ha (H.nn 1)) hu hb hw)
  apply le_trans _ (le_add_of_nonneg_left (charge_pos P H ha _))
  exact le_add_of_nonneg_left (Finset.sum_nonneg (f:=fee T g Z 1) (fun j _ => fee_pos T H 1 j))

end Coin
end TwoQuery.Dual
end PL01.Family
