import Papers.TableCompact
import Papers.Nested
/-! Paper II §11. Passing every table and path constraint to the same limit. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Interp.Table
variable {n k : ℕ} {a m t : ℝ} {q : ℕ → ℝ}
variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}
variable {Y : Fin (n+1) → ℕ → E} {X : Fin (n+1) → ℝ → E}

variable {f : ℕ → Fin (n+1) → Site E} {Z : ℕ → Fin (n+1) → ℝ → E}

lemma agree {V : Type*} [TopologicalSpace V] [T2Space V] {f g : ℕ → V} {x y : V}
    (hf : Tendsto f along (𝓝 x)) (hg : Tendsto g along (𝓝 y)) (h : ∀ j, f j = g j) : x=y :=
  tendsto_nhds_unique (hf.congr' (Eventually.of_forall h)) hg

omit [CompleteSpace E] in
lemma Settles.matching (S : Settles f Z d X) (H : ∀ j, Matches A (f j)) :
    Matches A d := by
  intro i
  have hs := tendsto_finsetSum (Finset.Iio i) (fun l _ => (S.pg l).const_smul (A i l))
  exact agree (S.px i) ((S.px 0).sub hs) (fun j => H j i)

omit [CompleteSpace E] in
lemma Settles.feasible (S : Settles f Z d X) (H : ∀ j, Walks a m (f j) (Z j)) :
    Walks a m d X := by
  have hr (i) : Tendsto (fun j => (f j i).rest) along (𝓝 (d i).rest) :=
    (S.pv i).sub (((S.pg i).norm.pow 2).div_const 2)
  have hy (i) : Tendsto (fun j => (f j i).y) along (𝓝 (d i).y) := (S.px i).sub (S.pg i)
  refine ⟨fun i => ge_of_tendsto (hr i) (Eventually.of_forall (fun j => (H j).nn i)),?_,?_,?_,?_⟩
  · intro i
    exact agree (S.pw i 1 (right_mem_Icc.mpr zero_le_one)) (hy i) (fun j => (H j).tip i)
  · intro i u hu v hv
    have hz := (((hr i).const_mul 2).div_const a).sqrt
    exact le_of_tendsto_of_tendsto' ((S.pw i u hu).sub (S.pw i v hv)).norm
      (hz.const_mul |u-v|) (fun j => (H j).travel i u hu v hv)
  · intro i u hu l
    have hd := (S.pw i u hu).sub (hy l)
    have ht := ((hr l).add ((S.pg l).inner (𝕜 := ℝ) hd)).sub ((hd.norm.pow 2).const_mul (m/2))
    exact le_of_tendsto_of_tendsto' ht ((hr i).const_mul (u^2)) (fun j => (H j).test i u hu l)
  · intro hm i l
    have hw := fun r => S.pw r 0 (left_mem_Icc.mpr zero_le_one)
    exact agree (hw i) (hw l) (fun j => (H j).common hm i l)

theorem maximum (ha : 0<a) (hm : m≤0) (hs : 0≤a+m)
    (A : Fin (n+1) → Fin (n+1) → ℝ) : IsGreatest (trueSet A a m) (optimum A a m) := by
  have hb := true_bound (A:=A) ha hm hs
  obtain ⟨v,_,hv,h⟩ := exists_seq_tendsto_sSup (true_nonempty ha hm hs) hb
  choose f Z w using fun j => (compressed ha hm hs).mp (h j)
  obtain ⟨d,X,S⟩ := take_limits ha hm (fun j => (w j).1) (fun j => (w j).2.1)
    (fun j => (w j).2.2.1) (fun j => (w j).2.2.2.1)
  refine ⟨(compressed ha hm hs).mpr ⟨d,X,S.matching (fun j => (w j).1),?_,?_,
    S.feasible (fun j => (w j).2.2.2.1),?_⟩,fun _ hu => le_csSup hb hu⟩
  · exact agree (S.px 0) tendsto_const_nhds (fun j => (w j).2.1)
  · exact agree (S.pv 0) tendsto_const_nhds (fun j => (w j).2.2.1)
  · exact agree (hv.mono_left (Ultrafilter.of_le atTop)) (S.pv _) (fun j => (w j).2.2.2.2)

theorem two_sided (ha : 0<a) (hm : m≤0) (hs : 0≤a+m)
    (A : Fin (n+1) → Fin (n+1) → ℝ) :
    IsGreatest (trueSet A a m) (optimum A a m) ∧
    (∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop,
      (lowerSet A a m k).Nonempty ∧ upper A a m k/(1+C/(k:ℝ)^2) ≤ lower A a m k ∧
      lower A a m k ≤ optimum A a m ∧ optimum A a m ≤ upper A a m k) ∧
    ∀ k : ℕ, 0<k → upper A a m (2*k) ≤ upper A a m k ∧
      ((lowerSet A a m k).Nonempty → lower A a m k ≤ lower A a m (2*k)) :=
  ⟨maximum ha hm hs A,estimate ha hm hs A, fun _ hk => doubling ha hm hs hk⟩

end Interp.Table
end PL01.Family
