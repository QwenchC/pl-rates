import Papers.AllGrid
/-! Paper II §11. Two-sided optimal values, all sufficiently large integer grids. -/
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


def upper (A : Fin (n+1) → Fin (n+1) → ℝ) (a m : ℝ) (k : ℕ) := sSup (upperSet A a m k)
def lower (A : Fin (n+1) → Fin (n+1) → ℝ) (a m : ℝ) (k : ℕ) := sSup (lowerSet A a m k)
def optimum (A : Fin (n+1) → Fin (n+1) → ℝ) (a m : ℝ) := sSup (trueSet A a m)

lemma mass {c M : ℝ} (hc : 0 < c) (hM : 0 < M) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ k : ℕ in atTop,
      (w/(k:ℝ))^2 ≤ 1 ∧ (2/(k:ℝ)^2)*M ≤ (w/(k:ℝ))^2*c := by
  let w := √(2*M/c)
  have hw : 0 < w := by unfold w;positivity
  refine ⟨w,hw,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop w)] with k hk
  have hp := hw.trans_le hk
  constructor
  · rw [div_pow,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ hw.le hk 2
  rw [div_pow,show w^2=2*M/c by exact sq_sqrt (by positivity)]
  field_simp
  exact le_rfl

theorem repair_all (ha : 0<a) (hm : m≤0) (hs : 0≤a+m)
    (A : Fin (n+1) → Fin (n+1) → ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ v ∈ upperSet A a m k,
      ∃ u ∈ lowerSet A a m k, v/(1+C/(k:ℝ)^2) ≤ u := by
  obtain ⟨e,X,c,hc,hstrict,hw,he,he0,hval⟩ := reference A ha hs
  obtain ⟨M,hM,hcap⟩ := cap_exists A e
  obtain ⟨w,hpos,hlarge⟩ := mass hc hM
  refine ⟨w^2*(e 0).val,by positivity,?_⟩
  filter_upwards [hlarge,eventually_gt_atTop (0:ℕ)] with k hk hp
  rintro _ ⟨V,_,_,hcV,f,Y,hf,_,h0,hg,rfl⟩
  let r := w/(k:ℝ)
  have cap (i : Fin (n+1)) :
      (2/(k:ℝ)^2)*((f i).rest+r^2*(e i).rest) ≤ r^2*c := by
    apply le_trans _ hk.2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (hcap i)
    apply add_le_add (bounds hm (mesh hp) hg hf h0 i).2
    exact mul_le_of_le_one_left (hw.nn i) hk.1
  have hd := hg.inner ha hm (mesh hp) (cost hp) hw hstrict cap
  let g := mixData r f e
  have h1 : 0 < (g 0).val := by
    change 0 < (f 0).val+r^2*(e 0).val
    rw [h0]
    positivity
  obtain ⟨hx,hv⟩ := rescale_start g h1
  refine ⟨_,⟨WithLp 2 (V × ℝ),_,_,inferInstance,_,_,recenter (hf.combine he r) _ _,
    hx,hv,ren_inner hd _ _,rfl⟩,?_⟩
  have heq : 1+w^2*(e 0).val/(k:ℝ)^2=(g 0).val := by
    change _ = (f 0).val+(w/(k:ℝ))^2*(e 0).val
    rw [h0,div_pow]
    ring
  rw [rescale_val h1,heq]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg r) (hval (Fin.last n)))) h1.le

theorem estimate (ha : 0<a) (hm : m≤0) (hs : 0≤a+m)
    (A : Fin (n+1) → Fin (n+1) → ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop,
      (lowerSet A a m k).Nonempty ∧ upper A a m k/(1+C/(k:ℝ)^2) ≤ lower A a m k ∧
      lower A a m k ≤ optimum A a m ∧ optimum A a m ≤ upper A a m k := by
  obtain ⟨C,hC,h⟩ := repair_all ha hm hs A
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with k hk hp
  have nt := true_nonempty (A:=A) ha hm hs
  have nu := nt.mono (include_true ha hm hs hp)
  have nl : (lowerSet A a m k).Nonempty := by
    obtain ⟨v,hv⟩ := nu
    obtain ⟨u,hu,_⟩ := hk v hv
    exact ⟨u,hu⟩
  have bt := true_bound (A:=A) ha hm hs
  have bl := bt.mono (include_lower ha hm hs hp)
  refine ⟨nl,?_,csSup_le_csSup bt nl (include_lower ha hm hs hp),
    csSup_le_csSup (upper_bound hm hp) nt (include_true ha hm hs hp)⟩
  have hp' : 0 < 1+C/(k:ℝ)^2 := by positivity
  rw [div_le_iff₀ hp']
  apply csSup_le nu
  intro v hv
  obtain ⟨u,hu,hvu⟩ := hk v hv
  exact (div_le_iff₀ hp').mp (hvu.trans (le_csSup bl hu))

end Interp.Table
end PL01.Family
