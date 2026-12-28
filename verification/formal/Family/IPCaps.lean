import Family.IPTable
/-! Uniform bounds for any feasible discrete transcript. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace Table
variable {n : ℕ} {a m t : ℝ}

variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}

variable {N : ℕ} {q : ℕ → ℝ} {Y : Fin (n+1) → ℕ → E}
omit [CompleteSpace E]

lemma cap_site {x y : Site E} (hm : m ≤ 0) (h0 : x.val=1)
    (hr : 0 ≤ x.rest) (hy : y.test m x.y ≤ x.rest) :
    2*y.val ≤ (2+‖y.x-x.x‖)^2 := by
  have h1 : ‖x.g‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    unfold Site.rest at hr
    linarith
  have h : 2*y.val ≤ 2*x.rest+‖y.x-x.y‖^2 := by
    have h2 := mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg ‖x.y-y.y‖)
    have he : y.x-x.y = y.g-(x.y-y.y) := by unfold Site.y;abel
    rw [he,norm_sub_sq_real]
    unfold Site.test Site.rest at hy
    unfold Site.rest
    linarith only [h2,hy,sq_nonneg ‖x.y-y.y‖]
  have hn := norm_add_le x.g (y.x-x.x)
  rw [show x.g+(y.x-x.x)=y.x-x.y by unfold Site.y;abel] at hn
  apply h.trans
  apply (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hn 2)).trans
  unfold Site.rest
  linarith only [h0,mul_le_mul_of_nonneg_right h1 (norm_nonneg (y.x-x.x))]

def advance (A : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1))
    (z : (j : Fin (n+1)) → j < i → ℝ) :=
  2+∑ j ∈ (Finset.Iio i).attach, |A i j.val| * z j.val (Finset.mem_Iio.mp j.property)

def scale (A : Fin (n+1) → Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  wellFounded_lt.fix (C:=fun _ => ℝ) (advance A)

lemma scale_eq (A : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1)) :
    scale A i = 2+∑ j ∈ Finset.Iio i, |A i j| * scale A j := by
  unfold scale
  rw [WellFounded.fix_eq]
  exact congrArg (fun t : ℝ => 2+t)
    (Finset.sum_attach (Finset.Iio i) (fun j => |A i j| * scale A j))

lemma bounds (hm : m ≤ 0) (p : Partition t N q)
    (H : Grid a m d N q Y) (h : Matches A d) (hs : (d 0).val=1) (i : Fin (n+1)) :
    ‖(d i).g‖ ≤ scale A i ∧ (d i).rest ≤ (scale A i)^2 := by
  induction i using WellFounded.induction (show WellFounded (fun i j : Fin (n+1) => i < j) from wellFounded_lt) with
  | h i ih =>
    have ht := H.test 0 0 (Nat.zero_le _) i
    rw [H.tip,p.start,one_pow,one_mul] at ht
    have hy := cap_site hm hs (H.nn 0) ht
    have hb : 2+‖(d i).x-(d 0).x‖ ≤ scale A i := by
      rw [h i,sub_right_comm,sub_self,zero_sub,norm_neg,scale_eq]
      apply add_le_add le_rfl
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (ih j (Finset.mem_Iio.mp hj)).1 (abs_nonneg _)
    have hf := hy.trans (pow_le_pow_left₀ (by positivity) hb 2)
    have hn := H.nn i
    unfold Site.rest at hn ⊢
    constructor
    · apply le_of_sq_le_sq _ ((by positivity : 0 ≤ 2+‖(d i).x-(d 0).x‖).trans hb)
      linarith
    linarith only [hf,hn,sq_nonneg ‖(d i).g‖]

lemma mesh_growth : Tendsto (fun k => (meshSize k : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  intro k
  exact_mod_cast (show k ≤ meshSize k by unfold meshSize;omega)

lemma choose_weight {c M : ℝ} (hc : 0 < c) (hM : 0 < M) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ k : ℕ in atTop,
      (w/(meshSize k:ℝ))^2 ≤ 1 ∧
      (2/(meshSize k:ℝ)^2)*M ≤ (w/(meshSize k:ℝ))^2*c := by
  let w := √(2*M/c)
  have hw : 0 < w := by unfold w;positivity
  refine ⟨w,hw,?_⟩
  filter_upwards [mesh_growth.eventually (eventually_ge_atTop w)] with k hk
  have hp := hw.trans_le hk
  constructor
  · rw [div_pow,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ hw.le hk 2
  rw [div_pow,show w^2=2*M/c by exact sq_sqrt (by positivity)]
  field_simp
  exact le_rfl

lemma cap_exists (A : Fin (n+1) → Fin (n+1) → ℝ)
    (e : Fin (n+1) → Site ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, (scale A i)^2+(e i).rest ≤ M := by
  let f (i : Fin (n+1)) := (scale A i)^2+(e i).rest
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨max 1 (f l),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun i => (hl i (Finset.mem_univ i)).trans (le_max_right _ _)⟩

/-- Every feasible outer transcript can be turned into a certified
inner one with a multiplicative loss of at most 1+C/K². The constant
and the cutoff are independent of the space and of the transcript. -/
theorem sandwich (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (A : Fin (n+1) → Fin (n+1) → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (d : Fin (n+1) → Site V) (Y : Fin (n+1) → ℕ → V),
      Matches A d → (d 0).val=1 → Grid a m d (meshSize k) (knots k) Y →
      ∃ (f : Fin (n+1) → Site (WithLp 2 (V × ℝ))) (Z : Fin (n+1) → ℕ → WithLp 2 (V × ℝ)),
        Matches A f ∧ InnerGrid a m f (meshSize k) (knots k) Z ∧
        0 < (f 0).val ∧ (∀ j, (d j).val/(1+C/(meshSize k:ℝ)^2) ≤ (f j).val/(f 0).val) ∧
        ∃ F : Smooth (WithLp 2 (V × ℝ)), Realizes F (a/(1+a)) (-m/(1-m)) (range f) := by
  obtain ⟨e,X,c,hc,hstrict,hw,he,he0,hval⟩ := reference A ha hs
  obtain ⟨M,hM,hcap⟩ := cap_exists A e
  obtain ⟨w,hpos,hlarge⟩ := choose_weight hc hM
  refine ⟨w^2*(e 0).val,by positivity,?_⟩
  filter_upwards [hlarge] with k hk
  intro V _ _ _ f Y hf h0 hg
  let r := w/(meshSize k:ℝ)
  have cap (i : Fin (n+1)) :
      (2/(meshSize k:ℝ)^2)*((f i).rest+r^2*(e i).rest) ≤ r^2*c := by
    apply le_trans _ hk.2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (hcap i)
    apply add_le_add (bounds hm (graded k) hg hf h0 i).2
    exact mul_le_of_le_one_left (hw.nn i) hk.1
  have hd := hg.inner ha hm (graded k) (graded_constant k) hw hstrict cap
  have h1 : 0 < (mixData r f e 0).val := by
    change 0 < (f 0).val+r^2*(e 0).val
    rw [h0]
    positivity
  refine ⟨_,_,hf.combine he r,hd,h1,?_,hd.sufficient ha hm hs (graded k)⟩
  intro j
  have heq : 1+w^2*(e 0).val/(meshSize k:ℝ)^2=(mixData r f e 0).val := by
    change _ = (f 0).val+(w/(meshSize k:ℝ))^2*(e 0).val
    rw [h0,div_pow]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg r) (hval j))) h1.le
