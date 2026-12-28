import Family.IPUnit
/-! A monotone support price and a discrete proof valid at an infinite end slope. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace PairTest
open intervalIntegral

variable {g w : E} {b : ℝ} {v : ℝ → ℝ} {U : ℝ → E}

structure Arc (g w : E) (b : ℝ) (v : ℝ → ℝ) (U : ℝ → E) : Prop where
  cont : Continuous U
  norm : ∀ s ∈ Icc (0:ℝ) 1, ‖U s‖ ≤ 1
  stay : ∀ s ∈ Icc (0:ℝ) 1, b*s ≤ ⟪g,U s⟫
  eval : ∀ s, ⟪w,U s⟫ = v s
  price : ∀ s ∈ Ico (0:ℝ) 1, ∃ l : ℝ, 0 ≤ l ∧ ‖w+l • g‖ = v s + l*(b*s)

omit [CompleteSpace E] in
lemma dual {s : ℝ} (h : Arc g w b v U) (hs : s ∈ Icc (0:ℝ) 1) {l : ℝ} (hl : 0 ≤ l) :
    v s + l*(b*s) ≤ ‖w+l • g‖ := by
  have hc := real_inner_le_norm (w+l • g) (U s)
  rw [inner_add_left,real_inner_smul_left,h.eval] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left (h.stay s hs) hl,
    mul_le_mul_of_nonneg_left (h.norm s hs) (norm_nonneg (w+l • g))]

omit [CompleteSpace E] in
lemma anti (h : Arc g w b v U) (hb : 0 ≤ b) : AntitoneOn v (Icc 0 1) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨l,hl,e⟩ := h.price s ⟨hs.1,hlt.trans_le ht.2⟩
  linarith only [dual h ht hl,e,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlt.le hb) hl]

omit [CompleteSpace E] in
lemma price_le (h : Arc g w b v U) (hb : 0 < b) {s t : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hst : s < t)
    {l k : ℝ} (hl : 0 ≤ l) (hk : 0 ≤ k)
    (el : ‖w+l • g‖ = v s + l*(b*s)) (ek : ‖w+k • g‖ = v t + k*(b*t)) :
    l ≤ k := by
  apply le_of_mul_le_mul_right _ (mul_pos hb (sub_pos.mpr hst))
  linarith only [dual h (Ico_subset_Icc_self ht) hl, dual h (Ico_subset_Icc_self hs) hk,
    el,ek]

/-- The error on one cell is bounded by its length times the drop of v.
Dyadic subdivision removes the error without regularity of the prices. -/
lemma refine_cells {F v : ℝ → ℝ} {R : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s < t →
      F t ≤ F s + R*(t-s)*(v s-v t))
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s < t) :
    F t ≤ F s := by
  have H (n : ℕ) (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s < t) :
      F t ≤ F s + (1/2:ℝ)^n*(R*(t-s)*(v s-v t)) := by
    induction n generalizing s t with
    | zero => simpa using h s hs t ht hst
    | succ n ih =>
      let m := (s+t)/2
      have h1 : s < m := by unfold m;linarith
      have h2 : m < t := by unfold m;linarith
      have hm : m ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans h1.le,h2.le.trans ht.2⟩
      have e1 := ih s m hs hm h1
      have e2 := ih m t hm ht h2
      rw [pow_succ]
      unfold m at e1 e2
      linarith only [e1,e2]
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((hh.mul_const (R*(t-s)*(v s-v t))).const_add (F s)) (fun n => H n s t hs ht hst)
  simpa using hz

omit [CompleteSpace E] in
lemma continuous_v (h : Arc g w b v U) : Continuous v := by
  rw [show v=(fun s => ⟪w,U s⟫) from funext fun s => (h.eval s).symm]
  exact continuous_const.inner h.cont

omit [CompleteSpace E] in
lemma area (h : Arc g w b v U) (hb : 0 ≤ b) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    (t-s)*v t + (∫ r in t..1, v r) ≤ ∫ r in s..1, v r := by
  have hc := continuous_v h
  have hh := integral_mono_on (f:=fun _ => v t) (g:=v) (μ:=MeasureTheory.volume)
    hst (continuous_const.intervalIntegrable s t) (hc.intervalIntegrable s t)
    (fun r hr => anti h hb ⟨hs.1.trans hr.1,hr.2.trans ht.2⟩ ht hr.2)
  rw [integral_const,smul_eq_mul] at hh
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable s t) (hc.intervalIntegrable t 1)]
  exact add_le_add_left hh _

omit [CompleteSpace E] in
theorem extremal (h : Arc g w b v U) (hb : 0 < b) {R : ℝ} (hr : 0 ≤ R)
    {D : ℝ → E} (h1 : D 1=0)
    (lip : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖D s-D t‖ ≤ |s-t| * R)
    (own : ∀ t ∈ Icc (0:ℝ) 1, b*R/2*(1-t^2) ≤ ⟪g,D t⟫)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ⟪w,D s⟫ ≤ R * ∫ r in s..1, v r := by
  have hh (t : ℝ) : ∃ l : ℝ, 0 ≤ l ∧
      (t ∈ Ico (0:ℝ) 1 → ‖w+l • g‖ = v t + l*(b*t)) := by
    by_cases ht : t ∈ Ico (0:ℝ) 1
    · obtain ⟨l,hl,e⟩ := h.price t ht
      exact ⟨l,hl,fun _ => e⟩
    exact ⟨0,le_rfl,fun r => (ht r).elim⟩
  choose l hl he using hh
  let A (t : ℝ) := ⟪g,D t⟫-b*R/2*(1-t^2)
  let F (t : ℝ) := R*(∫ r in t..1, v r)-⟪w,D t⟫-l t*A t
  have hA (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ A t := sub_nonneg.mpr (own t ht)
  have htop : A 1=0 := by simp [A,h1]
  have bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1)
      (hxy : x < y) : F y ≤ F x + R*(y-x)*(v x-v y) := by
    have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,hxy.trans_le hy.2⟩
    have hle : l x*A y ≤ l y*A y := by
      rcases hy.2.eq_or_lt with hye|hyl
      · rw [hye,htop,mul_zero,mul_zero]
      have hy' : y ∈ Ico (0:ℝ) 1 := ⟨hy.1,hyl⟩
      exact mul_le_mul_of_nonneg_right
        (price_le h hb hx' hy' hxy (hl _) (hl _) (he _ hx') (he _ hy')) (hA y hy)
    have hd := (real_inner_le_norm (w+l x • g) (D x-D y)).trans
      (mul_le_mul_of_nonneg_left (lip x hx y hy) (norm_nonneg _))
    rw [he _ hx',abs_of_neg (sub_neg.mpr hxy),inner_add_left,real_inner_smul_left,
      inner_sub_right,inner_sub_right] at hd
    have herr := mul_nonneg (mul_nonneg (mul_nonneg (hl x) hr) hb.le) (sq_nonneg (y-x))
    unfold F A
    unfold A at hle
    linarith only [hd,hle,herr,mul_le_mul_of_nonneg_left (area h hb.le hx hy hxy.le) hr]
  rcases hs.2.eq_or_lt with eq|lt
  · simp [eq,h1]
  have H := refine_cells bound hs (right_mem_Icc.mpr zero_le_one) lt
  unfold F at H
  rw [htop,h1,integral_same,inner_zero_right] at H
  linarith only [H,mul_nonneg (hl s) (hA _ hs)]
