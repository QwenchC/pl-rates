import Papers.ArcZero
/-! Move between the unit clock in the interpolation theorem and physical time, including zero energy. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.RealSigns.Charts
open Interp Interp.Billiard
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {a l h T u t s v : ℝ} {D : ι → Site E} {i j : ι} {x y : E}

def Go (a l : ℝ) (D : ι → Site E) (i : ι) (x : E) :=
  let R := (D i).radius a
  ∃ G : ℝ → E, G 0=x ∧ G R=(D i).y ∧
    (∀ s∈Icc 0 R, ∀ t∈Icc 0 R, ‖G t-G s‖≤|t-s|) ∧
    ∀ j, ∀ t∈Icc 0 R, (D j).test (-l) (G t) ≤ a*t^2/2

lemma go_zero (h : (D i).radius a=0) :
    Go a l D i x ↔ x=(D i).y ∧ ∀ j, (D j).test (-l) x ≤ 0 := by
  simp only [Go,h,Icc_self,mem_singleton_iff,forall_eq,norm_zero,sub_self,abs_zero,
    le_refl,true_and,zero_pow (by decide : 2≠0),mul_zero,zero_div]
  constructor
  · rintro ⟨G,e,f,hg⟩
    rw [← e];exact ⟨f,hg⟩
  rintro ⟨e,hh⟩;exact ⟨fun _ => x,rfl,e,hh⟩

omit [InnerProductSpace ℝ E] in
lemma scaling (ha : 0<a) (hr : 0≤(D i).rest) (t : ℝ) :
    a*(t*(D i).radius a)^2/2=t^2*(D i).rest := by
  linear_combination t^2*Site.height (s:=D i) ha hr

lemma go_of_walk (ha : 0<a) {G : ι → ℝ → E} (h : Walks a (-l) D G) (i : ι) :
    Go a l D i (G i 0) := by
  rcases (Site.radius_nn (D i) a).eq_or_lt with he|he
  · apply (go_zero he.symm).mpr
    have hv := h.travel i 0 ⟨le_refl 0,zero_le_one⟩ 1 ⟨zero_le_one,le_refl 1⟩
    rw [h.tip,← he,mul_zero] at hv
    have hv := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))
    exact ⟨hv,fun j => by simpa using h.test i 0 ⟨le_refl 0,zero_le_one⟩ j⟩
  let R := (D i).radius a
  have hu (t) (ht : t∈Icc 0 R) : t/R∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 he.le,(div_le_one he).mpr ht.2⟩
  refine ⟨fun t => G i (t/R),by simp,by change G i (R/R)=_;rw [div_self he.ne',h.tip],?_,?_⟩
  · intro s hs t ht
    apply (h.travel i _ (hu t ht) _ (hu s hs)).trans
    rw [← sub_div,abs_div,abs_of_pos he,div_mul_cancel₀ _ he.ne']
  intro j t ht
  apply (h.test i _ (hu t ht) j).trans
  rw [← scaling ha (h.nn i),div_mul_cancel₀ _ he.ne']

def Free (a l : ℝ) (D : ι → Site E) := (∀ i, 0≤(D i).rest) ∧
  ∃ y : E, ∀ i, ∃ x, (0<l → x=y) ∧ Go a l D i x

theorem free [Nonempty ι] (ha : 0<a) :
    (∃ G, Walks a (-l) D G) ↔ Free a l D := by
  constructor
  · rintro ⟨G,h⟩
    let i₀ := Classical.arbitrary ι
    exact ⟨h.nn,G i₀ 0,fun i => ⟨G i 0,fun e => h.common (neg_lt_zero.mpr e) _ _,
      go_of_walk ha h i⟩⟩
  rintro ⟨hn,y,h⟩
  choose x hx hg using h
  simp only [Go] at hg
  choose G h0 he hs ht using hg
  have hm (i) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      u*(D i).radius a∈Icc (0:ℝ) ((D i).radius a) :=
    ⟨mul_nonneg hu.1 (Site.radius_nn _ _),mul_le_of_le_one_left (Site.radius_nn _ _) hu.2⟩
  refine ⟨fun i u => G i (u*(D i).radius a),hn,fun i => by simpa using he i,?_,?_,?_⟩
  · intro i u hu v hv
    simpa only [← sub_mul,abs_mul,abs_of_nonneg (Site.radius_nn _ _)] using
      hs i _ (hm i _ hv) _ (hm i _ hu)
  · intro i u hu j
    exact (ht i j _ (hm i _ hu)).trans_eq (scaling ha (hn i) u)
  intro hl i j
  simp only [zero_mul,h0,hx i (neg_lt_zero.mp hl),hx j (neg_lt_zero.mp hl)]

end PL01.Family.RealSigns.Charts
