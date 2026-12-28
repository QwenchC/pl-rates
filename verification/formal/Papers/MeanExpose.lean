import Papers.NoiseThreshold
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

/-! VI §4. Pass an exposed affine equality to the corresponding face of
a compact set. This handles arbitrary probability laws via their moments. -/
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f g : V → ℝ} {S T : Set V} {p : V}

structure Aff (f : V → ℝ) : Prop where
  cont : Continuous f
  mix : ∀ x y : V, ∀ a b : ℝ,a+b=1 →
    f (a • x+b • y)=a*f x+b*f y

lemma Aff.support (hf : Aff f) (h : ∀ x∈S, 0≤f x)
    (hp : p∈closedConvexHull ℝ S) : 0≤f p := by
  have hc : Convex ℝ {x | 0≤f x} := by
    intro x hx y hy a b ha hb he
    change 0≤f (a • x+b • y)
    rw [hf.mix x y a b he]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact closedConvexHull_min (fun x hx => h x hx) hc
    (isClosed_le continuous_const hf.cont) hp

lemma Aff.zero (hf : Aff f) (h : ∀ x∈S,f x=0)
    (hp : p∈closedConvexHull ℝ S) : f p=0 := by
  have hc : Convex ℝ {x | f x=0} := by
    intro x hx y hy a b _ _ he
    change f (a • x+b • y)=0
    rw [hf.mix x y a b he,show f x=0 from hx,show f y=0 from hy]
    ring
  exact closedConvexHull_min (fun x hx => h x hx) hc
    (isClosed_eq hf.cont continuous_const) hp

lemma transfer (hs : IsCompact S) (hf : Aff f) (hg : Aff g)
    (hn : ∀ x∈S,0≤f x) (hall : ∀ x∈S,f x=0 → 0≤g x)
    (hp : p∈closedConvexHull ℝ S) (h0 : f p=0) : 0≤g p := by
  by_contra! h
  let U (n : ℕ) := {x | g p/2 < g x+n*f x}
  have ho (n : ℕ) : IsOpen (U n) :=
    isOpen_lt continuous_const (hg.cont.add (continuous_const.mul hf.cont))
  have hc : S ⊆ ⋃ n,U n := by
    intro x hx
    apply mem_iUnion.mpr
    rcases (hn x hx).eq_or_lt with e|e
    · exact ⟨0,by change g p/2<g x+(↑(0:ℕ):ℝ)*f x;rw [Nat.cast_zero];linarith only [h,hall x hx e.symm]⟩
    obtain ⟨n,hk⟩ := exists_nat_gt ((g p/2-g x)/f x)
    exact ⟨n,by change g p/2<g x+n*f x;linarith only [(div_lt_iff₀ e).mp hk]⟩
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover U ho hc
  let n := t.sup id
  let w (x : V) := g x+n*f x-g p/2
  have hw : Aff w := by
    refine ⟨(hg.cont.add (continuous_const.mul hf.cont)).sub continuous_const,?_⟩
    intro x y a b he
    unfold w
    rw [hf.mix x y a b he,hg.mix x y a b he]
    linear_combination g p/2*he
  have hh : 0≤w p := by
    apply hw.support _ hp
    intro x hx
    obtain ⟨m,hm,hu⟩ := mem_iUnion₂.mp (ht hx)
    have he : (m:ℝ)≤ n := by exact_mod_cast (show m≤ n from Finset.le_sup (f:=id) hm)
    change g p/2 < g x+m*f x at hu
    unfold w
    linarith only [hu,mul_le_mul_of_nonneg_right he (hn x hx)]
  rw [show w p=g p+n*f p-g p/2 from rfl,h0] at hh
  linarith only [h,hh]

theorem expose (hs : IsCompact S) (hf : Aff f)
    (hn : ∀ x∈S,0≤f x) (hp : p∈closedConvexHull ℝ S) (h0 : f p=0) :
    p∈closedConvexHull ℝ (S ∩ {x | f x=0}) := by
  by_contra he
  obtain ⟨l,u,hl,ht⟩ := geometric_hahn_banach_point_closed convex_closedConvexHull
    isClosed_closedConvexHull he
  have hg : Aff (fun x => l x-u) := by
    refine ⟨l.continuous.sub continuous_const,?_⟩
    intro x y a b hab
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linear_combination u*hab
  have hh := transfer hs hf hg hn (fun x hx e =>
    sub_nonneg.mpr (ht _ (subset_closedConvexHull ⟨hx,e⟩)).le) hp h0
  exact hl.not_ge (sub_nonneg.mp hh)

lemma hull_compact [ProperSpace V] (hs : IsCompact S) : IsCompact (closedConvexHull ℝ S) := by
  obtain ⟨r,hr⟩ := hs.isBounded.subset_closedBall (0:V)
  exact (isCompact_closedBall _ r).of_isClosed_subset isClosed_closedConvexHull
    (closedConvexHull_min hr (convex_closedBall _ _) Metric.isClosed_closedBall)

lemma hull_mono (h : S ⊆ T) : closedConvexHull ℝ S ⊆ closedConvexHull ℝ T :=
  closedConvexHull_min (h.trans subset_closedConvexHull) convex_closedConvexHull isClosed_closedConvexHull
end

end PL01.Family.Coin.Noise.Mean
