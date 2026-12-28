import Family.OCurve
/-! Convex hulls of compact sets and supporting faces in finite dimension. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

open Caratheodory Module

section Auxiliary
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set V}

lemma hull_ind {P : V → Prop} (base : ∀ x ∈ S, P x)
    (mix : ∀ x, P x → ∀ y, P y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 → P (a • x+b • y))
    {x : V} (hx : x ∈ convexHull ℝ S) : P x :=
  convexHull_min (t:={x | P x}) (fun _ h => base _ h)
    (fun _ h _ k a b => mix _ h _ k a b) hx

lemma compact_cover (hs : IsCompact S) (n : ℕ) :
    ∃ K : Set V, IsCompact K ∧ K ⊆ convexHull ℝ S ∧
      ∀ A : Finset V, ↑A ⊆ S → A.card ≤ n → convexHull ℝ (A : Set V) ⊆ K := by
  classical
  induction n with
  | zero =>
    refine ⟨S,hs,subset_convexHull ℝ S,?_⟩
    intro A _ ha
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)]
    simp
  | succ n ih =>
    obtain ⟨K,hk,hsub,hcover⟩ := ih
    let f (w : V × V × ℝ) := (1-w.2.2) • w.1 + w.2.2 • w.2.1
    let R := f '' (S ×ˢ (K ×ˢ Icc (0:ℝ) 1))
    have hr : IsCompact R := (hs.prod (hk.prod isCompact_Icc)).image
      (show Continuous f by unfold f;fun_prop)
    refine ⟨S ∪ R,hs.union hr,union_subset (subset_convexHull ℝ S) ?_,?_⟩
    · rintro _ ⟨⟨x,y,t⟩,⟨hx,hy,ht⟩,rfl⟩
      exact convex_convexHull ℝ S (subset_convexHull ℝ S hx) (hsub hy)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    intro A ha hn
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x B hc _ =>
      rw [Finset.coe_insert] at ha ⊢
      rw [Finset.card_insert_of_notMem hc] at hn
      have hx : x ∈ S := ha (mem_insert _ _)
      rcases B.eq_empty_or_nonempty with e|hB
      · rw [e]
        simp [hx]
      have hB' : (B : Set V).Nonempty := hB
      rw [convexHull_insert hB',convexJoin_singleton_left]
      apply iUnion_subset
      intro y
      apply iUnion_subset
      intro hy
      have hky := hcover B ((subset_insert _ _).trans ha) (Nat.le_of_succ_le_succ hn) hy
      rintro _ ⟨a,b,haa,hbb,hab,rfl⟩
      refine Or.inr ⟨(x,y,b),⟨hx,hky,hbb,show b ≤ 1 by linarith⟩,?_⟩
      simp [f,show 1-b=a by linarith]

lemma compact_hull [FiniteDimensional ℝ V] (hs : IsCompact S) : IsCompact (convexHull ℝ S) := by
  obtain ⟨K,hk,hsub,h⟩ := compact_cover hs (finrank ℝ V+1)
  suffices hm : convexHull ℝ S ⊆ K by rwa [Subset.antisymm hm hsub]
  intro x hx
  have hi := affineIndependent_minCardFinsetOfMemConvexHull hx
  have ha := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Fintype.card_coe] at ha
  exact h _ (minCardFinsetOfMemConvexHull_subseteq hx) ha (mem_minCardFinsetOfMemConvexHull hx)

end Auxiliary

variable {K : Set (E × ℝ)} {u : E × ℝ} {v : E}

def price (v : E) (w : E × ℝ) : ℝ := w.2-⟪v,w.1⟫

def Touch (K : Set (E × ℝ)) (u : E × ℝ) (v : E) :=
  ∀ w ∈ K, price v u ≤ price v w

omit [CompleteSpace E] in
lemma price_mix (v : E) (u w : E × ℝ) (a b : ℝ) :
    price v (a • u+b • w)=a*price v u+b*price v w := by
  simp only [price,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,inner_add_right,real_inner_smul_right]
  ring

omit [CompleteSpace E] in
lemma face {K : Set (E × ℝ)} {u : E × ℝ} {v : E}
    (hu : u ∈ convexHull ℝ K) (h : Touch (convexHull ℝ K) u v) :
    u ∈ convexHull ℝ {w ∈ K | price v w = price v u} := by
  let F := convexHull ℝ {w ∈ K | price v w=price v u}
  let P (w : E × ℝ) := price v u ≤ price v w ∧ (price v w = price v u → w ∈ F)
  suffices hh : P u from hh.2 rfl
  apply hull_ind (P:=P) _ _ hu
  · intro w hw
    exact ⟨h w (subset_convexHull ℝ K hw),fun e => subset_convexHull ℝ _ ⟨hw,e⟩⟩
  intro x hx y hy a b ha hb hh
  unfold P
  rw [price_mix]
  have h1 := mul_le_mul_of_nonneg_left hx.1 ha
  have h2 := mul_le_mul_of_nonneg_left hy.1 hb
  have he := congrArg (fun t => t*price v u) hh
  refine ⟨by linarith only [h1,h2,he],?_⟩
  intro ht
  rcases ha.eq_or_lt with e|hp
  · rw [←e,zero_add] at hh
    rw [←e,hh,zero_smul,one_smul,zero_add]
    exact hy.2 (by simpa [←e,hh] using ht)
  rcases hb.eq_or_lt with e|hq
  · rw [←e,add_zero] at hh
    rw [←e,hh,zero_smul,one_smul,add_zero]
    exact hx.2 (by simpa [←e,hh] using ht)
  have h3 : price v x=price v u := by apply mul_left_cancel₀ hp.ne';linarith only [h1,h2,he,ht]
  have h4 : price v y=price v u := by apply mul_left_cancel₀ hq.ne';linarith only [h1,h2,he,ht]
  exact convex_convexHull ℝ _ (hx.2 h3) (hy.2 h4) ha hb hh

omit [CompleteSpace E] in
lemma touch_iff : Touch K u v ↔ ∀ w ∈ K, u.2+⟪v,w.1-u.1⟫ ≤ w.2 := by
  unfold Touch price
  simp only [inner_sub_right]
  exact forall_congr' fun w => forall_congr' fun _ => by constructor <;> intro h <;> linarith
