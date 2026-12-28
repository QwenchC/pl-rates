import Papers.FlintAverage
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

namespace Play
variable (S : Play T q δ L F X)
include S

lemma integral (D : Mat N) (g : ℝ → ℝ)
    (hg : ∀ t∈Set.Icc (0:ℝ) (T.span δ),HasDerivAt g (atSlack T δ F X D t) t)
    (hx : x∈Set.Icc (0:ℝ) (T.span δ)) (hy : y∈Set.Icc (0:ℝ) (T.span δ)) (he : x≤y) :
    δ/L*(1/L)*(g y-g x)≤L*space K₀ δ F D := by
  have h := S.data.arc.progress (S.trial D) (Z:=0) (c:=0) le_rfl (by simp)
    (fun t ht => (hg t ht).const_mul (δ/L*(1/L))) (fun _ ht => S.rate_le D ht) hx hy he
  change book K₀ δ F X D 0 0 (T.atStep δ x)-_≤book K₀ δ F X D 0 0 (T.atStep δ y)-_ at h
  linarith only [h,S.step_cost D hx,S.less D hy]

theorem sample (D H : Mat N) (ha : 0≤a) (hb : b≤1) (hab : b-a=1/4) :
    ∃ u∈Set.Icc a b,
      atSlack T δ F X D (T.span δ*u)+atSlack T δ F X H (T.span δ*u) ≤
        4*L^4*(space K₀ δ F D+space K₀ δ F H)/δ := by
  have hh := S.data.h
  have hl := S.data.lp
  have hd := S.data.dt
  have he : T.span δ*a≤T.span δ*b := mul_le_mul_of_nonneg_left (by linarith only [hab]) hh.le
  have hs : Set.Icc (T.span δ*a) (T.span δ*b) ⊆ Set.Icc (0:ℝ) (T.span δ) :=
    Set.Icc_subset_Icc (mul_nonneg hh.le ha) (mul_le_of_le_one_right hh.le hb)
  obtain ⟨f,hf⟩ := primitive hh.le (S.at_cont D)
  obtain ⟨g,hg⟩ := primitive hh.le (S.at_cont H)
  obtain ⟨t,ht,h⟩ := average_pair (f:=atSlack T δ F X D) (g:=atSlack T δ F X H)
    (((S.at_cont D).add (S.at_cont H)).mono hs) he (fun _ x => hf _ (hs x)) (fun _ x => hg _ (hs x))
  have hx := hs (Set.left_mem_Icc.mpr he)
  have hy := hs (Set.right_mem_Icc.mpr he)
  refine ⟨t/T.span δ,⟨(le_div_iff₀' hh).mpr ht.1,(div_le_iff₀' hh).mpr ht.2⟩,?_⟩
  rw [mul_div_cancel₀ _ hh.ne']
  have hd' := S.integral D f hf hx hy he
  have hH' := S.integral H g hg hx hy he
  have e := mul_le_mul_of_nonneg_left h (show 0≤δ/L*(1/L) by positivity)
  have ht₀ : 0≤atSlack T δ F X D t+atSlack T δ F X H t :=
    add_nonneg (S.wall_pos D (hs ht) _) (S.wall_pos H (hs ht) _)
  rw [←mul_sub,hab] at e
  have hc := add_le_add hd' hH'
  rw [←mul_add] at hc
  have h₀ := e.trans hc
  field_simp at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₀ hl.le,
    mul_le_mul_of_nonneg_left S.data.box.span (mul_nonneg hd.le ht₀)]
end Play

end PL01.Family.Coin.Fixed.Core.Star.Fair
