import Papers.FixedPool
import Family.IPTable
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

open Interp
variable {G : Smooth D}

lemma direct (ha : 0<a) (hf : Model a F) (hg : Model a G) :
    ∃ K : Smooth (WithLp 2 (E × D)), Model a K ∧
      ∀ (x : E) (y : D), K.f (Interp.mix 1 x y)=F.f x+G.f y ∧
        negGrad K (Interp.mix 1 x y)=Interp.mix 1 (negGrad F x) (negGrad G y) := by
  obtain ⟨X,hX⟩ := hf.walk ha
  obtain ⟨Y,hY⟩ := hg.walk ha
  let d (w : E × D) := (Coin.site F w.1).mixWith (Coin.site G w.2) 1
  let Z (w : E × D) (u : ℝ) := Interp.mix 1 (X w.1 u) (Y w.2 u)
  have hw : Walks a 0 d Z := by
    refine ⟨?_,?_,?_,?_,fun h => (lt_irrefl _ h).elim⟩
    · intro i
      unfold d
      rw [mix_rest]
      exact add_nonneg (hX.nn i.1) (mul_nonneg (sq_nonneg _) (hY.nn i.2))
    · intro i
      unfold d Z
      rw [mix_y,hX.tip,hY.tip]
    · intro i u hu v hv
      exact mix_dist _ ha (abs_nonneg _) (hX.nn i.1) (hY.nn i.2)
        (hX.travel _ u hu v hv) (hY.travel _ u hu v hv)
    intro i u hu j
    unfold d Z
    rw [mix_test,mix_rest]
    linarith only [hX.test i.1 u hu j.1,hY.test i.2 u hu j.2]
  obtain ⟨K,hK,hp,hh,hb⟩ := (walks_iff ha le_rfl (by positivity) d).mpr ⟨Z,hw⟩
  norm_num at hK
  refine ⟨K,⟨hK,hp,hh⟩,?_⟩
  intro x y
  have ht := hb (d (x,y)) (mem_range_self _)
  have he : K.g (Interp.mix 1 x y)=Interp.mix 1 (F.g x) (G.g y) := ht.2
  refine ⟨?_,?_⟩
  · simpa only [d,Site.mixWith,Coin.site,one_pow,one_mul] using ht.1
  rw [negGrad,he,negGrad,negGrad]
  simp only [Interp.mix,one_smul]
  rfl

lemma simultaneous (ha : 0<a) (hf : Model a F) (hg : Model a G) :
    ∃ K : Smooth (WithLp 2 (E × D)), Model a K ∧
      ∀ A : Table, ∀ i, output K A i=output F A i+output G A i := by
  obtain ⟨K,hk,hp⟩ := direct ha hf hg
  refine ⟨K,hk,?_⟩
  intro A i
  have hs : site K A i=Interp.mix 1 (site F A i) (site G A i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [played,played,played,place,place,place,←Interp.Table.mix_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [gradients,ih j (Finset.mem_range.mp hj),(hp _ _).2]
      rfl
  rw [output,hs]
  exact (hp _ _).1

end Coin.Fixed
end PL01.Family
