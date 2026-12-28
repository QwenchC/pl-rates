import Papers.MirrorPolys
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ}
namespace Forms
open BoxProof Plot

lemma eval_mix (g ℓ : Plot) (p : Point) :
    (Check.mix g ℓ).val p=mix (g.val p) (ℓ.val p) := by
  norm_num [Check.mix,mix,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral]

@[fun_prop] lemma cont_mix {D : Type*} [TopologicalSpace D] {g ℓ : D → ℝ}
    (hg : Continuous g) (hℓ : Continuous ℓ) :
    Continuous (fun t => mix (g t) (ℓ t)) := by
  unfold mix
  fun_prop

lemma eval_rate (g ℓ a b : Plot) (p : Point) :
    (Check.rate g ℓ a b).val p=rate (g.val p) (ℓ.val p) (a.val p) (b.val p) := by
  norm_num [Check.rate,rate,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral]

@[fun_prop] lemma cont_rate {D : Type*} [TopologicalSpace D] {g ℓ a b : D → ℝ}
    (hg : Continuous g) (hℓ : Continuous ℓ) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => rate (g t) (ℓ t) (a t) (b t)) := by
  unfold rate
  fun_prop

lemma eval_first (g ℓ : Plot) (p : Point) :
    (Check.first g ℓ).val p=first (g.val p) (ℓ.val p) := by
  norm_num [Check.first,first,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,eval_rate,eval_mix]

@[fun_prop] lemma cont_first {D : Type*} [TopologicalSpace D] {g ℓ : D → ℝ}
    (hg : Continuous g) (hℓ : Continuous ℓ) :
    Continuous (fun t => first (g t) (ℓ t)) := by
  unfold first
  fun_prop

lemma eval_second (g ℓ : Plot) (p : Point) :
    (Check.second g ℓ).val p=second (g.val p) (ℓ.val p) := by
  norm_num [Check.second,second,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,eval_rate,eval_mix]

@[fun_prop] lemma cont_second {D : Type*} [TopologicalSpace D] {g ℓ : D → ℝ}
    (hg : Continuous g) (hℓ : Continuous ℓ) :
    Continuous (fun t => second (g t) (ℓ t)) := by
  unfold second
  fun_prop

end Forms
end PL01.Family.PG.Transfer.Seed.Mirror
