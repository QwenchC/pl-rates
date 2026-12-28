import Papers.ModeFlux
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable (B : Seed p ℓ β L)

lemma dK (k : ℝ) (ht : t∈B.arcSet) (hs : 0<B.S t) :
    HasDerivAt (B.flow k).K
      (-(p*(B.flow k).l t+(B.flow k).u t)*(B.flow k).K t) t := by
  have h := B.run.inside_arc ht
  have hf := B.f_pos ht
  have hw := wpos h
  have hn := npos B.run.lt h
  convert! (B.dflux k ht).div (B.run.ds t h) hs.ne' using 1
  simp only [flow]
  field_simp
  ring
lemma ds (k : ℝ) (ht : t∈B.arcSet) (hs : 0<B.S t) :
    HasDerivAt (B.flow k).s ((B.flow k).ds t) t := by
  have h := B.run.inside_arc ht
  have hf := B.f_pos ht
  have hw := wpos h
  have hn := npos B.run.lt h
  convert! B.run.ds t h using 1
  simp only [Action.Modes.ds,flow]
  field_simp
  ring

lemma dt (k : ℝ) (ht : t∈B.arcSet) (hs : 0<B.S t) :
    HasDerivAt (B.flow k).t ((B.flow k).dt t) t := by
  have h := B.run.inside_arc ht
  have hf := B.f_pos ht
  have hw := wpos h
  have hn := npos B.run.lt h
  have hv := B.vp'
  convert! (((hasDerivAt_id' t).mul (B.run.ds t h)).div_const B.v) using 1
  simp only [Action.Modes.dt,flow]
  field_simp
  unfold w
  ring

lemma dx (k : ℝ) (ht : t∈B.arcSet) (hs : 0<B.S t) :
    HasDerivAt (B.flow k).x
      (p*(B.flow k).l t*(B.flow k).x t+(B.flow k).u t*(B.flow k).s t) t := by
  have h := B.run.inside_arc ht
  have hf := B.f_pos ht
  have hw := wpos h
  have hn := npos B.run.lt h
  convert! (hasDerivAt_id' t).mul (B.run.df t h) using 1
  simp only [flow]
  field_simp
  unfold n
  ring

lemma dy (k : ℝ) (ht : t∈B.arcSet) (hs : 0<B.S t) :
    HasDerivAt (B.flow k).y
      (p*(B.flow k).l t*(B.flow k).y t+ℓ*(B.flow k).u t*(B.flow k).t t) t := by
  have h := B.run.inside_arc ht
  have hf := B.f_pos ht
  have hw := wpos h
  have hn := npos B.run.lt h
  have hv := B.vp'
  convert! (B.run.df t h).div_const B.v using 1
  simp only [flow]
  field_simp
end Seed
end PL01.Family.PG.Transfer
