import Papers.ZephyrPins
import Papers.ZephyrFalling
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

namespace Beta
open PL01.Family.TwoQuery.Slate.Beta

lemma common : Partner patch002 z002 := ⟨⟨small,(Bool.and_eq_true_iff.mp probe002).1⟩,rfl,rfl⟩
lemma leftPath : path lowPin.val=patch002.branch system lowPin.val :=
  here002 (by norm_num [lowPin,Pin.val,mem_Icc])
lemma rightPath : path highPin.val=patch002.branch system highPin.val :=
  here002 (by norm_num [highPin,Pin.val,mem_Icc])
lemma sign₁ : 0<price lowPin.val :=
  common.above checked002.toTested signL leftPath
lemma sign₂ : price highPin.val<0 :=
  common.below checked002.toTested signR rightPath

theorem found : ∃ u∈Ioo lowPin.val highPin.val,Switch (-price) (3694/16384) (6390/16384) u := by
  refine one_way.locate ?_ ?_ ?_ (neg_neg_of_pos sign₁) (neg_pos.mpr sign₂)
  · norm_num [mem_Icc,Pin.val,lowPin]
  · norm_num [mem_Icc,Pin.val,highPin]
  norm_num [Pin.val,lowPin,highPin]

def opt : ℝ := found.choose
lemma window : opt∈Ioo lowPin.val highPin.val := found.choose_spec.1
lemma change : Switch (-price) (3694/16384) (6390/16384) opt := found.choose_spec.2
lemma span : Slate.Gamma.mark<lowPin.val ∧ highPin.val<Slate.Beta.mark := by
  have h := Slate.Gamma.window
  have k := Slate.Beta.window
  norm_num [mem_Ioo,Pin.val,secondL,secondR,firstL,firstR,lowPin,highPin] at *
  exact ⟨by linarith [h.2],by linarith [k.1]⟩
lemma range : opt∈Ioo Slate.Gamma.mark Slate.Beta.mark :=
  ⟨span.1.trans window.1,window.2.trans span.2⟩
lemma rootShift_eq (n : ℕ) (u : ℝ) :
    evaluate path (rootShift n) u=baseline u-n/10^18 := by
  rw [evaluate,numeric_eq]
  change baseline u-(n:ℝ)/((10^18:ℕ):ℝ)=_
  norm_num

lemma levelShift_eq (n : ℕ) (u : ℝ) :
    evaluate path (levelShift n) u=(shape u).qU-n/10^18*(shape u).inv := by
  let Y := Runs.common path u
  change Y.alpha*(Y.L*(Y.y/Y.k))-
    (Expr.eval numeric (addRoot (args u (path u)) (baseline u)) (Expr.con n (10^18)))*(Y.s*(Y.y/Y.k)/Y.z+Y.γ/Y.C)=_
  change _=Y.y/Y.k*Y.L*Y.alpha-(n:ℝ)/10^18*(Y.y/Y.k*Y.s/Y.z+Y.γ/Y.C)
  rw [numeric_eq,mul_comm Y.s]
  change _-(n:ℝ)/((10^18:ℕ):ℝ)*_=_ 
  push_cast
  ring
end Beta

end PL01.Family.TwoQuery.Slate.Profit
