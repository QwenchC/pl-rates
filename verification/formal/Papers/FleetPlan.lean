import Papers.TwinRows
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {K : Couple N (N/2)}

def trial (B : Slot N) (η : ℝ) (Z : Mat N) := perturb B (adjust (mid N) η Z) 1
def build (B : Slot N) (η : ℝ) (Z : Mat N) :=
  answer B (adjust (mid N) η Z) (wind (mid N) η Z) 1
def axisWt (η : ℝ) (p : Ix N) := if p=mid N then 1 else η
def forceWt (η : ℝ) (p : Ix N) := if p=mid N then slopeK p else η
def billAt (B : Slot N) (i : ℕ) := debitAt i (table B) (matrix B)
def rateAt (B : Slot N) (p : Ix N) := rowCost p (table B) (matrix B)
def heightAt (B : Slot N) (δ : ℝ) (i : ℕ) := 1-δ^2*billAt B i

lemma adjust_div (V : Mat N) (p q : Ix N) (η : ℝ) :
    adjust (mid N) η V p q=V p q/axisWt η p := by
  unfold adjust axisWt
  split <;> simp

lemma axisWt_pos (hη : 0<η) (p : Ix N) : 0<axisWt η p := by
  unfold axisWt
  split <;> positivity

lemma forceWt_pos (hn : 0<N) (hη : 0<η) (p : Ix N) : 0<forceWt η p := by
  unfold forceWt
  split
  · exact slopeK_pos hn p
  exact hη

lemma wind_eq (V : Mat N) (p q : Ix N) (η : ℝ) :
    wind (mid N) η V p q= -forceWt η p*V p q/coeff N q := by
  by_cases h : p=mid N
  · subst p;simp [wind,forceWt]
  simp [wind,forceWt,h]

lemma trial_eq (B : Slot N) (V : Mat N) (p q : Ix N) (η : ℝ) :
    trial B η V p q=table B p q+V p q/axisWt η p := by
  rw [trial,perturb_entry,one_mul,adjust_div]

lemma build_entry (h : q<p) (B : Slot N) (V : Mat N) (η : ℝ) :
    build B η V p q=matrix B p q-forceWt η p*V p q/coeff N q := by
  rw [build,answer_entry h,wind_eq]
  ring

lemma trial_scale (B : Slot N) (η t : ℝ) (V : Mat N) : trial B η (t • V)=perturb B (adjust (mid N) η V) t := by
  funext i j
  rw [trial_eq,perturb_entry,adjust_div]
  simp [mul_div_assoc]

lemma build_scale (B : Slot N) (η t : ℝ) (V : Mat N) :
    build B η (t • V)=answer B (adjust (mid N) η V) (wind (mid N) η V) t := by
  have he : wind (mid N) η (t • V)=t • wind (mid N) η V := by
    funext i j
    simp only [wind,Pi.smul_apply,smul_eq_mul]
    ring
  have ha : adjust (mid N) η (t • V)=t • adjust (mid N) η V := by
    funext i j
    simp only [adjust_div,Pi.smul_apply,smul_eq_mul]
    ring
  have hf : strain B (adjust (mid N) η (t • V)) (wind (mid N) η (t • V)) 1=
      t • strain B (adjust (mid N) η V) (wind (mid N) η V) t := by
    funext i j
    rw [strain,show perturb B (adjust (mid N) η (t • V)) 1= _ from trial_scale B η t V,ha,he]
    simp only [strain,Pi.smul_apply,smul_eq_mul]
    split
    · rw [firstSum,firstSum,mul_neg,mul_sum]
      congr 1
      exact sum_congr rfl fun l _ => by split <;> ring
    unfold offMat
    simp only [Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  rw [build,answer,answer,hf,one_smul]

end PL01.Family.Coin.Fixed.Core.Star
