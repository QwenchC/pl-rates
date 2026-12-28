import Papers.GroveRule
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Set Filter Metric
open scoped Topology
variable {B : Grid} {D : Patch B} {P : System} {s t u : ℝ}
  {M N : ℂ → ℂ} {v w : ℝ → ℝ} {e : Expr}

def halfInput (A : Grid) (D : Patch B) (i : ℕ) := fromJet A B (D.input i)
lemma Adapt.zone (H : Adapt A B) (h : 2≤A.n) (hb : A.bits<192) (hs : |s|≤1/2) :
    Zone A ((2:ℂ)*s) := by
  refine ⟨H.toRoom,?_,h,hb⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith
lemma Adapt.half_input (H : Adapt A B) (h : 2≤A.n) (hb : A.bits<192)
    (ht : D.Tested P) (hs : |s|≤1/2) (i : ℕ) :
    Holds A ((2:ℂ)*s) (halfInput A D i) (fun _ => args (D.time s) (D.root P s) i) := by
  have hr := hs.trans (by norm_num : (1:ℝ)/2≤1)
  let V := inst ht.size (real_norm hr) ((ht.near hr).trans (by norm_num : (1:ℝ)/8≤1))
    s (D.cReal P s)
  have hu := H.zone h hb hs
  apply Holds.constant hu
  intro x _
  have hU : Domain B (2*(s:ℂ)/2) V.atPoint.u := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ)≠0)]
    exact V.atPoint.dom
  apply reuse H hu.hz hU
  intro h0
  have ha := V.input D i h0
  have hv := ha.1
  rw [ha.2.2 ⟨rfl,rfl⟩] at hv
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ)≠0)]
  exact hv
def axis (A : Grid) : Box := ⟨pulse A (2*A.d) A.unit,0,true⟩
lemma Zone.axis (h : Zone A z) : Holds A z (Plane.axis A) id := by
  have hp := Nat.mul_pos two_pos h.d
  have hk : 2*A.d<lim A := by
    change 2*A.d<A.n*(2*A.d)
    have := Nat.mul_le_mul_right (2*A.d) h.long
    omega
  have hr : 2*A.d< size A := hk.trans_le (by unfold size;omega)
  have hn : mask A (2*A.d)≠0 := by simp [mask,hk,below,h.d]
  have hf := hold_pulse hr hn (show A.unit<radix 192 from radix_lt h.bits_lt)
  refine ⟨id,fun _ => ⟨h.toRoom,h.hz,fun _ _ => differentiableAt_id,fun _ _ => rfl,?_⟩⟩
  intro x hx
  exact ⟨_,hf,by simp [single_value _ _ _ _ _ hr,power,Nat.div_self hp,Plane.axis]⟩

end PL01.Family.TwoQuery.Slate.Plane
