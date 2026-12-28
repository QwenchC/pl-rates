import Papers.GentianBundle
import Papers.GentianYoung
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

namespace Dual
structure Segment where
  tail : V
  cost : ℤ
  price : ℤ

def future : List Segment → V
  | [] => V.zero
  | x::_ => x.tail

def accepted (s : ℤ) (j : ℕ) (v : V) (x : Segment) :=
  (x.tail.minus v).nonneg && decide (0<x.cost ∧ s*span j^2≤4*x.cost*x.price)

def charge (s : ℤ) (k j : ℕ) (v : V) (x : Segment) : ℤ :=
  s*(((k:ℤ)^2-((j:ℤ)+1)^2)^2*(x.tail.minus v).total+(k:ℤ)^4*(2*x.cost))

def check (s : ℤ) : ℕ → List Segment → Bool
  | _,[] => true
  | j,x::l => accepted s j (future l) x && check s (j+1) l

def amount (s : ℤ) (k : ℕ) : ℕ → List Segment → ℤ
  | _,[] => 0
  | j,x::l => charge s k j (future l) x+amount s k (j+1) l

def tally : List Segment → Form
  | [] => Form.zero
  | x::l => (Form.atom x.tail x.price).plus (tally l)

variable {s : ℤ}
omit [CompleteSpace E] in
lemma local_bound (H : Grid 1 0 d k (nodeTime k) Y)
    (hk : 0<k) (hj : j<k) (i : Fin 3) (hs : 0< s)
    {v : V} {x : Segment} (ha : accepted s j v x=true) :
    (s:ℝ)*(k:ℝ)^4*(x.tail.pay d (Y i j)-v.pay d (Y i (j+1)))≤
      (charge s k j v x:ℝ)*(d i).rest+(Form.atom x.tail x.price).value d := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at ha
  have hg := step_payment H hk hj i ha.2.1 hs ha.2.2 (x.tail.mix d)
  have h := V.node ha.1 (H.test i (j+1) hj)
  have he := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤(s:ℝ)*(k:ℝ)^4 by positivity)
  have hm : (charge s k j v x:ℝ)=
      (s:ℝ)*(((k:ℝ)^2-((j:ℝ)+1)^2)^2*((x.tail.minus v).total:ℝ)+(k:ℝ)^4*(2*(x.cost:ℝ))) := by
    unfold charge
    push_cast
    rfl
  have hq := mesh_sq hk (j+1)
  push_cast at hq
  rw [hm,← hq,Form.atom_eq,V.shift x.tail v d _ (Y i (j+1))]
  linarith only [he,hg]

omit [CompleteSpace E] in
lemma total_bound (H : Grid 1 0 d k (nodeTime k) Y)
    (hk : 0<k) (i : Fin 3) (hs : 0< s)
    {l : List Segment} (hl : j+l.length=k) (ha : check s j l=true) :
    (s:ℝ)*(k:ℝ)^4*(future l).pay d (Y i j)≤
      (amount s k j l:ℝ)*(d i).rest+(tally l).value d := by
  induction l generalizing j with
  | nil => simp [future,V.pay,V.zero,amount,tally,Form.zero,Form.value]
  | cons x l ih =>
    simp only [check,Bool.and_eq_true] at ha
    simp only [List.length_cons] at hl
    have hh := ih (j:=j+1) (by omega) ha.2
    have hb := local_bound H hk (show j<k by omega) i hs ha.1
    rw [future,amount,Int.cast_add,tally,Form.add]
    linarith only [hh,hb]
end Dual

end PL01.Family.Interp.Table.Example
