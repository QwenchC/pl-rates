import Papers.GroveLinear
import Papers.GroveEvaluate
import Papers.SlateWiden
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000

structure Box where
  word : ℕ
  err : ℕ
  ok : Bool
def metric (A : Grid) (X : Box) := spread 512 192 (size A) X.word
def total (A : Grid) (X : Box) := metric A X+X.err
def add (A : Grid) (X Y : Box) : Box :=
  let u := linear A X.word Y.word false
  ⟨u.data,X.err+Y.err,X.ok && Y.ok && u.ok⟩
def sub (A : Grid) (X Y : Box) : Box :=
  let u := linear A X.word Y.word true
  ⟨u.data,X.err+Y.err,X.ok && Y.ok && u.ok⟩
def cross (A : Grid) (X Y : Box) := total A X*Y.err+metric A Y*X.err
def mul (A : Grid) (X Y : Box) : Box :=
  let u := pair A X.word Y.word
  ⟨u.data,u.err+(cross A X Y/A.unit+1),X.ok && Y.ok && u.ok⟩
def seed (A : Grid) (x e : ℕ) : Box := ⟨prepare A x,e,true⟩

def Fits (A : Grid) (z x : ℂ) (X : Box) (f : ℂ) : Prop :=
  ∃ F, Field A X.word F ∧ ‖(A.unit:ℂ)*f-value A F z x‖≤X.err
def Safe (A : Grid) (z x : ℂ) (X : Box) (f : ℂ) : Prop := X.ok=true → Fits A z x X f
structure Context (A : Grid) (z x : ℂ) : Prop extends Room A where
  p : ‖z‖≤1
  q : ‖x‖≤1

variable {X Y : Box} {h : Context A z x}
lemma Field.norm {k : ℕ} (H : Field A k F) (S : Context A z x) :
    ‖value A F z x‖≤ spread 512 192 (size A) k := by
  rw [H.spread_eq (Grid.limit_lo S.length)]
  exact value_norm S.p S.q _ _
lemma Fits.bound (H : Fits A z x X f) (S : Context A z x) :
    (A.unit:ℝ)*‖f‖≤ total A X := by
  obtain ⟨F,hf,he⟩ := H
  have h : ‖value A F z x‖≤ metric A X := hf.norm S
  have hh := norm_sub_norm_le ((A.unit:ℂ)*f) (value A F z x)
  rw [norm_mul,Complex.norm_natCast] at hh
  rw [total,Nat.cast_add]
  linarith
lemma safe_seed (S : Room A) (p e : ℕ) (z x : ℂ) :
    Safe A z x (seed A p e) (value A (expand A p) z x/A.unit) := by
  intro _
  exact ⟨_,prepare_ok S _,by rw [mul_div_cancel₀ _ A.unitC,sub_self,norm_zero];positivity⟩

end PL01.Family.TwoQuery.Slate.Plane
