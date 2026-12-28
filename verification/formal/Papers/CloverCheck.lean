import Papers.CloverMatch
import Papers.AcornMethod
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

variable {A : Grid} {D : Patch A} {F G : System} {e : Expr} {x : ℝ}

def close (m n : ℕ) (v : ℝ) := |v-(m:ℝ)/n|<1/(2*n:ℝ)

def check (D : Patch A) (e : Expr) (m n : ℕ) :=
  let delta := Expr.sub e (.con m n)
  let half := Expr.con 1 (2*n)
  A.provePos (D.obs (.add delta half)) && A.proveNeg (D.obs (.sub delta half))

lemma close_of_check (H : D.Tested F) (hx : x∈Icc D.left D.right) {m n : ℕ}
    (he : check D e m n=true) : close m n (e.real (args x (D.branch F x))) := by
  have hi := le_of_lt (H.domain hx).nh
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp he
  have hs := H.positive_value _ hl hi
  have ht := H.negative_value _ hu hi
  rw [H.time_coord] at hs ht
  change 0<e.real (args x (D.branch F x))-(m:ℝ)/n+(↑(1:ℕ):ℝ)/↑(2*n:ℕ) at hs
  change e.real (args x (D.branch F x))-(m:ℝ)/n-(↑(1:ℕ):ℝ)/↑(2*n:ℕ)<0 at ht
  push_cast at hs ht
  rw [close,abs_lt]
  constructor <;> linarith

structure Numbers where
  first : ℝ
  next : ℝ
  retain : ℝ
  ratio : ℝ

def numbers (p : ℝ) : Numbers := ⟨firstStep p,nextStep p,retained p,objective p⟩
def readAt (G : System) (x : ℝ) (V : Point A) : Numbers :=
  let y i := (G i).real (args x V)
  ⟨y 0,y 1,y 2,y 3⟩

structure Printed (Y : Numbers) (h b d q : ℕ) : Prop where
  first : close h (10^6) Y.first
  next : close b (10^6) Y.next
  retain : close d (10^6) Y.retain
  ratio : close q (10^10) Y.ratio

def tests (D : Patch A) (G : System) (h b d q : ℕ) :=
  check D (G 0) h (10^6) && check D (G 1) b (10^6) &&
    check D (G 2) d (10^6) && check D (G 3) q (10^10)

theorem printed (H : D.Tested F) (hx : x∈Icc D.left D.right) {h b d q : ℕ}
    (hc : tests D G h b d q=true) : Printed (readAt G x (D.branch F x)) h b d q := by
  simp only [tests,Bool.and_eq_true] at hc
  exact ⟨close_of_check H hx hc.1.1.1,close_of_check H hx hc.1.1.2,
    close_of_check H hx hc.1.2,close_of_check H hx hc.2⟩

end PL01.Family.TwoQuery.Slate.Decimals
