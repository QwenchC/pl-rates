import Papers.SpireIdentity
import Papers.CoreGuarantee
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}
universe u₁
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {F : Smooth E} {P : E → ℝ → E}
open Interp

def vectors (F : Smooth E) (D : Mat N) : Ix N → E := fun i => grads F (lift D) i.val
def record (F : Smooth E) (D : Mat N) := cut N (gram (grads F (lift D)))
def losses (F : Smooth E) (D : Mat N) := Core.loss F (lift D)
def positions (F : Smooth E) (D : Mat N) := Core.run F (lift D)
def high (δ : ℝ) (F : Smooth E) (D : Mat N) (k : ℕ) := δ*dur (Coin.site F (positions F D k))
def allGaps (k : ℕ) (D M : Mat N) (h : ℕ → ℝ) : Row N :=
  fun i => paid (lift D) (lift M) h k i.val
def shift (δ : ℝ) (F : Smooth E) (P : E → ℝ → E) (z : E) (t : ℝ) :=
  δ^2 • (P z t-tip F z)

lemma gram_record (F : Smooth E) (D : Mat N) : Gram (record F D) (vectors F D) :=
  fun _ _ => rfl

lemma debit_read (hk : k≤N) (F : Smooth E) (D : Mat N) :
    debitAt k D (record F D)+charges (losses F D) k=F.f 0-credit F (positions F D k) := by
  have h : ∀ i≤N,∀ j≤N,lift (record F D) i j=1*gram (grads F (lift D)) i j :=
    fun _ hi _ hj => by rw [one_mul,record,restrict_entry _ hi hj]
  rw [debitAt,debit_scale (fun _ _ _ _ => rfl) h hk,one_mul]
  exact debit_eq _ _ _

lemma paid_read (hk : k≤N) (F : Smooth E) (D : Mat N) (i : Ix N) :
    allGaps k D (record F D) (losses F D) i=fee F (positions F D k) (positions F D i.val) := by
  have h : ∀ i≤N,∀ j≤N,lift (record F D) i j=1*gram (grads F (lift D)) i j :=
    fun _ hi _ hj => by rw [one_mul,record,restrict_entry _ hi hj]
  rw [allGaps,paid,res_scale (fun _ _ _ _ => rfl) h hk (Nat.le_of_lt_succ i.isLt),one_mul]
  exact paid_eq _ _ _ _

lemma sum_read (hn : 0<N) (F : Smooth E) (D : Mat N) :
    F.f 0-output F (absolute (lift D)) N=meanLoss D (record F D)+charges (losses F D) N := by
  have h : ∀ i≤N,∀ j≤N,lift (record F D) i j=1*gram (grads F (lift D)) i j :=
    fun _ hi _ hj => by rw [one_mul,record,restrict_entry _ hi hj]
  rw [Core.gain hn,meanLoss,score_eq hn,score_eq hn,debit_scale (fun _ _ _ _ => rfl) h le_rfl,
    h _ le_rfl _ le_rfl,one_mul,one_mul]
  rfl

lemma losses_nn (hF : Fixed.State F δ) (hd : 0<δ) (D : Mat N) (i : ℕ) :
    0≤losses F D i := hF.law.fees (sq_pos_of_pos hd) _ _

end PL01.Family.Coin.Fixed.Core.Star
