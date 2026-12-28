import Papers.FixedBills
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

variable {N : ℕ} {G H M T S : ℕ → E}

lemma base (h : l<k) (hk : k ≤ N) (F : Smooth E) (t : ℝ) :
    let A := vary N k l t
    F.f 0-output F A N=‖center N (gradients F A)‖^2+bills F (site F A) N+
      t*⟪gradients F A k,gradients F A l⟫ := by
  let A := vary N k l t
  have hp := ledger h (show 0<N by omega) le_rfl (F:=F) (T:=site F A)
    (G:=gradients F A) (t:=t) (fun _ => rfl) (played F A)
  rw [toll,ite_eq_left hk,ite_eq_left rfl,credit,real_inner_self_eq_norm_sq] at hp
  rw [show negGrad F (site F A N)=gradients F A N by rfl] at hp
  change F.f 0-F.f (site F A N)=‖front N (gradients F A) (N+1)‖^2+
    bills F (site F A) N+t*⟪gradients F A k,gradients F A l⟫
  linarith only [hp]

theorem reference (hn : 0<N) (F : Smooth E) :
    F.f 0-output F (ideal N) N = ‖center N (gradients F (ideal N))‖^2+
      bills F (site F (ideal N)) N := by
  simpa only [neutral,zero_mul,add_zero] using base (by decide : 0<1) hn F 0

end Coin.Fixed
end PL01.Family
