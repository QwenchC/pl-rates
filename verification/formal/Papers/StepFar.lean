import Papers.StepAxis
import Papers.StepPrices
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

structure Tall (C : Sheet E δ) (M : Alg E) (A : ℝ) (n : ℕ) : Prop where
  origin : liftH δ A n ≤ (C.opt 0).2
  old : ∀ i ≤ n, liftH δ A n ≤ (C.opt (query C.fn M i)).2

structure Far (C : Sheet E δ) (M : Alg E) (W : Submodule ℝ E) (Z : E)
    (A : ℝ) (N k l n : ℕ) : Prop where
  log : History C M W k l n
  tall : Tall C M A n
  perp : Dual C.P C.H Z
  limit : ‖Z‖^2+(weight N-past n)/A ≤ 1/2

def Guaranteed (M : Alg E) (N : ℕ) (δ A : ℝ) :=
  ∃ f : Smooth E, Model (δ^2) f ∧ f.f 0=1 ∧ goal δ A N ≤ f.f (query f M N)

namespace Far

variable {C D : Sheet E δ}
variable (s₀ : Far C M W Z A N k l n)
include s₀

lemma append (a₀ : NextAxis C M V e k l n) (a : ℝ) :
    ∃ D : Sheet E δ, Adds C D e (√a • e) (-bill A n) ∧ Follows C D M n := by
  have hb x (hx : liftH δ A n ≤ (C.opt x).2) :
      Wall δ (√a • e,-bill A n) (C.opt x).1 ≤ (C.opt x).2 := by
    rw [known_off a₀.perp (C.mem x).1]
    simpa [liftH,sub_eq_add_neg] using hx
  have h0 := hb 0 s₀.tall.origin
  obtain ⟨D,H⟩ := add_sheet C a₀.perp a₀.norm (mem_sup_right
    (Submodule.smul_mem _ _ (mem_span_singleton_self _))) h0
  exact ⟨D,H,H.follows a₀ h0 fun i hi => hb _ (s₀.tall.old i hi)⟩

lemma last (hd : 0<δ) (ha : 0<A) (a₀ : NextAxis C M V e k l n) (hn : n+1=N) :
    Guaranteed M N δ A := by
  have h := half_pos
  have hq : 0 < A/half := by positivity
  obtain ⟨D,u,hf⟩ := s₀.append a₀ (A/half)
  have hz := dual_insert u hq s₀.perp
  have ht : ‖Z+(√(A/half))⁻¹ • e‖^2 ≤ 1/2 := by
    rw [(more_axis a₀.perp a₀.norm hq s₀.perp.1).2.1,div_div_eq_mul_div,one_mul]
    simpa only [past_last hn,add_sub_cancel_left] using s₀.limit
  refine ⟨D.fn,D.global hd hz ht,hf.start.trans s₀.log.start,?_⟩
  rw [←hn,hf.steps _ le_rfl]
  have hu : (√(A/half) • e,-bill A n)∈D.H := by rw [u.walls];exact mem_insert _ _
  have hs := D.guard hu (query C.fn M (n+1))
  rw [norm_axis hq a₀.norm,real_inner_smul_left,real_inner_comm _ e,a₀.fresh le_rfl] at hs
  rw [goal,last_cost rfl]
  linarith only [hs]
end Far

end PL01.Family.Coin.Fixed.Core.Steps
