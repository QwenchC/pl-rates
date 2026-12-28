import Papers.StepFar
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {C D : Sheet E δ}

lemma Tall.grow (hh : Tall C M A n) (ha : 0<A) (hf : Follows C D M n)
    (hl : liftH δ A (n+1) ≤ (D.opt (query C.fn M (n+1))).2) :
    Tall D M A (n+1) := by
  have hs := height_le ha (Nat.le_succ n) δ
  refine ⟨by rw [hf.origin];exact hs.trans hh.origin,?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · rwa [hf.steps _ le_rfl]
  rw [hf.opt i (by omega)]
  exact hs.trans (hh.old i (by omega))

namespace Far

variable (s₀ : Far C M W Z A N k l n)
include s₀

lemma advance (hd : 0<δ) (ha : 0<A) (a₀ : NextAxis C M V e k l n) :
    ∃ D W' Z', Far (δ:=δ) D M W' Z' A N k l (n+1) := by
  obtain ⟨D,u,hf⟩ := s₀.append a₀ A
  have hz := dual_insert u ha s₀.perp
  refine ⟨D,extended V e,_,hf.history s₀.log a₀ u,?_,hz,?_⟩
  · apply s₀.tall.grow ha hf
    have hw : (√A • e,-bill A n)∈D.H := by rw [u.walls];exact mem_insert _ _
    apply D.high hd hw _ _ (bill_nn ha (n+1))
    · rw [u.walls]
      rintro w (rfl|hw)
      · exact (real_inner_self_eq_norm_sq _).le
      rw [real_inner_smul_right,Oracle.Ill.Roof.polar (C.axes _ hw) a₀.perp,mul_zero]
      exact sq_nonneg _
    rw [norm_axis ha a₀.norm,bill_next,real_inner_smul_left,real_inner_comm _ e,a₀.fresh le_rfl]
    apply le_of_eq;ring
  rw [(more_axis a₀.perp a₀.norm ha s₀.perp.1).2.1,past_next]
  apply le_trans _ s₀.limit
  apply le_of_eq;ring

omit s₀ in
theorem done (s₁ : Far C M W Z A N k l n) (a₀ : Access M N k l) (hd : 0<δ) (ha : 0<A) (hn : n<N) :
    Guaranteed M N δ A := by
  induction ht : N-n generalizing n C W Z with
  | zero => omega
  | succ i ih =>
    obtain ⟨V,e,h⟩ := s₁.log.reserve a₀ hn
    rcases (show n+1≤N from hn).eq_or_lt with he|he
    · exact s₁.last hd ha h he
    obtain ⟨D,W',Z',s'⟩ := s₁.advance hd ha h
    exact ih s' he (by omega)

end Far

end PL01.Family.Coin.Fixed.Core.Steps
