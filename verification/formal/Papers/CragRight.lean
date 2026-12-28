import Papers.CragExtend
import Papers.CragMove
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Chain
variable (G : Chain S T L R)
include G

lemma last (hX : X∈T) :
    S.k X+S.diff (Mean.radius X.pt) (Mean.radius R.pt)≤S.k R := by
  have h := G.control R G.right _ hX
  rw [Spec.line,S.diff_eq] at h
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (G.pos _ G.right).le
    (sub_nonpos.mpr (G.range _ hX).2)))

lemma begin_right (ha : ∀ X∈T,S.ahead X) (hv : ∀ X∈T,S.reserve X) (hn : S.normal R)
    (ht : t∈Ioo (0:ℝ) 1) (hs : t*S.gap R≤S.tol) :
    ∃ Y,Y.pt=S.step R t ∧ Chain S (insert Y T) L Y ∧ S.normal Y ∧
      (∀ X∈insert Y T,S.ahead X) ∧ (∀ X∈insert Y T,S.reserve X) := by
  have h₀ := S.valid_step (G.safe R G.right) hn (ha R G.right) ⟨ht.1.le,ht.2.le⟩
  have he : ∀ X∈T,S.next X (S.step R t) := fun X hX =>
    S.step_inc R _ ⟨ht.1,ht.2.le⟩ (G.last hX) (ha X hX)
  have hr := hv R G.right
  have hp : 0+S.diff 0 (Mean.radius R.pt)≤S.k R := by
    rw [S.diff_eq,zero_add]
    exact hr.le.trans (sub_le_self _ (mul_nonneg (G.pos R G.right).le (G.range _ G.right).1))
  have hl := S.reserve_star
  rw [S.diff_eq] at hl
  have hi := S.step_inc R 0 ⟨ht.1,ht.2.le⟩ hp (by rw [zero_add];exact hl)
  rw [zero_add,S.diff_eq] at hi
  obtain ⟨Y,hY,hv',G'⟩ := G.extend he hi h₀ ((S.step_width R ⟨ht.1.le,ht.2.le⟩).trans hs)
  refine ⟨Y,hY,G',?_,forall_mem_insert.mpr ⟨?_,ha⟩,forall_mem_insert.mpr ⟨hv',hv⟩⟩
  · rw [Spec.normal,Spec.k,hY];exact S.step_normal _ _
  rw [Spec.ahead,Spec.k,hY]
  exact S.step_ahead R (ha R G.right) ⟨ht.1.le,ht.2⟩

lemma complete_right (ha : ∀ X∈T,S.ahead X) (hv : ∀ X∈T,S.reserve X) (hn : S.normal R)
    (nh : 0< n) (h : S.gap R≤ n*S.tol) :
    ∃ U Y,Chain S U L Y ∧ Y.pt=S.star ∧ ∀ X∈U,S.reserve X := by
  induction n generalizing T R with
  | zero => omega
  | succ n ih =>
    by_cases hn₁ : n=0
    · subst n
      have h₁ : S.K-S.k R≤S.tol := by
        norm_num [Spec.gap] at h
        exact (le_add_of_nonneg_right (mul_nonneg (half_pos ap).le (sq_nonneg _))).trans h
      obtain ⟨Y,hY,hv',G'⟩ := G.extend (p:=S.star) ha (S.reserve_star) S.star_ok h₁
      exact ⟨_,_,G',hY,forall_mem_insert.mpr ⟨hv',hv⟩⟩
    let t := 1/((n:ℝ)+1)
    have ht : t∈Ioo (0:ℝ) 1 := by
      have hx : (0:ℝ)< n := by exact_mod_cast Nat.pos_of_ne_zero hn₁
      exact ⟨by unfold t;positivity,(div_lt_one (by positivity)).mpr (by linarith only [hx])⟩
    rw [Nat.cast_succ] at h
    have hs : t*S.gap R≤S.tol := by rw [show t=1/((n:ℝ)+1) from rfl,one_div,
      inv_mul_eq_div,div_le_iff₀' (by positivity)];exact h
    obtain ⟨Y,hY,G',hN,hA,hV⟩ := G.begin_right ha hv hn ht hs
    apply ih G' hA hV hN (Nat.pos_of_ne_zero hn₁)
    rw [S.step_tail hY]
    have he : (1-t)*((n:ℝ)+1)=n := by unfold t;field_simp;ring
    exact (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2.le)).trans_eq
      (by rw [←mul_assoc,he])
end Chain

end PL01.Family.Coin.Noise.OracleGame.Ladder
