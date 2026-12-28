import Papers.CragRight
import Papers.CragLeftCut
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

def Linked (S : Spec) := ∃ T L R,Chain S T L R ∧ L.pt=zeroRow S.ell 0 0 ∧ R.pt=S.star

lemma fraction (n : ℕ) (hn : 0< n) :
    let t := (n:ℝ)/(n+1:ℝ)
    t∈Ioo (0:ℝ) 1 ∧ 1-t=1/(n+1:ℝ) := by
  have he : (0:ℝ)< n := by exact_mod_cast hn
  exact ⟨⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩,by field_simp;ring⟩

lemma shrink_cost (n : ℕ) (hn : 0< n) (hb : 0<b) (h : 2*b≤(n+1:ℝ)*δ) :
    let t := (n:ℝ)/(n+1:ℝ)
    (1-t^2)*b≤δ ∧ 2*(t^2*b)≤ n*δ := by
  intro t
  obtain ⟨ht,he⟩ := fraction n hn
  have hp : 0< t := ht.1
  have hu : t≤1 := ht.2.le
  have hf : t*(n+1:ℝ)=n := div_mul_cancel₀ _ (by positivity)
  constructor
  · have h₁ : 2*b*(1-t)≤δ := by
      rw [he,←div_eq_mul_one_div,div_le_iff₀' (by positivity)]
      exact h
    linarith only [mul_nonneg hb.le (sq_nonneg (1-t)),h₁]
  have hx := mul_le_mul_of_nonneg_left h hp.le
  rw [←mul_assoc t _ δ,hf] at hx
  linarith only [hx,mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hu) hb.le]

namespace Chain
variable (G : Chain S T L R)
include G
lemma complete_left (hv : ∀ X∈T,S.reserve X) (hn : S.normal L) (hr : R.pt=S.star)
    (nh : 0< n) (h : 2*S.k L≤ n*S.tol) : Linked S := by
  induction n generalizing T L R with
  | zero => omega
  | succ n ih =>
    have he := (S.diff_nn _ _).trans_lt (G.cost_pos hv)
    rw [Nat.cast_succ] at h
    by_cases h₀ : n=0
    · subst n
      obtain ⟨U,X,Y,H,hx,hy,_⟩ := G.begin_left hv hn hr (t:=0) ⟨le_rfl,zero_lt_one⟩
        (by norm_num at h ⊢;linarith only [h,he])
      exact ⟨U,X,Y,H,hx.trans (S.low_zero _),hy⟩
    have hh := Nat.pos_of_ne_zero h₀
    obtain ⟨ht,_⟩ := fraction n hh
    obtain ⟨h₁,h₂⟩ := shrink_cost n hh he h
    obtain ⟨U,X,Y,H,hx,hy,hN,hV⟩ := G.begin_left hv hn hr ⟨ht.1.le,ht.2⟩ h₁
    apply ih H (hV ht.1) hN hy hh
    rw [Spec.k,hx,S.k_low]
    exact h₂

omit G in
lemma count (a : ℝ) (hb : 0<b) : ∃ n : ℕ, 0< n ∧ a≤ n*b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (a/b))
  exact ⟨n,by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hn,
    (div_le_iff₀ hb).mp ((le_max_right _ _).trans hn.le)⟩

theorem connect (ha : ∀ X∈T,S.ahead X) (hv : ∀ X∈T,S.reserve X)
    (hl : S.normal L) (hr : S.normal R) : Linked S := by
  obtain ⟨n,hn,h⟩ := count (S.gap R) S.tp
  obtain ⟨U,Y,H,hy,hv'⟩ := G.complete_right ha hv hr hn h
  obtain ⟨m,hm,h'⟩ := count (2*S.k L) S.tp
  exact H.complete_left hv' hl hy hm h'
end Chain

end PL01.Family.Coin.Noise.OracleGame.Ladder
