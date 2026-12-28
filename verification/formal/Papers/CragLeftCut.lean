import Papers.CragUnder
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Spec
variable (S : Spec)
def low (X : Tick) (t : ℝ) := bridge S.ell (S.k X) (Mean.radius X.pt) t
lemma k_low (X : Tick) (t : ℝ) : Mean.level S.ell (S.low X t)=t^2*S.k X :=
  S.level_node _ _
lemma r_low (X : Tick) (t : ℝ) : Mean.radius (S.low X t)=t*Mean.radius X.pt := rfl

lemma low_norm (X : Tick) (t : ℝ) :
    S.low X t=node S.ell (Mean.level S.ell (S.low X t)) (Mean.radius (S.low X t)) := by
  rw [S.k_low,S.r_low]
  rfl
lemma low_zero (X : Tick) : S.low X 0=zeroRow S.ell 0 0 := by
  simp [low,bridge,node]

lemma squeeze (L X : Tick) (hv : S.reserve X) (hh : S.line X L)
    (he : L.time=0) (h₁ : 0≤Mean.radius X.pt) (h₂ : 0≤Mean.radius L.pt) (ht : t∈Ico (0:ℝ) 1) :
    Mean.level S.ell (S.low L t)+S.diff (Mean.radius X.pt) (Mean.radius (S.low L t))<S.k X-X.slope*X.time := by
  rw [S.k_low,S.r_low]
  rw [line,he] at hh
  have e := mul_nonneg (mul_nonneg S.pos.le (mul_nonneg h₁ h₂))
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le))
  have hm : 0<1-t^2 := by nlinarith only [ht.1,ht.2]
  unfold reserve diff at *
  linarith only [e,mul_lt_mul_of_pos_left hv hm,mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
end Spec

namespace Chain
variable (G : Chain S T L R)
include G

lemma cost_pos (hv : ∀ X∈T,S.reserve X) :
    S.diff (Mean.radius L.pt) 0<S.k L := by
  have h := hv L G.left
  rw [Spec.reserve,G.zero,mul_zero,sub_zero] at h
  exact h

lemma begin_left (hv : ∀ X∈T,S.reserve X) (hn : S.normal L) (hr : R.pt=S.star)
    (ht : t∈Ico (0:ℝ) 1) (hw : (1-t^2)*S.k L≤S.tol) :
    ∃ U X Y,Chain S U X Y ∧ X.pt=S.low L t ∧ Y.pt=S.star ∧ S.normal X ∧
      (0< t → ∀ Z∈U,S.reserve Z) := by
  have hl := (G.safe L G.left).toAdmissible
  rw [show L.pt=node _ _ _ from hn] at hl
  have he := bridge_ok S.valid S.anchor S.far.1 S.far.2 hl (S.regular (anchor_line G hr))
    ⟨ht.1,ht.2.le⟩
  obtain ⟨U,X,Y,H,hx,hy,hz⟩ := G.prepend (p:=S.low L t) hv (fun Z hZ =>
    S.squeeze L Z (hv _ hZ) (G.control Z hZ L G.left) G.zero
      (G.safe Z hZ).hr (G.safe L G.left).hr ht) (by rw [S.k_low];linarith only [hw]) he
  refine ⟨U,X,Y,H,hx,hy.trans hr,?_,?_⟩
  · rw [Spec.normal,Spec.k,hx]
    exact S.low_norm _ _
  intro hp Z hZ
  by_cases e : Z=X
  · subst Z
    rw [Spec.reserve,H.zero,mul_zero,sub_zero,Spec.k,hx,S.k_low,S.r_low,Spec.diff]
    have h := G.cost_pos hv
    rw [Spec.diff] at h
    linarith only [mul_lt_mul_of_pos_left h (sq_pos_of_pos hp)]
  exact hz _ hZ e
end Chain

end PL01.Family.Coin.Noise.OracleGame.Ladder
