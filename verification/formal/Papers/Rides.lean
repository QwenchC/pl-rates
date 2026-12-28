import Papers.Mirror
/-! Transport a moving-ball problem between arbitrary real Hilbert spaces. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

structure Rides (a l d T : ℝ) (w g : E) (X : ℝ → E) : Prop where
  left : X 0=w
  right : X T=g
  short : ∀ t ∈ Icc (0:ℝ) T, ∀ s ∈ Icc (0:ℝ) T, ‖X t-X s‖ ≤ l*|t-s|
  inside : ∀ t ∈ Icc (0:ℝ) T, ‖X t‖^2 ≤ d+l*a*t^2

def Fits (a l d T : ℝ) (w g : E) := ∃ X, Rides a l d T w g X

lemma transport {g w : E} {G W : D} (hg : ‖g‖=‖G‖) (hw : ‖w‖=‖W‖)
    (hi : ⟪g,w⟫ ≤ ⟪G,W⟫) (h : Fits a l d T w g) : Fits a l d T W G := by
  let i : E → WithLp 2 (E × D) := fun x => mix 1 x 0
  let j : D → WithLp 2 (E × D) := fun y => mix 1 0 y
  let p : WithLp 2 (E × D) → D := fun x => x.ofLp.2
  have proj (x : WithLp 2 (E × D)) : ‖p x‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq x,WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ni (x : E) : ‖i x‖=‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [i,mix_sq]
  have nj (x : D) : ‖j x‖=‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [j,mix_sq]
  let n := i g-j G
  let F := fun x => bounce n (i x)
  have eg : F g=j G := strike (by rw [ni,nj,hg])
  have ew : ‖F w‖=‖j W‖ := by rw [show F w=bounce n (i w) from rfl,reflected,ni,nj,hw]
  have ii : ⟪j G,F w⟫ ≤ ⟪j G,j W⟫ := by
    have hdiff : ‖F g-F w‖=‖g-w‖ := by
      rw [reflect_diff]
      simp only [i,mix_sub,sub_self]
      exact ni _
    rw [eg] at hdiff
    have hsq := congrArg (·^2) hdiff
    rw [norm_sub_sq_real,norm_sub_sq_real,ew,nj,nj,hg,hw] at hsq
    have hh : ⟪j G,j W⟫=⟪G,W⟫ := by simp only [j,mix_inner];simp
    rw [hh];linarith
  let φ := fun x => foldTo (F w-j W) (F x)
  have le (x y : E) : ‖p (φ x)-p (φ y)‖ ≤ ‖x-y‖ := by
    refine (proj (φ x-φ y)).trans ((folded _ _ _).trans ?_)
    unfold F
    rw [reflect_diff]
    simp only [i,mix_sub,sub_self]
    exact (ni _).le
  have hg' : φ g=j G := by unfold φ; rw [eg,fixed ii]
  have hw' : φ w=j W := folded_at ew
  have hj (x : D) : p (j x)=x := one_smul ℝ _
  obtain ⟨X,hX⟩ := h
  refine ⟨fun t => p (φ (X t)),?_,?_,fun t ht s hs =>
    (le _ _).trans (hX.short t ht s hs),?_⟩
  · rw [hX.left,hw',hj]
  · rw [hX.right,hg',hj]
  intro t ht
  apply le_trans _ (hX.inside t ht)
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (proj _).trans ?_
  unfold φ foldTo F
  split_ifs <;> simp only [reflected,ni,le_refl]

end Interp.Anchor
end PL01.Family
