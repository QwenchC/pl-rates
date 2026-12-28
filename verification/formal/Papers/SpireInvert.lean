import Papers.SpirePieces
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

lemma inject (hn : 2≤N) (hk : k<N) (w : Word (free N k)) (d : Decr (origin N k) w.val) :
    Function.Injective
      (fun u => (fderiv ℝ (localSys k w) (initialPt N k) (u,0)).1) := by
  let D := fderiv ℝ (localSys k w) (initialPt N k)
  have h : HasFDerivAt (localSys k w) D (initialPt N k) :=
    ((localSys_cda hn hk w).hasStrictFDerivAt (by simp)).hasFDerivAt
  have h₀ : 0<N := by omega
  let R : State N →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Slot N)).comp (ContinuousLinearMap.fst ℝ (ℝ × Slot N) (Row N))
  have h₁ (u : ℝ × Slot N) : (D (u,0)).1.1=u.1 := by
    have he : R ∘ localSys k w=R := rfl
    have hc := R.hasFDerivAt.comp (initialPt N k) h
    rw [he] at hc
    exact DFunLike.congr_fun (hc.unique R.hasFDerivAt) (u,0)
  have h₂ (u : Slot N) : D ((0,u),0)=((0,u),0) := by
    apply Saddle.along h (hasFDerivAt_id _)
    filter_upwards [(Saddle.ray_limit (initial N) u).eventually (sys_start h₀ rfl)] with t ht
    have he := zero_sys hn ht (proper hk).bright hk
    rw [agree _ (proper hk).bright d h₀] at he
    simpa [initialPt] using he
  intro x y e
  change (D (x,0)).1=(D (y,0)).1 at e
  have hx : x.1=y.1 := by rw [←h₁ x,←h₁ y,e]
  have he : (D ((0,x.2-y.2),0)).1=0 := by
    have ha : (((0,x.2-y.2),0) : State N)=(x,0)-(y,0) := by
      apply Prod.ext
      · exact Prod.ext (by simp [hx]) (by rfl)
      simp
    rw [ha,map_sub,Prod.fst_sub,e,sub_self]
  rw [h₂] at he
  exact Prod.ext hx (sub_eq_zero.mp (congrArg Prod.snd he))

lemma inverse (hn : 2≤N) (hk : k<N) :
    ∃ G L,Solved sector (system k) (localSys k) (initialPt N k) G L := by
  apply sector_inverse (chosen hk)
  · filter_upwards [bright_near (proper hk).bright] with Y hY
    exact zero_sys hn (init_local (by omega)) hY hk
  · exact fun j _ => localSys_cda hn hk j
  exact inject hn hk

def source (N k : ℕ) (δ : ℝ) : State N := ((δ,initial N),origin N k)

theorem analytic_system (hn : 2≤N) (hk : k<N) :
    ∃ (w : Word (free N k)) (e : ℝ → State N), Decr (origin N k) w.val ∧
    e 0=initialPt N k ∧ ContDiffAt ℝ ω e 0 ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),Decr (e δ).2 w.val ∧ system k (e δ)=source N k δ := by
  obtain ⟨G,L,H⟩ := inverse hn hk
  obtain ⟨j,hj,he,hc,h⟩ := H.select (chosen hk) (Y:=source N k) (by unfold source;fun_prop)
    (fixed hn hk).symm
  exact ⟨j,_,hj,he,hc,h.mono fun _ hx => hx.2⟩

end PL01.Family.Coin.Fixed.Core.Star
