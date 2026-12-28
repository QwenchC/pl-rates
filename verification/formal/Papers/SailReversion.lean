import Papers.SailSplit
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {F : Finset ι} {U V : Vec ι}
  {P : E × Vec ι → E × Vec ι} {B : Word F → E × Vec ι → E × Vec ι}
  {D D₁ : E × Vec ι →L[ℝ] E × Vec ι} {w₀ : Word F}

omit [Fintype ι] [DecidableEq ι] in
lemma upstairs (h : Function.Injective (fun x => (D (x,0)).1))
    (hv : ∀ V, D (0,V)=(0,V)) : Function.Injective D := by
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  have d (x : E) (y : Vec ι) : D (x,y)=D (x,0)+(0,y) := by
    rw [←hv,←map_add]
    congr 1
    ext <;> simp
  rw [d x y,d a b] at e
  have he := congrArg Prod.fst e
  simp only [Prod.fst_add,add_zero] at he
  have hx : x=a := h he
  subst a
  rw [add_right_inj] at e
  have ey : y=b := congrArg Prod.snd e
  rw [ey]

variable [FiniteDimensional ℝ E]

lemma sector_inverse
    (H : Selection sector P B (x₀,U))
    (hv : ∀ᶠ Y in 𝓝 U,P (x₀,Y)=(x₀,Y))
    (hb : ∀ j : Word F,Decr U j.val → ContDiffAt ℝ ω (B j) (x₀,U))
    (hj : ∀ j : Word F,Decr U j.val → Function.Injective
      (fun x => (fderiv ℝ (B j) (x₀,U) (x,0)).1)) :
    ∃ G L,Solved sector P B (x₀,U) G L := by
  let _ := FiniteDimensional.complete ℝ E
  let _ := FiniteDimensional.complete ℝ (E × Vec ι)
  let D := fun j => fderiv ℝ (B j) (x₀,U)
  have h (j : Word F) (d : Decr U j.val) : HasFDerivAt (B j) (D j) (x₀,U) :=
    ((hb j d).hasStrictFDerivAt (by simp)).hasFDerivAt
  have v (j : Word F) (d : Decr U j.val) : ∀ V,D j (0,V)=(0,V) := by
    apply vertical (h j d) d
    have e : ContinuousAt (fun Y : Vec ι => (x₀,Y)) U := by fun_prop
    filter_upwards [e.eventually H.coincides,hv] with Y h h₁ h₂
    exact (h j h₂).symm.trans h₁
  obtain ⟨j,d⟩ := H.covers (x₀,U)
  have he (k : Word F) (hk : Decr U k.val) : D k=D j := by
    apply parallel (h k hk) (h j d) _ (v k hk) (v j d)
    have e : ContinuousAt (fun x : E => (x,U)) x₀ := by fun_prop
    filter_upwards [e.eventually H.coincides] with x h
    exact (h k hk).symm.trans (h j d)
  have hi := upstairs (D:=D j) (hj j d) (v j d)
  let L := ContinuousLinearEquiv.ofBijective (D j) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  apply H.inverse L
  exact fun k hk => ⟨hb k hk,(h k hk).congr_fderiv (he k hk)⟩

end PL01.Family.Coin.Fixed.Core.Saddle
