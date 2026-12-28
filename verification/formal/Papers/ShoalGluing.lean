import Papers.SpireUpper
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}

variable {F : Finset (Ix N)}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P : Saddle.Input (Ix N) → G} {Q : Word F → Saddle.Input (Ix N) → G}
  {D₀ : Saddle.Input (Ix N) →L[ℝ] G}

/-- Agreement of the derivatives along the ordering variables. -/
lemma tangent_zero (w : Word F) (d : Decr H w.val)
    (hp : HasFDerivAt P D₀ (refPt U H)) (z : G)
    (hc : ∀ᶠ Y in 𝓝 H, Decr Y w.val → P (refPt U Y)=z) (V : Row N) :
    D₀ (0,V)=0 := by
  have he (W : Row N) (hw : Decr W w.val) : D₀ (0,W)=0 := by
    have h₀ : HasFDerivAt (𝕜:=ℝ) (fun _ : Saddle.Input (Ix N) => z) 0 (refPt U H) :=
      hasFDerivAt_const (𝕜:=ℝ) _ _
    apply Saddle.along hp h₀ (0,W)
    filter_upwards [(Saddle.ray_limit H W).eventually hc,self_mem_nhdsWithin] with t hx ht
    simpa [refPt] using
      hx (d.add hw (mem_Ici.mp ht))
  obtain ⟨W,h₁,h₂⟩ := directions w.property.1 V
  have e : ((0 : Mat N × ℝ),V)=(0,W+V)-(0,W) := by ext <;> simp
  rw [e,map_sub,he _ h₁,he _ h₂,sub_zero]

lemma strict_glue (K : Selection sector P Q (refPt U H))
    (v : G) (hb : ∀ᶠ Y in 𝓝 H,P (refPt U Y)=v)
    (hd : ∀ w : Word F,Decr H w.val → ContDiffAt ℝ ω (Q w) (refPt U H)) :
    ∃ D : Saddle.Input (Ix N) →L[ℝ] G, HasStrictFDerivAt P D (refPt U H) := by
  let D := fun j => fderiv ℝ (Q j) (refPt U H)
  have h (w : Word F) (d : Decr H w.val) : HasStrictFDerivAt (Q w) (D w) (refPt U H) :=
    (hd w d).hasStrictFDerivAt (by simp)
  have h₁ (w : Word F) (d : Decr H w.val) (Y : Row N) : D w (0,Y)=0 := by
    refine tangent_zero w d (h w d).hasFDerivAt v ?_ _
    have ht : ContinuousAt (fun Z => refPt U Z) H := by unfold refPt;fun_prop
    filter_upwards [ht.eventually K.coincides,hb] with Z he hZ h₀
    exact (he w h₀).symm.trans hZ
  obtain ⟨w,hw⟩ := K.covers (refPt U H)
  refine ⟨D w,K.strict ?_⟩
  intro i hi
  refine (h i hi).congr_fderiv ?_
  have h₂ (Y : Mat N × ℝ) : D i (Y,0)=D w (Y,0) := by
    apply Saddle.along (h i hi).hasFDerivAt (h w hw).hasFDerivAt
    filter_upwards [(Saddle.ray_limit (refPt U H) (Y,0)).eventually K.coincides] with t he
    have h₃ : (refPt U H+t • (Y,0)).2=H := by simp [refPt]
    exact (he i (by rw [sector,h₃];exact hi)).symm.trans
      (he w (by rw [sector,h₃];exact hw))
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  rw [show (x,y)=(x,0)+(0,y) by ext <;> simp,map_add,map_add,h₂,h₁ i hi,h₁ w hw]

end PL01.Family.Coin.Fixed.Core.Star
