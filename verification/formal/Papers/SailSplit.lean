import Papers.SailRay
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

def sector (w : Word F) (x : E × Vec ι) := Decr x.2 w.val

omit [NormedSpace ℝ E] in
lemma sectors (h : ∀ᶠ x in 𝓝 (x₀,U),∀ j,sector j x → P x=B j x) :
    Selection sector P B (x₀,U) := by
  refine ⟨fun x => ⟨sorted F x.2,sorted_order F _⟩,?_,h⟩
  exact Eventually.of_forall fun x => eventually_all.mpr fun w : Word F =>
    decr_closed (P:=fun y : E × Vec ι => y.2) continuousAt_snd w.val

lemma vertical (h : HasFDerivAt (B w₀) D (x₀,U)) (d : Decr U w₀.val)
    (hc : ∀ᶠ H in 𝓝 U,Decr H w₀.val → B w₀ (x₀,H)=(x₀,H)) (V : Vec ι) :
    D (0,V)=(0,V) := by
  have a (W : Vec ι) (hw : Decr W w₀.val) : D (0,W)=(0,W) := by
    apply along h (hasFDerivAt_id _) (0,W)
    filter_upwards [(ray_limit U W).eventually hc,self_mem_nhdsWithin] with t he ht
    simpa using he (d.add hw (mem_Ici.mp ht))
  obtain ⟨W,h₁,h₂⟩ := directions w₀.property.1 V
  have he : ((0:E),V)=(0,W+V)-(0,W) := by ext <;> simp
  rw [he,map_sub,a _ h₂,a _ h₁]

omit [DecidableEq ι] in
lemma parallel (h : HasFDerivAt P D (x₀,U))
    {R : E × Vec ι → E × Vec ι} (g : HasFDerivAt R D₁ (x₀,U))
    (hc : ∀ᶠ x in 𝓝 x₀, P (x,U)=R (x,U))
    (hp : ∀ V, D (0,V)=(0,V)) (hr : ∀ V, D₁ (0,V)=(0,V)) : D=D₁ := by
  have he (v : E) : D (v,0)=D₁ (v,0) := by
    apply along h g
    filter_upwards [(ray_limit x₀ v).eventually hc] with _ hx
    simpa using hx
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  rw [show (x,y)=(x,0)+(0,y) by ext <;> simp,map_add,map_add,he,hp,hr]

end PL01.Family.Coin.Fixed.Core.Saddle
