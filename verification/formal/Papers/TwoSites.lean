import Papers.PiecewiseTest
import Papers.Lift
/-! Two distinct slots recover the rate for any lower curvature. All other slots can be repetitions. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {Q : α → Prop} {x y : ℝ}
open scoped RealInnerProductSpace
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {X Y W : α → E}
open Interp Interp.Billiard
namespace Charts
variable {a l d s t w r : α → ℝ}
variable {P : α → Arena E ι}

variable {D : α → ι → Site E}
variable {p b : ℝ} [FiniteDimensional ℝ E] 
variable {ℓ q h : ℝ} {i j₀ : ι}

def duo (i : ι) (x g v : E) (b h q : ℝ) (j : ι) : Site E :=
  if j=i then ⟨x,b,g⟩ else ⟨x-h • g,q*b,v⟩

def Possible (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (i : ι) (p ℓ h q : ℝ) :=
  ∃ x g v : E, ∃ b, 0<b ∧ Fits p ℓ (duo i x g v b h q)

lemma ceiling (H : Valid p ℓ) (hne : j₀≠i) (hp : Possible E i p ℓ h q) : q≤rate p ℓ h := by
  obtain ⟨x,g,v,b,hb,F,hl,hf,he,hs⟩ := hp
  have h0 := hs _ (mem_range_self i)
  have h1 := hs _ (mem_range_self j₀)
  simp only [duo,ite_true,ite_eq_right hne] at h0 h1
  have hn (x : E) : 0≤F.f x := he.1 (mem_range_self x)
  have hu := (exact_rate H h).upper F hf hl hn x 1
  rw [Function.iterate_one,step,h0.2,h0.1,pow_one,h1.1] at hu
  exact le_of_mul_le_mul_right hu hb

lemma achieved (H : Valid p ℓ) (hd : 2≤finrank ℝ E) (h : ℝ) (i : ι) :
    Possible E i p ℓ h (rate p ℓ h) := by
  obtain ⟨J⟩ := Lift.frame (D:=Plane) (E:=E) (by simpa [Plane] using hd)
  obtain ⟨F,x,hp,hl,hn,he,hx,ha⟩ := (exact_rate.{0} H h).sharp
  let G := Lift.extend J F
  have hG : Admissible G p ℓ := Lift.admissible J F H ⟨hp,hl,hn,he⟩
  have h0 (y) : G.f (J y)=F.f y := by simp [G,Lift.value,Lift.rest]
  have h1 : G.g (J x)=J (F.g x) := by simp [G,Lift.gradient,Lift.rest]
  have ht : G.f (step G h (J x))=rate p ℓ h*G.f (J x) := by
    have hu := ha 1
    rw [Function.iterate_one,pow_one] at hu
    rw [step,h1,← map_smul,← map_sub,h0,h0]
    exact hu
  refine ⟨J x,G.g (J x),G.g (step G h (J x)),G.f (J x),by rwa [h0],G,hG.lower,hG.pl,?_,?_⟩
  · obtain ⟨y,hy⟩ := hG.attains
    exact (show IsLeast (range G.f) 0 from
      ⟨⟨y,hy⟩,by rintro _ ⟨z,rfl⟩;exact hG.nn z⟩).isGLB
  rintro _ ⟨j,rfl⟩
  by_cases e : j=i
  · simp [duo,e]
  simp only [duo,ite_eq_right e]
  exact ⟨ht,rfl⟩

end Charts

end PL01.Family.RealSigns
