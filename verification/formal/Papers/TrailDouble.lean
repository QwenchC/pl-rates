import Papers.TrailPair
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

open Oracle Module Submodule
variable [FiniteDimensional ℝ E]
variable {x J : ℝ}

def firstRead (δ : ℝ) (A z : E) := (1+‖z‖^2/2,z-δ • A)

lemma double (M N : Alg E) (hd : 0<δ) (hx : 0<x)
    (h : ∀ l r, Market E δ x J {l,r}) (P : Submodule ℝ E)
    (hm : M [] ∈ P) (hn : N [] ∈ P) (dim : finrank ℝ P+7 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=1 ∧
      1-δ^2*J ≤ F.f (query F M 2) ∧ 1-δ^2*J ≤ F.f (query F N 2) := by
  obtain ⟨A,ha,ha'⟩ := axis P (by omega) hx
  let m := firstRead δ A (M [])
  let n := firstRead δ A (N [])
  let U := M [m]
  let V := N [n]
  let l := lineCoord δ x A U
  let r := lineCoord δ x A V
  obtain ⟨y,s,c,bid,det,cp,serve⟩ := h l r
  obtain ⟨P₁,h₁,a₁,d₁⟩ := enlarge P A
  obtain ⟨P₂,h₂,u₂,d₂⟩ := enlarge P₁ U
  obtain ⟨P₃,h₃,v₃,d₃⟩ := enlarge P₂ V
  obtain ⟨B,hb,ab,hb'⟩ := tilted (P:=P₃) (by omega) (h₃ (h₂ a₁)) ha hx det
  let Z := {z | z ∈ P₃ ∧ ⟪z,A⟫=0}
  let Y := remainder δ x A U
  let X := remainder δ x A V
  have hy : Y ∈ Z := project (h₃ (h₂ a₁)) (h₃ u₂) ha hd hx
  have hz : X ∈ Z := project (h₃ (h₂ a₁)) v₃ ha hd hx
  let u := claim δ A B bid l Y
  let v := claim δ A B bid r X
  let R := M [m,u]
  let S := N [n,v]
  obtain ⟨P₄,h₄,b₄,d₄⟩ := enlarge P₃ B
  obtain ⟨P₅,h₅,r₅,d₅⟩ := enlarge P₄ R
  obtain ⟨P₆,h₆,s₆,d₆⟩ := enlarge P₅ S
  obtain ⟨C,hc,hc'⟩ := axis P₆ (by omega) cp
  have hbasis : Basis Z A B C x y s c :=
    ⟨ha,hb,ab,hc,hc' _ (h₆ (h₅ (h₄ (h₃ (h₂ a₁))))),hc' _ (h₆ (h₅ b₄)),
     fun _ hz => hz.2,fun z hz => hb' z hz.1 hz.2,
     fun z hz => hc' z (h₆ (h₅ (h₄ hz.1)))⟩
  obtain ⟨L,hL⟩ := serve hbasis
  obtain ⟨F,hF,h₀,fst,snd,out⟩ := hL.play hd ⟨P₃.zero_mem,inner_zero_left _⟩
  have f₀ : response F (M [])=m := fst _ ⟨h₃ (h₂ (h₁ hm)),ha' _ hm⟩
  have f₁ : response F (N [])=n := fst _ ⟨h₃ (h₂ (h₁ hn)),ha' _ hn⟩
  have g₀ : response F U=u := by
    have he := snd l (by simp) Y hy
    rwa [show Y+δ • l • A=U from sub_add_cancel _ _] at he
  have g₁ : response F V=v := by
    have he := snd r (by simp) X hz
    rwa [show X+δ • r • A=V from sub_add_cancel _ _] at he
  refine ⟨F,hF,h₀,?_,?_⟩
  · change _ ≤ F.f (M [response F (M []),response F (M [response F (M [])])])
    rw [f₀,g₀]
    exact out R (hc' _ (h₆ r₅))
  · change _ ≤ F.f (N [response F (N []),response F (N [response F (N [])])])
    rw [f₁,g₁]
    exact out S (hc' _ s₆)

lemma dimension_nine (M N : Alg E) (hd : 0<δ) (hx : 0<x)
    (h : ∀ l r, Market E δ x J {l,r}) (dim : 9 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=1 ∧
      1-δ^2*J ≤ F.f (query F M 2) ∧ 1-δ^2*J ≤ F.f (query F N 2) := by
  obtain ⟨P,hu,hv,hr⟩ := enlarge (ℝ ∙ M []) (N [])
  exact double M N hd hx h P (hu (mem_span_singleton_self _)) hv
    (by have := one_dim (M []);omega)

end Coin.Trails
end PL01.Family
