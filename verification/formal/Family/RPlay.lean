import Family.RBalance
/-! Lifting two sampled trajectories into a common balance sheet. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle

variable {q : Params} {F : Smooth E} {A B P C₀ C₁ : E}

def negGrad (F : Smooth E) (x : E) := -F.g x

def credit (F : Smooth E) (x : E) := F.f x-⟪negGrad F x,negGrad F x⟫/2

def fee (F : Smooth E) (x y : E) :=
  credit F x-credit F y+⟪negGrad F y,x+negGrad F x-(y+negGrad F y)⟫

def Params.xB (q : Params) (A : E) := (1+q.h) • A
def Params.xT (q : Params) (A : E) := (1+q.d) • A
def Params.xC (q : Params) (A R : E) := q.xB A+q.r • A+q.b • R

structure Round (q : Params) (F : Smooth E) (A B P C₀ C₁ : E) : Prop where
  a : negGrad F 0=A
  b : negGrad F (q.xB A)=B
  t : negGrad F (q.xT A)=B+P
  c₀ : negGrad F (q.xC A B)=C₀
  c₁ : negGrad F (q.xC A (B+P))=C₁

def shortFee (q : Params) (F : Smooth E) (A : E) := fee F 0 (q.xB A)
def extraFee (q : Params) (F : Smooth E) (A : E) := fee F (q.xT A) (q.xB A)
def lastFee (q : Params) (F : Smooth E) (A B P : E) :=
  (3*fee F (q.xB A) (q.xC A B)+fee F (q.xB A) (q.xC A (B+P)))/4

def avg (q : Params) (F : Smooth E) (A B P : E) :=
  (3*F.f (q.xC A B)+F.f (q.xC A (B+P)))/4

namespace Round
variable (s : Round q F A B P C₀ C₁)
include s

lemma middle :
    shortFee q F A-extraFee q F A-⟪P,B+q.d • A+P⟫=fee F 0 (q.xT A) := by
  simp only [shortFee,extraFee,fee,s.a,s.b,s.t]
  simp only [Params.xT,zero_add,inner_add_left,
    inner_add_right,inner_sub_right,real_inner_smul_right]
  ring

lemma path_cost (a : ℝ) :
    q.D a A B (mix C₀ C₁) P (shortFee q F A) (lastFee q F A B P) (extraFee q F A) =
      q.u*fee F (q.xT A) 0+(q.v-q.θ)*fee F (q.xT A) (q.xB A)+
      a*((3*fee F (q.xT A) (q.xC A B)+fee F (q.xT A) (q.xC A (B+P)))/4) := by
  simp only [Params.D,Params.mass,shortFee,extraFee,lastFee,fee,s.a,s.b,s.t,s.c₀,s.c₁]
  simp only [mix,Params.xB,Params.xT,zero_add,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

lemma decrease :
    F.f 0-avg q F A B P =
      q.J A B (mix C₀ C₁) P (shortFee q F A) (lastFee q F A B P)+
        3/32*‖C₁-C₀+q.b • P‖^2 := by
  rw [←variance]
  simp only [avg,shortFee,lastFee,fee,credit,s.a,s.b,s.c₀,s.c₁]
  simp only [Params.edge,Params.xC,Params.xB,zero_add,inner_add_right,inner_sub_right,
    real_inner_smul_right,real_inner_comm A B]
  ring
end Round
