import Papers.ActionEdges
import Papers.ActionGram
import Papers.ActionSpace
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

structure Moves (F : ℝ → State) (t : ℝ) (V : State) : Prop where
  dA : HasDerivAt (fun s => (F s).A) V.A t
  dd : HasDerivAt (fun s => (F s).d) V.d t
  dH : HasDerivAt (fun s => (F s).H) V.H t
  dN : HasDerivAt (fun s => (F s).N) V.N t
  dr : HasDerivAt (fun s => (F s).r) V.r t
  dt : HasDerivAt (fun s => (F s).t) V.t t
  dI : HasDerivAt (fun s => (F s).I) V.I t
  dG : HasDerivAt (fun s => (F s).G) V.G t
  dJ : HasDerivAt (fun s => (F s).J) V.J t
  dT : HasDerivAt (fun s => (F s).T) V.T t

namespace Model
variable (B : Model E p ℓ β)

def base (U : State) (P : E) (df c0 : ℝ) :=
  c0+p*U.I*B.F 0+(1-ℓ)*(U.T*⟪P,B.Y⟫-U.J*B.credit-U.G*df)

def extra (U : State) (P : E) (df c0 : ℝ) :=
  U.H*U.r*(‖P‖^2/2)+U.H*U.t*⟪P,B.Y⟫+U.N*U.t*(‖B.Y‖^2/2)+B.base U P df c0

def value (U : State) (P : E) (df c0 : ℝ) (z : E) :=
  U.A*(‖z‖^2/2)-U.H*⟪P,z⟫-U.N*⟪B.Y,z⟫-U.d*psi B.sec z + B.extra U P df c0

def valueD (U V : State) (P : E) (df : ℝ) (z : E) :=
  U.change V z P B.Y (psi B.sec z)+B.base V P df 0

variable {P : E} {df c0 : ℝ} {U V : State} {R : Weights} {F : ℝ → State}

lemma base_der (h : Moves F t V) :
    HasDerivAt (fun u => B.base (F u) P df c0) (B.base V P df 0) t := by
  rw [base,zero_add]
  exact ((((h.dI.const_mul p).mul_const (B.F 0)).const_add c0).add
    ((((h.dT.mul_const ⟪P,B.Y⟫).sub (h.dJ.mul_const B.credit)).sub
      (h.dG.mul_const df)).const_mul (1-ℓ)))

lemma extra_der (h : Moves F t V) :
    HasDerivAt (fun u => B.extra (F u) P df c0)
    ((V.H*(F t).r+(F t).H*V.r)*(‖P‖^2/2)+(V.H*(F t).t+(F t).H*V.t)*⟪P,B.Y⟫+
      (V.N*(F t).t+(F t).N*V.t)*(‖B.Y‖^2/2)+B.base V P df 0) t := by
  exact (((((h.dH.mul h.dr).mul_const (‖P‖^2/2)).add
    ((h.dH.mul h.dt).mul_const ⟪P,B.Y⟫)).add
    ((h.dN.mul h.dt).mul_const (‖B.Y‖^2/2))).add
    (B.base_der (P:=P) (df:=df) (c0:=c0) h))

lemma value_along (h : Moves F t V) (z : E) :
    Along (fun u => B.value (F u) P df c0) t z ((F t).slope z (Q B.sec z) P B.Y)
      (B.valueD (F t) V P df z) := by
  have m := ((((Along.half z t |>.leftMul h.dA).sub
    ((Along.dot P z t).leftMul h.dH)).sub
    ((Along.dot B.Y z t).leftMul h.dN)).sub
    ((Along.complementary B.sec z t).leftMul h.dd)).add
    (Along.time (B.extra_der (P:=P) (df:=df) (c0:=c0) h) z)
  simp only [add_zero,mul_zero] at m
  convert! m using 1
  unfold valueD State.change
  ring
end Model
end PL01.Family.PG.Action
