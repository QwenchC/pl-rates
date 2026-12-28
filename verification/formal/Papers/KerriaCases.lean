import Papers.KerriaExistence
import Papers.BankSharp
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : Split E} {p ℓ β r : ℝ} {x y z : E}

namespace Split
variable (H : A.Data p ℓ)
include H

theorem stationary (hx : x∈A.D) (hz : A.F x=0) (hb : 0<β) :
    A.Update β x y ↔ y=x := by
  let t := |ℓ|+1
  have ht : 0≤ t := by unfold t;positivity
  have hm : A.aux x t x=A.env x t := by
    refine le_antisymm ?_ (H.env_le ht x hx)
    have hh : 0≤A.env x t :=
      le_csInf (Set.Nonempty.image _ ⟨x,hx⟩) (H.bottom ht x)
    simpa [aux,sqdist,hz] using hh
  have hs : A.Update β x x := by
    refine Update.of_sub hb.le hx hx ?_
    simpa using H.sub_min hx ht hm
  exact ⟨fun h => (well_defined H hx hb).unique h hs,fun h => h.symm ▸ hs⟩

theorem raise_parameter (hℓ : 0<ℓ) (ho : IsGLB (A.F '' A.D) 0) : A.Data ℓ ℓ := by
  refine ⟨hℓ,H.low,H.cvx,H.closed,H.nn,?_⟩
  intro x hx v hv
  have hh : A.F x-‖A.f.g x+v‖^2/(2*ℓ)≤0 := by
    apply ho.2
    rintro _ ⟨y,hy,rfl⟩
    have hs := sq_nonneg ‖A.f.g x+v+ℓ • (y-x)‖
    rw [norm_add_sq_real,real_inner_smul_right,inner_add_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hℓ,mul_pow] at hs
    have hg := add_le_add (H.low x y) (hv y hy)
    unfold F
    field_simp
    linarith only [hs,mul_le_mul_of_nonneg_left hg hℓ.le]
  field_simp at hh
  linarith

lemma lowered {q : ℝ} (hq : 0<q) (h : q≤p) : A.Data q ℓ := by
  refine ⟨hq,H.low,H.cvx,H.closed,H.nn,?_⟩
  intro x hx v hv
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h two_pos.le)
    (H.nn x hx)).trans (H.pl x hx v hv)

end Split

theorem same_parameter {k : ℕ} (hp : 0<p) (h : p≤ℓ) :
    Outer.ratios p ℓ β k=Outer.ratios ℓ ℓ β k := by
  ext u
  constructor
  · rintro ⟨D,a,b,c,A,f,H,ho,rest⟩
    exact ⟨D,a,b,c,A,f,Split.raise_parameter H (hp.trans_le h) ho,ho,rest⟩
  rintro ⟨D,a,b,c,A,f,H,rest⟩
  exact ⟨D,a,b,c,A,f,Split.lowered H hp h,rest⟩

end PL01.Family.PG
