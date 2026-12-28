import Papers.KeelEnd
import Papers.KeelLog
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

namespace Prefix
variable (K : Prefix R C M₀ W k l n Z G)
include K

lemma keep_axis (a₀ : NextAxis C M₀ V e k l n) (hi : i≤ n)
    (hp : x-realPoint R Z G i∈C.Pᗮ) (hx : ⟪x,e⟫=0) :
    x-realPoint R Z G i∈(extended C.P e)ᗮ := by
  apply ortho_extend hp
  have he : realPoint R Z G i∈C.P := by
    rw [K.axes]
    exact Submodule.smul_mem _ _ (sub_mem (tip_mem _ _ hi) (old _ hi))
  rw [inner_sub_left,hx,Oracle.Ill.Roof.polar he a₀.perp,sub_self]

open Trails
lemma final_read (a₀ : NextAxis C M₀ V e k l n) (hn : n+1=N)
    (m : Models (R.mat Z) H N) (h : ∀ i≤ n,spread H i=spread G i) (he : entered H N=extended C.P e)
    {f : Smooth E} (sol : Trails.Solution (Trails.cone R.δ 0 (↑((entered H N)ᗮ) : Set E) (covers R Z H N)) f)
    (hi : i≤ n) (ho : C.opt x=recordAt R Z G i) (hp : x-realPoint R Z G i∈C.Pᗮ)
    (hx : ⟪x,e⟫=0) : Oracle.response f x=Oracle.response C.fn x := by
  have ha := K.keep_axis a₀ hi hp hx
  have hs : Same Z Z n := fun _ _ => rfl
  rw [←he,←same_loc (R:=R) hs K.age.le h hi] at ha
  rw [←same_mark (R:=R) hs K.age.le h hi] at ho
  have h₁ := sol.read (U:=spread H i) (x:=tipAt (R.plan Z) H i-spread H i) ha
    (Play.fits K.hz (by omega : i<N) m) (by abel)
    (show (spread H i,plane R Z H i)∈covers R Z H N from ⟨i,by omega,rfl⟩) rfl
  rw [Trails.Reads,realPoint,sub_add_cancel,
    show x-R.δ • (tipAt (R.plan Z) H i-spread H i)-R.δ • spread H i=
      x-R.δ • tipAt (R.plan Z) H i by module] at h₁
  simp only [Oracle.response,h₁.1,h₁.2,C.val,C.grad,ho,recordAt,ht_eq]

lemma finish (a₀ : NextAxis C M₀ V e k l n) (hn : n+1=N)
    (hE : N+1≤finrank ℝ E) : Lower R M₀ := by
  obtain ⟨H,hh,hg,h₁⟩ := attach (R.pos K.hz) hE K.age K.frame
    (show e∈(entered G n)ᗮ by rw [←K.axes];exact a₀.perp) a₀.norm
  rw [hn] at hh h₁
  rw [←K.axes] at h₁
  obtain ⟨f,hf,sol⟩ := (Play.fits K.hz (by omega : 0<N) hh).realize R.hd
  have eq : query f M₀ N=query C.fn M₀ N := by
    exact Oracle.agree fun i hi => K.final_read a₀ hn hh hg h₁ sol (by omega : i≤ n)
      (K.hit i (by omega)) (K.proj i (by omega)) (a₀.fresh (by omega))
  have he := K.final_read a₀ hn hh hg h₁ sol (Nat.zero_le n) K.zero
    (by simp [realPoint]) (inner_zero_left _)
  refine ⟨f,hf,(congrArg Prod.fst he).trans K.log.start,?_⟩
  rw [eq]
  apply sol.out (end_wall K.hz hh hn)
  have hp := last_orth K.hz hh hn
  rw [fix_prefix hg,←K.axes] at hp
  have hl : spread H N∈extended C.P e := h₁ ▸ old H le_rfl
  obtain ⟨x,hx,y,hy,hl⟩ := Submodule.mem_sup.mp hl
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hy
  have hz : x∈C.Pᗮ := by
    rw [←hl] at hp
    exact (C.Pᗮ).add_mem_iff_left ((C.Pᗮ).smul_mem s a₀.perp) |>.mp hp
  have h0 : x=0 := by
    have hv := (C.P.mem_orthogonal' _).mp hz x hx
    exact inner_self_eq_zero.mp hv
  rw [←hl,h0,zero_add,real_inner_smul_left,real_inner_comm,
    a₀.fresh (by omega : N≤ n+1),mul_zero]
end Prefix

end PL01.Family.Coin.Fixed.Core.Star.Play
