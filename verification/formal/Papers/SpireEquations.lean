import Papers.SpireAnchor
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

structure Point (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) : Prop where
  localData : Local B
  inv : 0< mult B
  sigma : 0< startT k δ B A
  update_eq : B=update k δ B A
  price : Priced (matrix B) δ (gap k (table B) (matrix B)) A

namespace Point
variable (K : Point k δ B A)
include K

lemma multiplier : mult B=factor k δ B A^2 :=
  congrArg mult K.update_eq

lemma factor_ne : factor k δ B A≠0 := by
  have h := K.inv
  rw [K.multiplier] at h
  intro he
  rw [he] at h
  norm_num at h

lemma entry (p : Ix N) : B.1 p=load k δ B A p/factor k δ B A :=
  congrArg (fun u : Slot N => u.1 p) K.update_eq

lemma recover (p : Ix N) : load k δ B A p=B.1 p*factor k δ B A :=
  ((eq_div_iff K.factor_ne).mp (K.entry p)).symm

lemma sum_eq : Saddle.total (load k δ B A)=Saddle.total B.1*factor k δ B A := by
  simp only [Saddle.total,K.recover,sum_mul]

lemma factor_eq : startT k δ B A^2*Saddle.total B.1=1 := by
  apply mul_right_cancel₀ K.factor_ne
  rw [mul_assoc,←K.sum_eq,one_mul]
  rfl

lemma time_eq : startT k δ B A=Saddle.speed (matrix B) := by
  have ht : 0<Saddle.speed (matrix B) := one_div_pos.mpr (sqrt_pos.mpr K.localData.mp)
  apply (sq_eq_sq₀ K.sigma.le ht.le).mp
  apply mul_right_cancel₀ K.localData.mp.ne'
  rw [speed_square K.localData.mp,K.localData.mu,K.factor_eq]

lemma height :
    1-δ^2*debitAt k (table B) (matrix B)=A.t^2/2 := by
  have h := K.time_eq
  rw [startT] at h
  have he := K.price.arc.choose_spec.time
  have eq : √(2*(1-δ^2*debitAt k (table B) (matrix B)))=A.t := by linarith only [he,h]
  have hp := K.price.tp
  rw [←eq] at hp
  have hn := sq_sqrt (sqrt_pos.mp hp).le
  rw [eq] at hn
  linarith only [hn]

lemma square (p q : Ix N) :
    load k δ B A p*load k δ B A q=mult B*(B.1 p*B.1 q) := by
  rw [K.recover,K.recover,K.multiplier]
  ring

lemma diagonal (p : Ix N) :
    coeff N p^2=mult B*cost k δ B A (atom p p) := by
  have hs : 0<load k δ B A p^2 := by
    rw [sq,K.square]
    exact mul_pos K.inv (mul_pos (K.localData.pos p) (K.localData.pos p))
  have he : 0<coeff N p^2-gain k δ B A p p := sqrt_pos.mp (by
    change 0<load k δ B A p
    exact lt_of_le_of_ne (sqrt_nonneg _) (by intro e;rw [←e] at hs;norm_num at hs))
  have h : load k δ B A p^2=coeff N p^2-gain k δ B A p p := sq_sqrt he.le
  rw [sq,K.square,gain,pair,ite_eq_left rfl] at h
  linarith only [h]

lemma off (hp : q<p) : table B p q=mult B*cost k δ B A (atom p q) := by
  have h : table B p q=2*load k δ B A p*load k δ B A q+gain k δ B A p q := by
    have h := congrArg (fun b : Slot N => table b p q) K.update_eq
    simpa only [update,table,ite_eq_left hp] using h
  rw [h,mul_assoc,K.square,gain,pair,ite_eq_right hp.ne']
  ring

lemma station (hp : q<p) :
    matrix B p q=mult B*taxD k δ (Saddle.total B.1) A (table B) (matrix B) p q := by
  rw [matrix,element hp]
  have h := congrArg (fun b : Slot N => b.2.1 p q) K.update_eq
  simpa only [update,matrix,ite_eq_left hp] using h
end Point

end PL01.Family.Coin.Fixed.Core.Star
