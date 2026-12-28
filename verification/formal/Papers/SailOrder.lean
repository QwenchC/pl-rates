import Papers.SailChain
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {xs ys : List ι} {H : Vec ι}

def Decr (H : Vec ι) (xs : List ι) := xs.Pairwise fun i j => H j≤H i
def peak (H : Vec ι) : List ι → ℝ
  | [] => 0
  | i::_ => H i
def tape (I : Finset ι) (H : Vec ι) : List ι → List (Finset ι × ℝ)
  | [] => []
  | i::is => (I.erase i,H i-peak H is)::tape (I.erase i) H is
def run (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (H : Vec ι) (xs : List ι) :=
  plan M δ A (tape I H xs)

@[simp] lemma run_nil (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (H : Vec ι) :
    run M δ I A H []=A := rfl
lemma run_cons (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (H : Vec ι)
    (i : ι) (xs : List ι) :
    run M δ I A H (i::xs) =
    run M δ (I.erase i) (fly M δ (I.erase i) A (H i-peak H xs)) H xs := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma Decr.tail (h : Decr H (i::xs)) : Decr H xs := (List.pairwise_cons.mp h).2

omit [Fintype ι] [DecidableEq ι] in
lemma Decr.high (h : Decr H (i::xs)) (hj : j∈i::xs) : H j≤H i := by
  rcases List.mem_cons.mp hj with e|e
  · exact e ▸ le_rfl
  exact (List.pairwise_cons.mp h).1 j e

omit [Fintype ι] in
lemma Decr.erase (h : Decr H xs) (i : ι) : Decr H (xs.erase i) := List.Pairwise.erase i h

omit [Fintype ι] [DecidableEq ι] in
lemma Decr.topValue (h : Decr H xs) (hi : i∈xs) (ht : ∀ j∈xs,H j≤H i) : Saddle.peak H xs=H i := by
  cases xs with
  | nil => simp at hi
  | cons j js => exact le_antisymm (ht j List.mem_cons_self) (h.high hi)

lemma interchange (h : H i=H j) :
    run M δ I A H (i::j::xs)=run M δ I A H (j::i::xs) := by
  rw [run_cons,run_cons M δ I A H j,peak,peak,h,sub_self,fly_zero,fly_zero,
    run_cons,run_cons M δ (I.erase j),erase_right_comm,h]

lemma Decr.front (h : Decr H xs) (hi : i∈xs) (ht : ∀ j∈xs,H j≤H i) :
    run M δ I A H xs=run M δ I A H (i::xs.erase i) := by
  induction xs generalizing I A with
  | nil => simp at hi
  | cons j js ih =>
    by_cases he : j=i
    · subst j;rw [List.erase_cons_head]
    have hij := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
    have hx := fun k hk => ht k (List.mem_cons_of_mem j hk)
    have hb := h.tail.topValue hij hx
    rw [List.erase_cons_tail (by simpa using he),interchange (h.high hi |>.antisymm (ht _ List.mem_cons_self)),
      run_cons,run_cons M δ I A H j (i::_),hb,peak]
    exact ih h.tail hij hx

lemma Decr.invariant (h : Decr H xs) (g : Decr H ys) (p : xs.Perm ys) :
    run M δ I A H xs=run M δ I A H ys := by
  induction xs generalizing I A ys with
  | nil => rw [p.symm.eq_nil]
  | cons i is ih =>
    have hi := p.mem_iff.mp (show i∈i::is from List.mem_cons_self)
    have e := p.trans (List.perm_cons_erase hi)
    have hx := e.cons_inv
    have hg := g.erase i
    have he : peak H is=peak H (ys.erase i) := by
      cases is with
      | nil => rw [hx.symm.eq_nil]
      | cons j js =>
        exact (hg.topValue (hx.mem_iff.mp List.mem_cons_self)
          (fun _ hj => h.tail.high (hx.mem_iff.mpr hj))).symm
    rw [g.front hi (fun _ hj => h.high (p.mem_iff.mpr hj)),run_cons,run_cons M δ I A H i (ys.erase i),he]
    exact ih h.tail hg hx

end PL01.Family.Coin.Fixed.Core.Saddle
