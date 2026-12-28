import Papers.SailOrder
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

def Allowed (I : Finset ι) (xs : List ι) :=
  xs.Nodup ∧ xs.toFinset ⊆ I ∧ (I \ xs.toFinset).Nonempty

omit [Fintype ι] in section
lemma rem_cons (I : Finset ι) (i : ι) (xs : List ι) :
    I \ (i::xs).toFinset=I.erase i \ xs.toFinset := by
  ext j
  simp only [Finset.mem_sdiff,mem_erase,List.mem_toFinset,List.mem_cons]
  tauto

lemma Allowed.tail (h : Allowed I (i::xs)) : Allowed (I.erase i) xs := by
  obtain ⟨hd,ht,he⟩ := h
  rw [rem_cons] at he
  refine ⟨hd.of_cons,?_,he⟩
  intro j hj
  rw [List.mem_toFinset] at hj
  exact mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hd).1 (e ▸ hj),
    ht (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hj))⟩

lemma Allowed.left (h : Allowed I (i::xs)) : (I.erase i).Nonempty := by
  obtain ⟨j,hj⟩ := h.tail.2.2
  exact ⟨j,(Finset.mem_sdiff.mp hj).1⟩

end

lemma Allowed.right (_h : Allowed I (i::xs)) : I.erase i≠Finset.univ := by
  intro e
  exact notMem_erase i I (e.symm ▸ mem_univ i)

omit [Fintype ι] [DecidableEq ι] in
lemma duration_nn (h : Decr H (i::xs)) (hp : 0≤H i) : 0≤H i-peak H xs := by
  cases xs with
  | nil => simpa [peak] using hp
  | cons j js =>
    exact sub_nonneg.mpr (h.high (List.mem_cons_of_mem _ List.mem_cons_self))

lemma run_flat (M : Grid ι) (I : Finset ι) (A : Jet ι) (H : Vec ι) (xs : List ι) :
    (run M 0 I A H xs).t=A.t ∧ (run M 0 I A H xs).v=A.v ∧
    (run M 0 I A H xs).L=A.L ∧ (run M 0 I A H xs).len=A.len+peak H xs := by
  induction xs generalizing I A with
  | nil => simp [peak]
  | cons i is ih =>
    rw [run_cons]
    obtain ⟨a,b,c,d⟩ := ih (I.erase i) (fly M 0 (I.erase i) A (H i-peak H is))
    rw [a,b,c,d]
    simp [fly,peak]
    ring

lemma run_time (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (H : Vec ι) (xs : List ι) :
    (run M δ I A H xs).t=A.t+δ*((run M δ I A H xs).len-A.len) := by
  induction xs generalizing I A with
  | nil => simp
  | cons i is ih =>
    rw [run_cons]
    have e := ih (I.erase i) (fly M δ (I.erase i) A (H i-peak H is))
    rw [e,fly_time]
    ring

end PL01.Family.Coin.Fixed.Core.Saddle
