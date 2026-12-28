import Papers.SailShift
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

omit [Fintype ι] [DecidableEq ι] in
lemma peak_nn (hh : ∀ i,0≤H i) (xs : List ι) : 0≤peak H xs := by
  cases xs with
  | nil => exact le_rfl
  | cons i _ => exact hh i

omit [Fintype ι] [DecidableEq ι] in
lemma Decr.le_peak (d : Decr H xs) (hi : i∈xs) : H i≤peak H xs := by
  cases xs with
  | nil => simp at hi
  | cons => exact d.high hi

lemma solve_row (hu : ∀ i,0<U i) (hh : ∀ i,0≤H i) (d : Decr H xs)
    (ok : Allowed I xs) (hz : ∀ j∈I \ xs.toFinset,H j=0) (hr : ∀ i∉I,peak H xs≤H i)
    (ht : A.t=speed (diag U)) (hv : A.v=(launch (diag U)).v)
    (hb : balanceAt H A (peak (duration U H) xs) (peak H xs)) :
    (run (diag U) 0 I A (duration U H) xs).gap=H := by
  induction xs generalizing I A with
  | nil =>
    funext i
    simpa [peak,min_eq_right (hh i)] using hb i
  | cons i is ih =>
    rw [run_cons]
    have ht' : peak H is≤H i := sub_nonneg.mp (duration_nn d (hh i))
    have hu' : ∀ j∈I.erase i,H j≤peak H is := by
      intro j hj
      by_cases hj' : j∈is
      · exact d.tail.le_peak hj'
      rw [hz j (by rw [rem_cons];exact Finset.mem_sdiff.mpr ⟨hj,by simpa using hj'⟩)]
      exact peak_nn hh _
    have hl' : ∀ j∉I.erase i,H i≤H j := by
      intro j hj
      rcases eq_or_ne j i with he|he
      · exact le_of_eq (congrArg H he.symm)
      exact hr j fun h => hj (mem_erase.mpr ⟨he,h⟩)
    have h₁ : 0<denom (diag U) (I.erase i) A.t := by
      rw [ht];exact (diag_axis hu ok.left ok.right).dn
    have hg := forward_balance hu hh hu' hl' ht' (notMem_erase i I) ht hv h₁ hb
    refine ih d.tail ok.tail (by rwa [rem_cons] at hz) (fun j hj => ht'.trans (hl' j hj)) ?_ ?_ hg
    · simp only [fly_t,rot_flat,ht]
    funext j
    simp only [fly_v,rot_flat,hv]

theorem triangular (hu : ∀ i,0<U i) (hh : ∀ i,0≤H i) (d : Decr H xs)
    (ok : Allowed Finset.univ xs) (hz : ∀ j∉xs,H j=0) :
    (run (diag U) 0 Finset.univ (launch (diag U)) (duration U H) xs).gap=H := by
  refine solve_row hu hh d ok (fun j hj => hz _ (by
    simpa using (Finset.mem_sdiff.mp hj).2)) (fun i hi => (hi (mem_univ i)).elim) rfl rfl ?_
  intro i
  have h : H i≤peak H xs := by
    by_cases he : i∈xs
    · exact d.le_peak he
    rw [hz _ he]
    exact peak_nn hh _
  simp [launch,min_eq_left h]

end PL01.Family.Coin.Fixed.Core.Saddle
