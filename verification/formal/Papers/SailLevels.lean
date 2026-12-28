import Papers.SailItinerary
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

def clip (U H : Vec ι) (x : ℝ) := ∑ i,U i*min (H i) x
def duration (U H : Vec ι) (i : ι) := √(2*clip U H (H i)/total U)

omit [DecidableEq ι] in section
lemma clip_nn (hu : ∀ i, 0<U i) (hh : ∀ i, 0≤H i) (hx : 0≤x) :
    0≤clip U H x :=
  sum_nonneg fun i _ => mul_nonneg (hu i).le (le_min (hh i) hx)

lemma clip_mono (hu : ∀ i, 0<U i) (H : Vec ι) : Monotone (clip U H) := by
  intro x y h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_min_left _ h) (hu i).le

lemma duration_mono (hu : ∀ i, 0<U i) (h : H i≤H j) : duration U H i≤duration U H j := by
  have hp : 0≤ total U := sum_nonneg fun i _ => (hu i).le
  exact sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (clip_mono hu H h) (by norm_num)) hp)

lemma Decr.duration (h : Decr H xs) (hu : ∀ i,0<U i) : Decr (Saddle.duration U H) xs :=
  List.Pairwise.imp (fun e => duration_mono hu e) h

lemma duration_pow (hu : ∀ i, 0<U i) (hh : ∀ i, 0≤H i) (i : ι) :
    duration U H i^2=2*clip U H (H i)/total U :=
  sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (clip_nn hu hh (hh i)))
    (sum_nonneg fun j _ => (hu j).le))

lemma duration_peak (hu : ∀ i, 0<U i) (hh : ∀ i, 0≤H i) (xs : List ι) :
    peak (duration U H) xs^2=2*clip U H (peak H xs)/total U := by
  cases xs with
  | nil => simp [peak,clip,hh]
  | cons i is => exact duration_pow hu hh i

lemma duration_pos (hu : ∀ i, 0<U i) (hh : ∀ i, 0≤H i) (hi : 0<H i) :
    0<duration U H i := by
  have he : 0<clip U H (H i) := sum_pos' (fun j _ => mul_nonneg (hu j).le (le_min (hh j) hi.le))
    ⟨i,mem_univ _,mul_pos (hu i) (by rwa [min_self])⟩
  have hp : 0< total U := sum_pos' (fun j _ => (hu j).le) ⟨i,mem_univ i,hu i⟩
  exact sqrt_pos.mpr (div_pos (by positivity) hp)
end

lemma clip_step (hu : ∀ i,0<U i) (hh : s≤r) (hl : ∀ i∈I,H i≤ s) (hr : ∀ i∉I,r≤H i) :
    clip U H r-clip U H s=(total U-weightI (diag U) I)*(r-s) := by
  rw [clip,clip,weightI,total,total,coef_diag hu,←sum_sub_distrib,←sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i∈I
  · rw [ite_eq_left hi,min_eq_left ((hl _ hi).trans hh),min_eq_left (hl _ hi)]
    ring
  rw [ite_eq_right hi,min_eq_right (hr _ hi),min_eq_right (hh.trans (hr _ hi))]
  ring

end PL01.Family.Coin.Fixed.Core.Saddle
