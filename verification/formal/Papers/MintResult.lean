import Papers.MintFigures
import Papers.MintBank067
import Papers.MintBank094
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

lemma restrict (F : Short R) : M*R.x*mass-debt≤R.fee := by
  have h := Game067.charge (marketR F)
  norm_num [Ticket.due,Game067.price,marketR,Q,D] at h
  rw [mass,debt]
  linarith only [h]

lemma cash (F : Short R) : R.val≤rayTop := by
  have he : m*R.u+(n-M*mass)*R.x≤√(m^2+(n-M*mass)^2) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    linear_combination (m^2+(n-M*mass)^2)*F.disk+sq_nonneg (m*R.x-(n-M*mass)*R.u)
  rw [Ray.val,rayTop]
  linarith only [restrict F,he]

theorem upper_slope : slope<2902763986591/100000000000 := by
  refine lt_of_le_of_lt (csSup_le (show rates.Nonempty from ⟨_,_,short_sample,rfl⟩) ?_) high
  rintro _ ⟨R,h,rfl⟩
  exact cash h

lemma cutoff (F : Best c A) (hc : 0≤c) : c*coeffT≤balanceT := by
  have h := Game094.charge (marketI F hc)
  norm_num [Ticket.due,Game094.price,marketI,Q,D] at h
  unfold coeffT balanceT
  linarith only [h]

theorem upper_threshold : threshold<164286763941/10000000000 := by
  obtain ⟨A,h⟩ := optimal_plan end_mem.1 end_mem.2
  exact lt_of_le_of_lt ((le_div_iff₀ cap.1).mpr (cutoff h end_mem.1)) cap.2

theorem tight_initial :
    164286686389/10000000000 < threshold ∧ threshold < 164286763941/10000000000 :=
  ⟨Stamp.C094.lower_threshold,upper_threshold⟩

theorem tight_slope :
    2902763561/100000000 < slope ∧ slope < 2902763987/100000000 :=
  ⟨lt_trans (by norm_num) Stamp.C067.lower_slope,upper_slope.trans (by norm_num)⟩

theorem tight_critical :
    95511823049/100000000000 < 2*m/slope ∧ 2*m/slope < 95511837037/100000000000 := by
  have hp : 0< slope := lt_trans (by norm_num) Stamp.C067.lower_slope
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · linarith only [mbox.1,upper_slope]
  linarith only [mbox.2,Stamp.C067.lower_slope]

end PL01.Family.Coin.Noise.Price
