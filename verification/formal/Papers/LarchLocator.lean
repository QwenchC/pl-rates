import Papers.LarchArc
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Direct.Decimal
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Bounds
variable {κ : Param} {p ℓ e h z v x y r l u w : ℝ}

namespace Roots
def Ten (x z : ℝ) := |x-z|<1/(2*10^10)
def Boxed (p ℓ e step rate : ℝ) := ∃ h,Best p ℓ e h ∧ Ten h step ∧
    Ten (factorSq p ℓ h e) rate

lemma pass {a b : ℝ} (hx : x∈Ioo a b) (hl : z-1/(2*10^10)≤a) (hu : b≤z+1/(2*10^10)) :
    Ten x z := by
  rw [Ten,abs_lt]
  constructor <;> linarith only [hl,hu,hx.1,hx.2]

variable (H : Interior p ℓ) (he : 0≤e) (hu : e<1)
include he hu
lemma optimum {s q₀ : ℝ} (hl : 0<l) (hj : l≤u)
    (ha : e<alignedCos H e l) (hb : alignedCos H e u<e)
    (hd : ∀ z∈Icc l u,Ten (stepAt (param H) z (terminal H e z)) s ∧
      Ten (Family.ratio (param H) z (terminal H e z)^2) q₀) :
    Boxed p ℓ e s q₀ := by
  obtain ⟨z,hz,hf⟩ := intermediate_value_Icc' hj
    ((continuous_alignment H he hu).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hl.le)))
    (show e∈Icc _ _ from ⟨hb.le,ha.le⟩)
  have hp := hl.trans_le hz.1
  obtain ⟨ht,hq⟩ := best_step H he hu hp hf
  refine ⟨_,ht,?_⟩
  rw [hq,← (values H he hu hp.le).2.2.1]
  exact hd z hz

lemma fixed {q₀ : ℝ} (hl : 0<l) (hj : l≤u)
    (ha : steps H e l<h) (hb : h< steps H e u)
    (hd : ∀ z∈Icc l u,Ten (Family.ratio (param H) z (terminal H e z)^2) q₀) :
    Ten (factorSq p ℓ h e) q₀ := by
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc hj
    ((steps_continuous H he hu).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hl.le)))
    (show h∈Icc _ _ from ⟨ha.le,hb.le⟩)
  rw [← sq_amplitude H.valid he,(values H he hu (hl.trans_le hz.1).le).2.2.2]
  exact hd z hz
end Roots

end PL01.Family.Relative.Direct.Decimal
