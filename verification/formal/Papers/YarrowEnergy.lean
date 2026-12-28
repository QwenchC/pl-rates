import Papers.YarrowContact
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}
local instance : NeZero Gamma.cfg.n := ⟨by decide +kernel⟩

abbrev Triple := ℝ × Point Gamma.cfg × ℝ
def energy (z : Triple) :=
  let e := z.1
  let v := z.2.1
  let q := z.2.2
  (1+e^2)^2*(q+v 2+2*(q/(1-v 0))*(v 1-(v 0)^2))/
    (e^2+(1/(1/v 1+(v 4)^2)+2*e^2*v 3))

def input (V : ℝ → Point Gamma.cfg) (e : ℝ) : Triple :=
  (e,V e,objective (ratio e))

lemma price {X : Chart} (H : X.Root) (hg : X.g=0) :
    X.decay=(1+X.a)^2*(X.Q+X.C+2*(X.Q/(1-X.x))*(X.B-X.x^2))/
      (X.a+(1/(1/X.B+X.β^2)+2*X.a*X.S)) := by
  have hu : X.qU=1-X.x := by rw [H.tilt,ite_eq_left hg]
  have hx := sub_pos.mpr (H.xB.trans H.B1)
  have hi := H.inv_gt
  have he : X.Q/(1-X.x)=1/X.inv := by rw [Chart.Q,hu];field_simp
  rw [he,H.decay_energy,H.z2,H.total,H.small,
    show X.B-X.x^2=X.y^2 by rw [H.ellipse,add_sub_cancel_left]]

lemma low_value (h : x∈Ioc (0:ℝ) Delta.mark) :
    energy (input image x)=Delta.readrate x := by
  have hp : ratio x∈partI 0 p₃ := ⟨⟨(ratio_pos h.1).le,ratio_le h.1.le h.2⟩,
    ratio_pos h.1,ratio_lt _⟩
  have hh : objective (ratio x)=(Delta.shape x).Q := by
    rw [objective,smallMatch hp,coord_ratio h.1.le]
  rw [← Delta.gross h,price (Delta.solve h).1 rfl]
  unfold energy input
  dsimp only
  rw [hh]
  rfl
lemma high_value (h : x∈Icc Delta.mark Gamma.mark) :
    energy (input Gamma.path x)=Gamma.readrate x := by
  have hx := ordered.1.trans_le h.1
  have hp : ratio x∈partI p₃ p₂ := ⟨⟨ratio_le ordered.1.le h.1,ratio_le hx.le h.2⟩,
    ratio_pos hx,ratio_lt _⟩
  have hh : objective (ratio x)=(Gamma.shape x).Q := by
    rw [objective,secondMatch hp,coord_ratio hx.le]
  rw [← Gamma.gross h,price (Gamma.solve h).1 rfl]
  unfold energy input
  dsimp only
  rw [hh];rfl

end PL01.Family.TwoQuery.Slate.Boundary
