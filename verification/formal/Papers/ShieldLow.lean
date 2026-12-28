import Papers.ShieldPath
import Papers.ShieldInward
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Arena.Site
variable {f : Arena E q ε ω R} (h : f.Site Y i r)
include h

theorem near_path (hb : ⟪f.A,Y-f.A⟫ ≤ 200/ε) : f.Legal Y (f.pay Y i r) := by
  obtain ⟨d,hd⟩ := h.go
  apply f.path hd h.side h.pays
  intro u hu
  have hv := motion_rate hd h.middle.2 hu Y
  exact cap_bound f.law.ep f.room.pos f.tall hu h.ball hv
    (fun hn => f.dot_bound (h.size hb) hn hu h.middle.1 hv)

end Arena.Site

end Arc.Shield

end Coin.Trails
end PL01.Family
