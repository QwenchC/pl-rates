import Papers.RoofAdvance
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

lemma tail_le {f : ℝ → ℝ} (hf : ContinuousAt f 0) (ha : f 0<a) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), f ν ≤ a :=
  ((hf.continuousWithinAt (s:=Ioi 0)).tendsto.eventually (gt_mem_nhds ha)).mono fun _ h => h.le

lemma height_room (hy : 0<y) (hr : r<threshold κ y) (R : ℝ) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), 0<ν ∧ ν≤1/2 ∧ 2*ν*R ≤ y ∧
      r ≤ threshold κ y-y*(2*ν*R) := by
  filter_upwards [self_mem_nhdsWithin,tail_le (f:=fun ν => ν) (a:=1/2)
    (by fun_prop) (by norm_num),tail_le (f:=fun ν => 2*ν*R) (a:=y) (by fun_prop)
    (by simpa using hy),tail_le (f:=fun ν => r+y*(2*ν*R)) (a:=threshold κ y) (by fun_prop)
    (by simpa using hr)] with ν hn ha hb hc
  exact ⟨hn,ha,hb,by linarith only [hc]⟩

lemma same_room (hr : (req κ y)^2 < 2*κ*q) (R : ℝ) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), (req κ y+ν*R)^2 ≤ 2*κ*q :=
  tail_le (f:=fun ν => (req κ y+ν*R)^2) (by fun_prop) (by simpa using hr)

lemma end_room (hr : r < floorVal κ y) (R : ℝ) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), 0<ν ∧ r ≤ floorVal κ y-y*ν*(R+2) := by
  filter_upwards [self_mem_nhdsWithin,tail_le (f:=fun ν => r+y*ν*(R+2)) (a:=floorVal κ y)
    (by fun_prop) (by simpa using hr)] with ν h hn
  exact ⟨h,by linarith only [hn]⟩

end PL01.Family.Oracle.Ill.Roof
