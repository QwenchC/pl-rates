import Papers.ActionProbe
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

namespace Model
variable (B : Model E p ℓ β)

variable {R : ℝ → ℝ}

lemma radius_guard {v : ℝ}
    (hR : HasDerivAt R v t) (hv : v < (u+ℓ*l)*R t-l*‖B.g0‖) :
    ∀ᶠ h in 𝓝[>] 0, R t+h*l*‖B.g0‖≤(1+h*(u+ℓ*l))*R (t-h) := by
  have hc := (hR.continuousAt.tendsto.comp (retreat t)).const_mul (u+ℓ*l)
  have hd := (retreat_slope hR).sub hc
  have h0 : v-(u+ℓ*l)*R t< -(l*‖B.g0‖) := by linarith
  filter_upwards [hd.eventually (gt_mem_nhds h0),right_pos] with h he hp
  change (R t-R (t-h))/h-(u+ℓ*l)*R (t-h)< -(l*‖B.g0‖) at he
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hp] at he
  linarith only [he]

lemma trial {v : ℝ} (hR : HasDerivAt R v t)
    (hv : v < (u+ℓ*l)*R t-l*‖B.g0‖)
    (hx : x∈B.D) (hr : ‖x‖≤R t) (hl : 0<l) (hu : 0≤u) :
    ∃ Z H, B.Trial x l u Z H (R t+1) ∧ ∀ᶠ h in 𝓝[>] 0, ‖Z h‖≤R (t-h) := by
  have h1 : Tendsto (fun h => h*l) (𝓝[>] 0) (𝓝 0) := by simpa using right_id.mul_const l
  have h2 : Tendsto (fun h => 1+h*(u+ℓ*l)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (right_id.mul_const (u+ℓ*l)).const_add 1
  have h3 := hR.continuousAt.tendsto.comp (retreat t)
  choose! Z H hs using fun h (hh : 0<h) (hc : h*l≤1/2) => B.go_back hx hl hu hh hc
  have hd : ∀ᶠ h in 𝓝[>] 0, B.Back l u h x (Z h) (H h) ∧ h*l≤1/2 ∧ ‖Z h‖≤R (t-h) := by
    filter_upwards [B.radius_guard hR hv,h1.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      h2.eventually (lt_mem_nhds zero_lt_one),right_pos] with h he hq hp hh
    have hb := hs h hh hq
    exact ⟨hb,hq,le_of_mul_le_mul_left
      ((hb.radius hl hh).trans ((add_le_add hr le_rfl).trans he)) hp⟩
  refine ⟨Z,H,⟨hx,hl,hu,?_⟩,hd.mono fun _ h => h.2.2⟩
  filter_upwards [hd,h3.eventually (ge_mem_nhds (show R t<R t+1 by linarith))] with h he hh
  exact ⟨he.1,he.2.1,he.2.2.trans hh⟩
end Model
end PL01.Family.PG.Action
