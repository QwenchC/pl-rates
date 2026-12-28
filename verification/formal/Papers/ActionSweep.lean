import Papers.ActionTube
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β r h t s a b K U M C ε : ℝ} {x y z g d G : E}

namespace Model
variable (B : Model E p ℓ β)

variable {S W l u : ℝ → ℝ} {V : ℝ → E → ℝ}

structure Sweep (a b : ℝ) (S W l u : ℝ → ℝ) (V : ℝ → E → ℝ) (C : ℝ) : Prop where
  cs : ContinuousOn S (Icc a b)
  cw : ContinuousOn W (Icc a b)
  cl : ContinuousOn l (Icc a b)
  cu : ContinuousOn u (Icc a b)
  cv : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)
  lc : 0≤C
  ps : ∀ t∈Icc a b, 0<S t
  pw : ∀ t∈Icc a b, 0<W t
  pl : ∀ t∈Icc a b, 0<l t
  point : ∀ t∈Ioc a b, 0≤u t ∧ l t≤C*S t ∧
    (∃ v, HasDerivAt S v t ∧ v≤(u t+ℓ*l t)*S t+C*S t) ∧
    HasDerivAt W (-(p*l t+u t)*W t) t ∧ B.Ham W V t (l t) (u t)

namespace Sweep
variable {B} (P : B.Sweep a b S W l u V C)
include P

theorem reach (hab : a≤b) (hx : x∈B.D) (hm : 1≤M) (hr : ‖x‖≤S b*M)
    (ha : ∀ z∈B.D, ‖z‖≤S a*inflate b (C*(1+‖B.g0‖)+1) M a →
      r≤barrier W (B.F 0) V a z (B.F z)) :
    r≤barrier W (B.F 0) V b x (B.F x) := by
  let R := fun t => S t*inflate b (C*(1+‖B.g0‖)+1) M t
  have hc : ContinuousOn R (Icc a b) := P.cs.mul (inflate_cont _ _ _).continuousOn
  have hd : ContinuousOn (fun t => toll (l t) (u t) (R t+1)) (Icc a b) :=
    ((P.cl.add (P.cu.mul (hc.add continuousOn_const))).pow 2).div P.cl (fun _ h => (P.pl _ h).ne')
  obtain ⟨m,hw⟩ := (isCompact_Icc.image_of_continuousOn hd).bddAbove
  have H : B.Compare a b R W V m := by
    refine ⟨hc,P.cw,P.cv,P.pw,?_⟩
    intro t h
    have hh := Ioc_subset_Icc_self h
    obtain ⟨hu,hl,⟨v,hv,hs⟩,hw',he⟩ := P.point _ h
    obtain ⟨v',h1,h2⟩ := make_tube (norm_nonneg B.g0) P.lc hm h.2 (P.ps _ hh) hl hs hv
    exact ⟨l t,u t,v',P.pl _ hh,hu,hw (mem_image_of_mem _ hh),h1,h2,hw',he⟩
  have hb : ‖x‖≤R b := by simpa [R,inflate] using hr
  exact H.propagate hab hx hb ha

theorem full (hab : a≤b) (hx : x∈B.D)
    (ha : ∀ z∈B.D, 0≤barrier W (B.F 0) V a z (B.F z)) :
    V b x≤W b*(B.F x-B.F 0) := by
  have hp := P.ps b (right_mem_Icc.mpr hab)
  apply sub_nonneg.mp
  apply P.reach hab hx (le_max_left 1 (‖x‖/S b)) _ (fun z h _ => ha z h)
  exact (div_le_iff₀' hp).mp (le_max_right _ _)
end Sweep
end Model
end PL01.Family.PG.Action
