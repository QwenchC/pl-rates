import Papers.ActionRadius
import Papers.ActionHamilton
/-! IV §7. A barrier argument in the closed epigraph replaces integration
of an infinite-dimensional controlled path. No compactness of balls is used. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

namespace Model
variable (B : Model E p ℓ β)

variable {V : ℝ → E → ℝ} {R W : ℝ → ℝ}
structure Compare (a b : ℝ) (R W : ℝ → ℝ) (V : ℝ → E → ℝ) (C : ℝ) : Prop where
  cr : ContinuousOn R (Icc a b)
  cw : ContinuousOn W (Icc a b)
  cv : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)
  pos : ∀ t∈Icc a b, 0<W t
  localData : ∀ t∈Ioc a b, ∃ l u v : ℝ, 0<l ∧ 0≤u ∧ toll l u (R t+1)≤C ∧
    HasDerivAt R v t ∧ v<(u+ℓ*l)*R t-l*‖B.g0‖ ∧
    HasDerivAt W (-(p*l+u)*W t) t ∧ B.Ham W V t l u

namespace Compare
variable {B} (P : B.Compare a b R W V C)
include P

lemma earlier (he : 0<ε) (ht : t∈Ioc a b) (hx : x∈B.D) (hr : ‖x‖≤R t) :
    ∃ s∈Ico a t, ∃ z∈B.D, ‖z‖≤R s ∧ B.F z+‖z-x‖≤B.F x+max C 0*(t-s) ∧
      barrier W (B.F 0) V s z (B.F z) ≤ barrier W (B.F 0) V t x (B.F x)+ε*(t-s) := by
  obtain ⟨l,u,v,hl,hu,hb,hR,hv,hd,hV⟩ := P.localData _ ht
  obtain ⟨Z,H,T,hm⟩ := B.trial hR hv hx hr hl hu
  have h1 := T.compare (P.pos t (Ioc_subset_Icc_self ht)) hd hV he
  obtain ⟨h,hq,hp,hz,ho,hS,htl⟩ := (right_pos.and
    ((right_id.eventually (ge_mem_nhds (sub_pos.mpr ht.1))).and
      (hm.and (T.back.and (T.close.and h1))))).exists
  refine ⟨t-h,⟨by linarith,sub_lt_self _ hq⟩,Z h,ho.1.dom,hz,?_,?_⟩
  · rw [sub_sub_cancel]
    exact hS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (hb.trans (le_max_left _ _)) hq.le))
  rwa [sub_sub_cancel]

theorem propagate (hab : a≤b) (hx : x∈B.D) (hr : ‖x‖≤R b)
    (ha : ∀ z∈B.D, ‖z‖≤R a → M≤barrier W (B.F 0) V a z (B.F z)) :
    M≤barrier W (B.F 0) V b x (B.F x) := by
  let m := barrier W (B.F 0) V b x (B.F x)
  have he (ε : ℝ) (hε : 0<ε) : M ≤ m+ε*(b-a) := by
    have hn : (tube B.D B.F a b R W (B.F 0) V m ε).Nonempty :=
      ⟨(b,x,B.F x),⟨⟨right_mem_Icc.mpr hab,hx,le_rfl⟩,hr⟩,by simp [m]⟩
    obtain ⟨z,hz,hv,h⟩ := descend (tube_closed B.closed P.cr P.cw P.cv)
      B.nn P.pos (le_max_right _ _) hn (fun _ ht _ hx hr => P.earlier hε ht hx hr)
    exact (ha z hz hv).trans h
  have hlim : Tendsto (fun ε => m+ε*(b-a)) (𝓝[>] 0) (𝓝 m) := by
    simpa using (right_id.mul_const (b-a)).const_add m
  exact ge_of_tendsto hlim (right_pos.mono he)
end Compare
end Model
end PL01.Family.PG.Action
