import Papers.TwinSurface
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}

def firstHeight (X : Panel N) := √(2*dotV (weightsAt X.1) X.2)/Saddle.mass X.1

lemma cold_square (hn : 2≤N) (R : Device N k) :
    ∀ᶠ x in 𝓝 (typical N k),Clean k x →
      cap R (0,x)^2=2*dotV (weightsAt x.1) x.2/Saddle.mass x.1 ∧
      correction R (0,x)=firstHeight x := by
  have hc : Tendsto (fun x => ((0:ℝ),x)) (𝓝 (typical N k)) (𝓝 (atZero N k)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h := ((arrange_cda (atZero N k)).continuousAt.tendsto.comp hc)
  have hp := ((cap_strict hn R).cont.tendsto.comp hc).eventually
    (lt_mem_nhds (zero_mass hn R))
  filter_upwards [h.eventually R.path,hp] with x hx hpos c
  obtain ⟨hr,he⟩ := hx
  change Route x.1 0 (Finset.univ \ free N k) (R.row (arrange (0,x))) at hr
  have hg : (R.row (arrange (0,x))).gap=x.2 := (he c.1).trans c.2
  have hv : cap R (0,x)^2=2*dotV (weightsAt x.1) x.2/Saddle.mass x.1 := by
    have ht := hr.length_sq c.1
    rw [hg] at ht
    exact ht
  have ht : 0<cap R (0,x) := hpos
  have hm := hr.mass_pos
  have h₀ : 0≤2*dotV (weightsAt x.1) x.2 := by
    rw [←(eq_div_iff hm.ne').mp hv]
    exact mul_nonneg (sq_nonneg _) hm.le
  refine ⟨hv,?_⟩
  change Saddle.speed x.1*cap R (0,x)+0*_/_=_
  rw [zero_mul,zero_div,add_zero,Saddle.speed,firstHeight,
    ←sqrt_sq ht.le,hv,sqrt_div h₀]
  have := sqrt_pos.mpr hm
  field_simp
  rw [sq_sqrt hm.le,mul_comm]

lemma q_limit (hn : 2≤N) (R : Device N k)
    {Z : Panel N} {X Y : ℝ → Panel N} (hx : Tendsto X (𝓝[>] (0:ℝ)) (𝓝 (typical N k)))
    (hy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 Z)) 
    (hs : ∀ᶠ δ in 𝓝[>] (0:ℝ),Clean k (X δ) ∧ Clean k (Y δ))
    {D : Laboratory N →L[ℝ] ℝ} (hd : HasStrictFDerivAt (correction R) D (atZero N k)) :
    Tendsto (fun δ => (quoteAt R (δ,X δ) (Y δ) -
      linearCash N (bill0 (X δ).1) (Y δ))/δ) (𝓝[>] (0:ℝ)) (𝓝 (D (0,Z))) := by
  have ht : Tendsto (fun δ => (δ,X δ)) (𝓝[>] (0:ℝ)) (𝓝 (atZero N k)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hx
  refine surface_limit (P:=baseEnergy) (b₀:=fun δ => quoteAt R (δ,X δ) (Y δ))
    (a₀:=fun δ => linearCash N (bill0 (X δ).1) (Y δ)) hd hx hy ?_
  filter_upwards [ht.eventually (local_hold hn R),ht.eventually (small hn R),hs,
    self_mem_nhdsWithin] with δ h hv hs hp
  have hl := (hv hp hs.1).1
  exact ⟨base_d (X:=X δ) hs.1.1 hl.arc.choose_spec.reg hl.arc.choose_spec.mass_pos _, h hp hs.1 _ hs.2⟩

end PL01.Family.Coin.Fixed.Core.Star
