import Papers.LoomContinuity
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

abbrev RunSpace (N : ℕ) := (ℝ × ℝ) × Mat N

def excessQ (K : Germ N k) (p : Ix N) (η δ t ε : ℝ) (Z : Mat N) :=
  debtQ k δ (K.block δ) (K.row δ) (adjust p η Z) (wind p η Z) t ε

def perturbed (K : Germ N k) (p : Ix N) (η : ℝ) (x : RunSpace N) :=
  reply k (K.block x.1.1) (adjust p η x.2) (wind p η x.2) x.1.2

lemma perturb_limit (K : Germ N k) (p : Ix N) (η : ℝ) (Z : Mat N) :
    Tendsto (fun x : RunSpace N => (x.1.1,perturbed K p η x))
      (𝓝 ((0,0),Z)) (𝓝 (atZero N k)) := by
  have hd : ContDiffAt ℝ ω (fun x : RunSpace N => x.1.1) ((0,0),Z) := by fun_prop
  obtain ⟨h,l⟩ := block_cont K hd rfl
  have e : ContDiffAt ℝ ω (fun x => perturbed K p η x) ((0,0),Z) :=
    reply_cda h (adjust_cda p η contDiffAt_snd) (wind_cda p η contDiffAt_snd)
      (by fun_prop) l k
  have t := (hd.prodMk e).continuousAt.tendsto
  have hz : ((0:ℝ),perturbed K p η ((0,0),Z))=atZero N k := by
    simp [perturbed,reply,K.initial_eq,atZero,typical,origin,panel]
  exact hz ▸ t

lemma at_zero (K : Germ N k) (p : Ix N) (hη : 0<η) (Z : Mat N) :
    excessQ K p η 0 0 0 Z=basisCost p η Z := by
  rw [excessQ,K.initial_eq,debt_ref (by have := K.hn;omega) _ hη]

abbrev Parameters (N : ℕ) := (ℝ × ℝ × ℝ) × Mat N

lemma vary_cost (K : Germ N k) (p : Ix N) (η : ℝ) (Z : Mat N) :
    ContinuousAt (fun z : Parameters N =>
      excessQ K p η z.1.2.1 z.1.2.2 z.1.1 z.2) ((0,0,0),Z) := by
  exact debt_cont (E:=Parameters N) (x₀:=((0,0,0),Z))
    (V:=fun z => adjust p η z.2) (O:=fun z => wind p η z.2)
    (X:=fun x => x.1.2.2) (Y:=fun x => x.1.2.1) (ε:=fun x => x.1.1) K
    (adjust_cda p η contDiffAt_snd) (wind_cda p η contDiffAt_snd) (by fun_prop)
    (by fun_prop) rfl (by fun_prop)

lemma extract_price (f : Parameters N → ℝ) (p : Ix N)
    (hc : ∀ Z : Mat N,ContinuousAt f ((0,0,0),Z))
    (h : ∀ Z∈globe N,f ((0,0,0),Z)< -b*units Z p) :
    ∃ ε>0, ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),∀ Z∈globe N, f ((ε,x),Z)≤ -b*units Z p-ε := by
  have hu : ∀ᶠ w : ℝ × (ℝ × ℝ) in 𝓝 (0,0,0),∀ Z∈globe N,
      f (w,Z)≤ -b*units Z p-w.1 := by
    apply uniform (compact_globe _)
    intro Z hZ
    have hd : ContinuousAt (fun z : Parameters N => -b*units z.2 p-z.1.1) ((0,0,0),Z) :=
      (continuousAt_const.mul ((units_cont p).comp continuous_snd).continuousAt).sub (by fun_prop)
    have e : f ((0,0,0),Z)< -b*units Z p-(0:ℝ) := by rw [sub_zero];exact h Z hZ
    exact ((hc Z).eventually_lt hd e).mono fun _ hx => hx.le
  rw [nhds_prod_eq] at hu
  obtain ⟨U,hU,V,hV,hv⟩ := Filter.mem_prod_iff.mp hu
  obtain ⟨ε,hε,hp⟩ := ((Eventually.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))) hU).and
    self_mem_nhdsWithin).exists
  exact ⟨ε,hp,mem_of_superset hV fun z hz => hv (show (ε,z)∈U ×ˢ V from ⟨hε,hz⟩)⟩

lemma delta_cost (K : Germ N k) (p : Ix N) (hη : 0<η)
    (h : ∀ Z∈globe N,basisCost p η Z< -b*units Z p) :
    ∃ ε>0, ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),∀ Z∈globe N,
      excessQ K p η x.1 x.2 ε Z≤ -b*units Z p-ε := by
  exact extract_price (fun z => excessQ K p η z.1.2.1 z.1.2.2 z.1.1 z.2) p (vary_cost K p η)
    (fun Z hZ => (at_zero K p hη Z).trans_lt (h Z hZ))

end PL01.Family.Coin.Fixed.Core.Star
