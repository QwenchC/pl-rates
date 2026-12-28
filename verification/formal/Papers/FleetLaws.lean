import Papers.FleetClip
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {K : Couple N (N/2)}

lemma silent_allowed (B : Slot N) (η : ℝ) (p : Ix N) : allowed p (silent B η p) :=
  fun _ h => ite_eq_right h
lemma silent_vanish (hn : 0<N) (hη : 0<η) (he : Z p=silent B η p) (hq : q<p) :
    build B η Z p q=0 := by
  have h₁ := forceWt_pos hn hη p
  have h₂ := coeff_pos q
  rw [build_entry hq,he,silent,ite_eq_left hq]
  field_simp
  ring

lemma silent_event (K : Couple N (N/2)) (η : ℝ) (hr : 0<r) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ p : Ix N, ‖silent (K.block δ) η p‖≤r := by
  rw [eventually_all]
  intro p
  have h : ContDiffAt ℝ ω (fun δ => silent (K.block δ) η p) 0 := by
    change ContDiffAt ℝ ω (fun t j =>
      if j<p then K.mat t p j*coeff N j/forceWt η p else 0) 0
    have ht := K.mat_cda
    fun_prop
  have e : silent (K.block 0) η p=0 := by
    funext j
    rw [K.initial_eq,silent,matrix_initial]
    split
    next hj => simp [seed,Saddle.diag,hj.ne']
    rfl
  have he : ‖silent (K.block 0) η p‖<r := by rwa [e,norm_zero]
  exact (h.continuousAt.norm.eventually (gt_mem_nhds he)).mono fun _ h => h.le

structure Legal (B : Slot N) (δ η : ℝ) (Z : Mat N) : Prop where
  tri : triangular Z
  defPos : Positive (build B η Z)
  diag : ∀ p q, build B η Z p q≤build B η Z p p
  price : ∀ i<N,priceRow B δ η Z i

structure Laws (B : Slot N) (δ η r : ℝ) : Prop where
  count : 2≤N
  scale : 0<δ
  norm : 0<η
  radius : 0<r
  cost : ∀ i,0<rateAt B i
  ht : ∀ i≤N,0<heightAt B δ i
  rows : ∀ Z, triangular Z → ‖Z‖≤r → Legal B δ η Z
  small : ∀ Z, triangular Z → ‖Z‖=r → Saddle.mass (build B η Z)≤1/2
  clip : ∀ p,∀ U∈face p r,resist B η p U≤0
  quiet : ∀ p,‖silent B η p‖≤r
  last : ∀ q : Ix N,q<Fin.last N → matrix B (Fin.last N) q=0
  goal : meanLoss (table B) (matrix B)=earn B

lemma positive_heights (K : Couple N (N/2)) :
    ∀ᶠ δ in 𝓝 (0:ℝ),∀ i≤N,0<heightAt (K.block δ) δ i := by
  have h : ∀ᶠ δ in 𝓝 (0:ℝ),∀ i : Ix N, 0<heightAt (K.block δ) δ i.val :=
    eventually_all.mpr fun i => energy_near K.toGerm i.val
  exact h.mono fun _ he i hi => he ⟨i,by omega⟩

end PL01.Family.Coin.Fixed.Core.Star
