import Papers.JetList
/-! On a moving interval, charge can occur only at one of the listed walls. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)
variable {A B : E × ℝ}
open scoped Classical
variable {Λ : Finset (E × ℝ)}

structure Moving (a b : ℝ) : Prop where
  balance : H.Balanced
  lo : 0 ≤ a
  hi : b ≤ H.S
  ord : a ≤ b
  move : ∀ s ∈ Ioo a b, 0 < H.W s
structure Stage (a b : ℝ) (Λ : Finset (E × ℝ)) : Prop extends H.Moving a b where
  good : ∀ A ∈ Λ, H.valid A
  covers : ∀ᵐ s : ℝ, s ∈ Ioo a b → 0 < H.σ s → H.center s ∈ Λ

def Holds (A : E × ℝ) (a b : ℝ) := ∀ᵐ s : ℝ, s ∈ Ioo a b →
    0 < H.σ s ∧ (H.center s).1=A.1 ∧ H.D (H.center s)=H.D A

lemma Moving.part {H : Trace P δ} (g : H.Moving a b)
    (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) : H.Moving u v :=
  ⟨g.balance,g.lo.trans hu,hv.trans g.hi,huv,fun _ h => g.move _ (Ioo_subset_Ioo hu hv h)⟩
lemma Moving.inside {H : Trace P δ} (g : H.Moving a b) : Icc a b ⊆ H.I :=
  Icc_subset_Icc g.lo g.hi
lemma Moving.open_in {H : Trace P δ} (g : H.Moving a b) : Ioo a b ⊆ H.J :=
  Ioo_subset_Ioo g.lo g.hi
lemma Moving.order {H : Trace P δ} (g : H.Moving a b) : H.τ a ≤ H.τ b :=
  H.increasing (g.inside (left_mem_Icc.mpr g.ord)) (g.inside (right_mem_Icc.mpr g.ord)) g.ord

lemma begin_move [FiniteDimensional ℝ E] (h : H.Balanced) :
    ∃ a ∈ H.I, ∃ Λ ⊆ P.faces, H.Stage a H.S Λ ∧
      ∀ t ∈ Icc (0:ℝ) (H.τ a), Along P.x (H.X t) (H.Y a) := by
  obtain ⟨a,ha,hz,hm⟩ := H.initial h
  refine ⟨a,ha,P.faces.filter H.valid,Finset.filter_subset _ _,?_,fun _ => H.segment h ha hz⟩
  refine ⟨⟨h,ha.1,le_rfl,ha.2,hm⟩,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  filter_upwards [H.jets] with s hs ht hp
  have hh := hs ⟨ha.1.trans_lt ht.1,ht.2⟩
  exact Finset.mem_filter.mpr ⟨hh.in_list h (hm _ ht) hp,hh.clears hp⟩

lemma Jet.Zzero {H : Trace P δ} (J : H.Jet s) (h : H.Balanced)
    (hw : 0 < H.W s) (hp : 0 < H.σ s) : H.Z (H.center s).1 s=0 := by
  change ⟪H.base s,H.U s⟫-_=0
  rw [H.vel hw,real_inner_smul_right,J.aligned h hw hp];ring

namespace Stage
variable {H : Trace P δ} (G : H.Stage a b Λ)
include G
lemma drop [FiniteDimensional ℝ E] (A : E × ℝ)
    (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) (ho : ∀ s ∈ Ioo u v, H.Z A.1 s ≠ 0) :
    H.Stage u v (Λ.erase A) := by
  refine ⟨G.toMoving.part hu hv huv,
    fun _ hm => G.good _ (Finset.mem_of_mem_erase hm),?_⟩
  filter_upwards [G.covers,H.jets] with s he hj hs hp
  have hs' := Ioo_subset_Ioo hu hv hs
  refine Finset.mem_erase.mpr ⟨?_,he hs' hp⟩
  intro hh
  have hh' := (hj (G.toMoving.open_in hs')).Zzero G.balance (G.move s hs') hp
  rw [hh] at hh';exact ho s hs hh'

end Stage

end Trace

end PL01.Family.Interp.Billiard
