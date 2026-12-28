import Papers.KelpChain
import Papers.KelpFirst
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def capacity (a R r d x y : ℝ) := a*(scale a R r-d*x-(x^2+y^2))
def Available (a R r d x y z q : ℝ) :=
  Affordable x y z R (capacity a R r d x y) (R^2/2-q) ∧
    ∃ J T, Second x y z r J (r^2/2-q) T ∧ d=scale a R r-x+J/a

lemma capacity_le (ha : 0<a) :
    F₀≤capacity a R r d x y ↔ 0≤ merit a R r d x y F₀ := by
  rw [capacity,merit,sub_nonneg,div_le_iff₀ ha,mul_comm a]
lemma Available.base (H : Available a R r d x y z q) (ha : 0<a)
    (hy : 0<y) (hq : Planar.cost a w+z^2=q/a) :
    ∃ T Y,Base a R r (1+d) x y z w T Y := by
  obtain ⟨⟨c,e,T,hT,hc,he⟩,J,Y,hY,hd⟩ := H
  have hs : Needs a R r d x y q c e J (r^2/2-q) :=
    ⟨(capacity_le ha).mp hc,sub_nonneg.mpr he,by simp,by rw [offset,hd];linarith⟩
  exact ⟨_,_,hs.base hT hY ha hy hq⟩
lemma Available.cover (H : Available a R r d x y z q) (ha : 0<a)
    (hy : 0<y) (hq : Planar.cost a w+z^2=q/a) : covered a R z w (1+d) := by
  obtain ⟨_,_,hb⟩ := H.base ha hy hq
  exact ⟨r,x,y,_,_,hb⟩

lemma Free.dock (F : Free x y z k V b) (ha : 0<a) (hR : R∈Icc (0:ℝ) 1)
    (hr : r∈Icc (0:ℝ) R) (hb : r≤b) (hx : x^2+y^2=x) (hd : d=scale a R r-x)
    (hm : (1-x)*bill (1/k) 1 R≤capacity a R r d x y)
    (hc : q≤r^2/2-bill z b r) (hq : Planar.cost a w+z^2=q/a) :
    Docked a R z w (1+d) := by
  have h := hc.trans (bill_grow F.height b hr.1 hr.2)
  have hj : Needs a R r d x y q ((1-x)*bill (1/k) 1 R) (bill z b R) 0 (bill z b r) :=
    ⟨(capacity_le ha).mp hm,by linarith,by linarith,by rw [offset,hd,zero_div];linarith⟩
  exact (F.landing hx).from_paths ha hr.2 hb hd
    (hj.base (F.first hR) (F.second ⟨hr.1,hb⟩) ha F.pos hq)

end PL01.Family.TwoQuery.Pattern
