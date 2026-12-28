import Papers.LarchGeneralBest
import Papers.LarchGeneralFixed
import Papers.LarchConvexBest
import Papers.LarchConvexFixed
import Family.WEnd
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Direct.Decimal
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Bounds
variable {κ : Param} {p ℓ e h z v x y r l u w : ℝ}

def TableRow (ℓ h q₀ r : ℝ) : Prop :=
  Roots.Boxed (1/2) ℓ (1/10) h q₀ ∧
    Roots.Ten (factorSq (1/2) ℓ (4/3) (1/10)) r

lemma strong : TableRow (1/2) 1.2903225806 0.1758584807 0.2177777778 := by
  have h : Valid (1/2) (1/2) := by constructor <;> norm_num
  have hn : ¬Interior (1/2) (1/2) := fun ht => lt_irrefl _ ht.hl'
  have ht := edge_best h hn (by norm_num : (0:ℝ)≤1/10) (by norm_num)
  refine ⟨⟨_,ht,?_,?_⟩,?_⟩
  · norm_num [scStep,Roots.Ten]
  · rw [strong_all h hn ht.1.le (by norm_num) (by norm_num)]
    norm_num [scStep,bench,Relative.left,Relative.right,Roots.Ten,max_def]
  rw [strong_all h hn (by norm_num) (by norm_num) (by norm_num)]
  norm_num [bench,Relative.left,Relative.right,Roots.Ten,max_def]

theorem printed_table :
    TableRow (-1) 1.2735893421 0.2431633311 0.2476454088 ∧
    TableRow 0 1.3053692938 0.2246180511 0.2268690762 ∧
    TableRow (1/2) 1.2903225806 0.1758584807 0.2177777778 :=
  ⟨⟨GeneralBest.digits,GeneralFixed.digits⟩,
   ⟨ConvexBest.digits,ConvexFixed.digits⟩,strong⟩

theorem TableRow.actual {h₀ q₀ r : ℝ} (ht : TableRow ℓ h₀ q₀ r)
    (H : Valid (1/2) ℓ) (hh : Best (1/2) ℓ (1/10) h) :
    Roots.Ten h h₀ ∧ Roots.Ten (factorSq (1/2) ℓ h (1/10)) q₀ ∧
      Roots.Ten (factorSq (1/2) ℓ (4/3) (1/10)) r := by
  obtain ⟨⟨z,hz,ha,hq⟩,hr⟩ := ht
  rw [(unique_best H (by norm_num : (0:ℝ)≤1/10) (by norm_num)).unique hh hz]
  exact ⟨ha,hq,hr⟩

end PL01.Family.Relative.Direct.Decimal
