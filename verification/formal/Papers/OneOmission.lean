import Papers.KnotPrices
/-! One common strictly positive increase of the terminal horizontal coordinate. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}

lemma eventually_cells {α : Type*} {l : Filter α} {P : α → ℕ → Prop}
    (n : ℕ) (h : ∀ i, i<n → ∀ᶠ x in l, P x i) : ∀ᶠ x in l, ∀ i, i<n → P x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih (fun i hi => h i (by omega)),h n (by omega)] with x hl hh i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact hh
    exact hl i e

structure Repair (b ε : ℝ) (n j : ℕ) where
  F : ℕ → ℝ
  G : ℕ → ℝ
  hn : 0<n
  he : 0<ε
  startX : F 0= -ε
  startY : G 0=0
  endX : F n=Ladder.long b n+ε
  endY : G n=Ladder.lat b n
  move : ∀ i, i<n → 2*(F (i+1)-F i)+(G (i+1)-G i)^2 < 0
  wall : ∀ i, i<n → i≠j → F i+2*b*i*G i < Ladder.level b i

namespace Ladder

def newX (b ε : ℝ) (n j i : ℕ) := long b i + ε*p b n j i
def newY (b ε : ℝ) (n j i : ℕ) := lat b i + ε*q b n j i

lemma speed_adj (hb : 0<b) (hi : i<n) (j : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 2*(newX b ε n j (i+1)-newX b ε n j i)+
      (newY b ε n j (i+1)-newY b ε n j i)^2 < 0 := by
  let w := q b n j (i+1)-q b n j i
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*w^2<2 :=
    (((continuous_id.mul continuous_const : Continuous (fun x : ℝ => x*w^2)).tendsto 0).eventually
      (gt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h,self_mem_nhdsWithin] with ε he hp
  have hh := mul_neg_of_pos_of_neg (show 0<ε from hp) (sub_neg.mpr he)
  have h1 := long_next b i
  have h2 := lat_next b i
  have h3 := difference hb hi j
  have hx : newX b ε n j (i+1)-newX b ε n j i= -(b*i)^2/2+ε*(-1-b*i*w) := by
    unfold newX w;linear_combination h1+ε*h3
  have hy : newY b ε n j (i+1)-newY b ε n j i=b*i+ε*w := by
    unfold newY w;linear_combination h2
  rw [hx,hy]
  linarith only [hh]

theorem repair (hb : 0<b) (n : ℕ) :
    ∃ ε, 0<ε ∧ ∀ j, j<n → 0<j → Nonempty (Repair b ε n j) := by
  have hw := eventually_cells n (fun j _ => eventually_cells n (fun i hi => speed_adj hb hi j))
  obtain ⟨ε,he,hs⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε from self_mem_nhdsWithin).and hw).exists
  refine ⟨ε,he,fun j hj hj' => ⟨⟨newX b ε n j,newY b ε n j,hj'.trans hj,he,?_,?_,?_,?_,
    hs j hj,?_⟩⟩⟩
  · simp [newX,(start b (hj'.trans hj) hj').1,long]
  · simp [newY,(start b (hj'.trans hj) hj').2,lat]
  · simp [newX,(finish b hj).1]
  · simp [newY,(finish b hj).2]
  intro i hi hx
  have h := room hb hi hx
  unfold newX newY level
  linarith only [mul_lt_mul_of_pos_left (h.trans_lt (show -(i+1:ℝ)<0 by have := Nat.cast_nonneg (α:=ℝ) i;linarith)) he]

end Ladder

end PL01.Family.Interp.PlaneTest
