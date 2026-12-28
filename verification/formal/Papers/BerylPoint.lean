import Papers.BerylWindow
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

namespace Window
variable {A B : ℕ → Window}
lemma exactAt.add (h : exactAt A x) (k : exactAt B y) : exactAt (fun i => (A i).add (B i)) (x+y) := by
  simp only [exactAt,Window.add]
  push_cast
  exact ⟨h.1.add k.1,h.2.add k.2⟩
lemma exactAt.sub (h : exactAt A x) (k : exactAt B y) : exactAt (fun i => (A i).sub (B i)) (x-y) := by
  simp only [exactAt,Window.sub]
  push_cast
  exact ⟨h.1.sub k.2,h.2.sub k.1⟩
lemma exactAt.bot (h : exactAt A x) (k : exactAt B y) : exactAt (fun i => (A i).bot (B i)) (min x y) := by
  simp only [exactAt,Window.bot]
  push_cast
  exact ⟨h.1.min k.1,h.2.min k.2⟩
lemma exactAt.top (h : exactAt A x) (k : exactAt B y) : exactAt (fun i => (A i).top (B i)) (max x y) := by
  simp only [exactAt,Window.top]
  push_cast
  exact ⟨h.1.max k.1,h.2.max k.2⟩
lemma exactAt.mul (h : exactAt A x) (k : exactAt B y) : exactAt (fun i => (A i).mul (B i)) (x*y) := by
  simp only [exactAt,Window.mul]
  push_cast
  constructor
  · simpa only [min_self] using (((h.1.mul k.1).min (h.1.mul k.2)).min
      ((h.2.mul k.1).min (h.2.mul k.2)))
  simpa only [max_self] using (((h.1.mul k.1).max (h.1.mul k.2)).max
    ((h.2.mul k.1).max (h.2.mul k.2)))

lemma exactAt.root (h : exactAt A x) : exactAt (fun i => (A i).root i) √x := by
  simp only [exactAt,Window.root,Rat.cast_add]
  exact ⟨approx_lim h.1,by simpa only [add_zero] using (approx_lim h.2).add step_lim⟩
end Window

end PL01.Family.Coin.Noise.Compute
