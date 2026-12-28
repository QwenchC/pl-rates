import Papers.RillNear
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y z w r s u v h η θ ε δ γ α μ τ : ℝ}
  {X Y Z U T R P Q J H B L : ℝ*}

lemma trap (hx : Near X x) (hy : Near Y x) (h₁ : X≤Z) (h₂ : Z≤Y) : Near Z x := by
  rw [Near,Hyperreal.tendsto_iff_forall] at hx hy ⊢
  exact ⟨fun s hs => (hx.1 s hs).trans h₁,fun s hs => h₂.trans (hy.2 s hs)⟩

lemma tiny (h : |X|≤Y) (he : Near Y 0) : Near X 0 :=
  trap (by simpa only [neg_zero] using he.neg) he (abs_le.mp h).1 (abs_le.mp h).2

lemma interval (h : (x:ℝ*)≤X) (k : X≤(y:ℝ*)) : Lim X := by
  obtain ⟨f,rfl⟩ := ofSeq_surjective X
  have h₁ : ∀ᶠ i in net,x≤f i := ofSeq_le_ofSeq.mp h
  have h₂ : ∀ᶠ i in net,f i≤y := ofSeq_le_ofSeq.mp k
  have hm : (↑((hyperfilter ℕ).map f) : Filter ℝ) ≤ 𝓟 (Icc x y) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr (h₁.and h₂)
  obtain ⟨r,_,he⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
  rw [Ultrafilter.coe_map] at he
  exact ⟨r,he⟩

namespace Lim
lemma near (h : Lim X) : Near X (st X) := by
  obtain ⟨r,hr⟩ := h
  rwa [hr.val]
lemma bounds (h : Lim X) : ∃ x y : ℝ,(x:ℝ*)≤X ∧ X≤(y:ℝ*) := by
  obtain ⟨r,h⟩ := h
  rw [Near,Hyperreal.tendsto_iff_forall] at h
  exact ⟨r-1,r+1,h.1 _ (by linarith),h.2 _ (by linarith)⟩
lemma between (h : Lim X) (k : Lim Y) (l : X≤Z) (r : Z≤Y) : Lim Z := by
  obtain ⟨x,_,hx,_⟩ := h.bounds
  obtain ⟨_,y,_,hy⟩ := k.bounds
  exact interval (hx.trans l) (r.trans hy)

lemma add (h : Lim X) (k : Lim Y) : Lim (X+Y) := (h.near.add k.near).lim
lemma sub (h : Lim X) (k : Lim Y) : Lim (X-Y) := (h.near.sub k.near).lim
lemma mul (h : Lim X) (k : Lim Y) : Lim (X*Y) := (h.near.mul k.near).lim
lemma neg (h : Lim X) : Lim (-X) := h.near.neg.lim
lemma abs (h : Lim X) : Lim |X| := h.near.abs.lim
lemma pow (h : Lim X) (n : ℕ) : Lim (X^n) := (h.near.pow _).lim
lemma of_abs (h : Lim X) (k : |Y|≤X) : Lim Y :=
  h.neg.between h (abs_le.mp k).1 (abs_le.mp k).2
lemma of_nn (h : Lim X) (hl : 0≤Y) (hu : Y≤X) : Lim Y := zero.lim.between h hl hu
lemma of_sq (h : Lim X) (k : Y^2≤X) : Lim Y :=
  ((h.add one.lim).of_abs (by nlinarith only [k,sq_abs Y,sq_nonneg (|Y|-1/2)]))
lemma small (h : Lim X) (he : Near Y 0) : Near (Y*X) 0 := by simpa only [zero_mul] using he.mul h.near
lemma small' (h : Lim X) (he : Near Y 0) : Near (X*Y) 0 := by simpa only [mul_zero] using h.near.mul he
end Lim

end PL01.Family.Coin.Noise.OracleGame.Micro
