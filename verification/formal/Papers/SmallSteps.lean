import Papers.WallSlack
/-! Finitely many strict requirements, valid for all sufficiently small positive mesh sizes. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
open Ladder (long lat)
namespace Layout
variable (L : Layout a m) (B : Axes E)
variable (R : Repair L.b ε n j)


def pivot (ε h : ℝ) := B.vec (-L.c-h^3*ε) (-L.c)
def front (ε h t : ℝ) := (t/L.d) • L.pivot B ε h
def middle (ε h t : ℝ) := B.vec (L.u+(t-1)+ -(h^3*ε)) (-L.c+0)
def actual (h t : ℝ) :=
  if t ≤ L.d then L.front B ε h t
  else if t ≤ 1 then L.middle B ε h t else L.polygon B R h ((t-1)/h)

lemma dpos : 0 < L.d := by linarith [L.hd,L.hc]
lemma dsmall : L.d < 1 := by linarith [L.length,L.hu,L.hc]
lemma ushort : L.u < 1 := by linarith [L.length,L.hc,L.dpos]

structure Ready (h : ℝ) : Prop where
  hh : 0<h
  short : h*n ≤ 1
  thin : 2*L.c+h^3*ε ≤ L.d
  narrow : h^3*ε ≤ L.u/2
  close : |L.d-L.d0|+2*L.c+h^3*ε+2*h*n ≤ L.δ
  low : 0 ≤ a+m/2*(h^3*ε)
  high : 0 ≤ a+m+m/2*(h^3*ε)
  start : ∀ i, i<n → ⟪L.G B i h,L.pivot B ε h⟫ ≤ 0
  fast : ∀ i, i<n → ‖L.speed B R h i‖ ≤ 1 ∧ 1/2 ≤ ⟪B.e,L.speed B R h i⟫
  walls : ∀ i, i<n → i≠j → ∀ s ∈ Icc (0:ℝ) n,
      (L.wall B i h).test m (L.polygon B R h s) ≤ a*(clock h s)^2/2

lemma start_sign (i : ℕ) (ε : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ⟪L.G B i h,L.pivot B ε h⟫ ≤ 0 := by
  have hc : Continuous (fun h => ⟪L.G B i h,L.pivot B ε h⟫) := by
    unfold G gx gy pivot rise adjust Axes.vec;fun_prop
  have h0 : ⟪L.G B i 0,L.pivot B ε 0⟫ < 0 := by
    rw [G,pivot,B.dot,gx,gy];linarith only [mul_pos L.tilt L.hc]
  exact (((hc.tendsto 0).eventually (gt_mem_nhds h0)).mono (fun _ h => h.le)).filter_mono
    nhdsWithin_le_nhds

lemma ready : ∀ᶠ h in 𝓝[>] (0:ℝ), L.Ready B R h := by
  have small (f : ℝ → ℝ) (c : ℝ) (hf : Continuous f) (he : f 0<c) :
      ∀ᶠ h in 𝓝[>] (0:ℝ), f h ≤ c :=
    (((hf.tendsto _).eventually (gt_mem_nhds he)).mono fun _ h => h.le).filter_mono
      nhdsWithin_le_nhds
  have he := small (fun h => -(m/2*(h^3*ε))) a (by fun_prop) (by simpa using L.ha)
  have he' := small (fun h => -(m/2*(h^3*ε))) (a+m) (by fun_prop) (by simpa using L.pos)
  have h1 := small (fun h => h*n) 1 (by fun_prop) (by norm_num)
  have h2 := small (fun h => 2*L.c+h^3*ε) L.d (by fun_prop) (by linarith [L.hd,L.hc])
  have h3 := small (fun h => h^3*ε) (L.u/2) (by fun_prop) (by linarith [L.hu])
  have h4 := small (fun h => |L.d-L.d0|+2*L.c+h^3*ε+2*h*n) L.δ (by fun_prop) (by simpa using L.close)
  have h5 := eventually_cells n fun i _ => L.start_sign B i ε
  have h6 := eventually_cells n fun _ hi => L.speed_limit B R hi
  have h7 : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, i<n → i≠j → ∀ s ∈ Icc (0:ℝ) n,
      (L.wall B i h).test m (L.polygon B R h s) ≤ a*(clock h s)^2/2 := by
    apply eventually_cells
    intro i hi
    by_cases e : i=j
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    exact (L.polygon_wall B R hi e).mono fun _ h _ => h
  filter_upwards [self_mem_nhdsWithin,he,he',h1,h2,h3,h4,h5,h6,h7]
    with h hp hq hr i1 i2 i3 i4 i5 i6 i7
  exact ⟨hp,i1,i2,i3,i4,by linarith,by linarith,i5,i6,i7⟩

end Layout

end PL01.Family.Interp.PlaneTest
