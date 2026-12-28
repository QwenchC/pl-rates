import Papers.PlaneData
/-! Constraints on a finite set of samples of the necessary path.
All components perpendicular to the given data plane remain unrestricted. -/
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

lemma readout (i : ℕ) (h : ℝ) (W : E) :
    (L.wall B i h).test m (L.foot B h i+W) =
    a*(clock h i)^2/2-a*h^3*Ladder.level L.b i+
    (a*clock h i*⟪B.e,W⟫+h*L.rise i h*⟪B.f,W⟫)-m/2*‖W‖^2 := by
  have he := congrArg (fun x : E => ⟪x,W⟫) (L.normal B h i)
  simp only [inner_sub_left,real_inner_smul_left,Axes.vec,inner_add_left] at he
  rw [Site.test,wall,site_y,site_height,sub_zero,zero_add,norm_add_sq_real,
    show (site 0 0 (L.G B i h)).g=L.G B i h from rfl,inner_add_right]
  have hi := L.price B h i
  change ⟪L.G B i h,W⟫-m*⟪L.foot B h i,W⟫=_ at he
  linarith only [he,hi]

structure Sampled (B : Axes E) (n : ℕ) (ε h : ℝ) (V : ℕ → E) : Prop where
  hp : 0<h
  last : V n=B.vec (h^3*(long L.b n+ε)) (h^2*lat L.b n)
  travel : ∀ i j : ℕ, i ≤ j → j ≤ n →
    ‖(h*(j-i:ℝ)) • B.e+(V j-V i)‖ ≤ h*(j-i:ℝ)
  wall : ∀ i : ℕ, i<n → a*clock h i*⟪B.e,V i⟫+h*L.rise i h*⟪B.f,V i⟫-m/2*‖V i‖^2
    ≤ a*h^3*Ladder.level L.b i

theorem sample [CompleteSpace E] {H : Smooth E}
    (hh : 0<h) (he : Realizes H (a/(1+a)) (-m/(1-m)) (range (L.data B n ε K h))) :
    ∃ V, L.Sampled B n ε h V := by
  have ht : 0 < clock h n := by unfold clock;positivity
  have hp : L.prime B n ε K h ∈ range (L.data B n ε K h) := ⟨none,rfl⟩
  obtain ⟨X,h1,h2,h3⟩ := Flow.signed_path L.ha L.hm he hp ht.le (site_height _ _ _)
  rw [prime,site_y] at h1
  let V (i : ℕ) := X (clock h i)-L.foot B h i
  have hm (i j : ℕ) (e : i ≤ j) : clock h i ≤ clock h j :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast e) hh.le)
  refine ⟨V,hh,?_,?_,?_⟩
  · rw [show V n=X (clock h n)-L.foot B h n from rfl,h1,goal,point,foot,B.sub]
    congr 1 <;> ring
  · intro i j hji hj
    have h4 := h2 _ _ (by unfold clock;positivity) (hm i j hji) (hm _ _ hj)
    have hd : (h*(j-i:ℝ)) • B.e+(V j-V i)=X (clock h j)-X (clock h i) := by
      unfold V foot Axes.vec;module
    rw [hd,norm_sub_rev];unfold clock at h4 ⊢;linarith only [h4]
  intro i hi
  have hw : L.wall B i h ∈ range (L.data B n ε K h) := ⟨some ⟨i,hi⟩,rfl⟩
  have ht := h3 _ hw (clock h i) ⟨by unfold clock;positivity,hm _ _ hi.le⟩
  have h4 := L.readout B i h (V i)
  rw [show L.foot B h i+V i=X (clock h i) by unfold V;abel] at h4
  linarith only [ht,h4]

end Layout

end PL01.Family.Interp.PlaneTest
