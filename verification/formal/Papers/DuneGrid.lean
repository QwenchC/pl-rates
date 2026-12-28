import Papers.DuneSeparate
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}

open Metric
lemma shrink (n : ℕ) : ∃ f : ℝ → ℝ, (Set.range f).Finite ∧
    ∀ t : ℝ, |t|≤ n → dist (f t) t<1/(n+1:ℝ) := by
  have hc : IsCompact (Icc (-(n:ℝ)) (n:ℝ)) := isCompact_Icc
  obtain ⟨s,_,hs,h⟩ := hc.finite_cover_balls (show (0:ℝ)<1/(n+1:ℝ) by positivity)
  have e (t : ℝ) : ∃ x∈insert (0:ℝ) s, |t|≤ n → dist x t<1/(n+1:ℝ) := by
    by_cases hu : |t|≤ n
    · obtain ⟨x,hx,hd⟩ := Set.mem_iUnion₂.mp (h (abs_le.mp hu))
      exact ⟨x,Set.mem_insert_of_mem _ hx,fun _ => by rw [dist_comm]; exact hd⟩
    exact ⟨0,Set.mem_insert _ _,fun h₀ => (hu h₀).elim⟩
  choose f h₁ h₂ using e
  exact ⟨f,(hs.insert _).subset (Set.range_subset_iff.mpr h₁),h₂⟩

structure Grid where
  f : ℕ → ℝ → ℝ
  fin : ∀ n,(Set.range (f n)).Finite
  tend : ∀ t,Tendsto (fun n => f n t) atTop (𝓝 t)

lemma grids : Nonempty Grid := by
  choose f h₁ h₂ using shrink
  refine ⟨f,h₁,fun t => Metric.tendsto_nhds.mpr (fun ε he => ?_)⟩
  have hs : ∀ᶠ n : ℕ in atTop, |t|≤ n := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hs,tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
    with n hn hh
  exact (h₂ n t hn).trans hh

lemma tests (hd : 0<δ) (hε : 0≤ε) (hr : 0≤r) (h : r<V (δ/(1+δ)) ε) (g : Grid) (n : ℕ) :
    ∃ A : Desk (δ/(1+δ)) ε,∀ t x y,r<A.loss (g.f n t,g.f n x,g.f n y) := by
  let f : Trial → Trial := fun q => (g.f n q.1,g.f n q.2.1,g.f n q.2.2)
  have hs : (Set.range f).Finite := by
    refine ((g.fin n).prod ((g.fin n).prod (g.fin n))).subset ?_
    rintro _ ⟨q,rfl⟩
    exact ⟨mem_range_self _,mem_range_self _,mem_range_self _⟩
  let _ := hs.fintype
  let _ : Nonempty (Set.range f) := ⟨⟨_,mem_range_self (0,0,0)⟩⟩
  let e := Fintype.equivFin (Set.range f)
  obtain ⟨A,H⟩ := resists hd hε hr h (fun i => (e.symm i).val)
  refine ⟨A,fun t x y => ?_⟩
  simpa only [Equiv.symm_apply_apply] using H (e ⟨_,mem_range_self (t,x,y)⟩)

end PL01.Family.Coin.Noise.OracleGame
