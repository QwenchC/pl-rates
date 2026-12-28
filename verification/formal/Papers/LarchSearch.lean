import Papers.LarchResult
import Papers.SearchFinal
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Direct.Decimal
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Bounds
variable {κ : Param} {p ℓ e h z v x y r l u w : ℝ}

open PL01.Family.Relative.Search
open PL01.Family.Relative.ScalePath

/-- The expression in V §6 evaluated at the original parameters and optimal arc. -/
def xi (H : Interior p ℓ) (e h z : ℝ) :=
  let q := amplitude p ℓ h e-h*e
  let c := q*sin (arccos e)/(h-1+e*q)
  let v := terminal H e z
  (param H).m*(c^2/(param H).n+(c-z)^2/((param H).A*(1+z^2)*(1+z/v)))

variable {H : Interior p ℓ} {I : Set ℝ}

lemma formula {κ' : Param} {b d : ℝ}
    (O : Orbit (param H) κ' b d (amplitude p ℓ h e) h e)
    (hz : O.C.z=z) (hv : O.C.v=terminal H e z) : O.Xi=xi H e h z := by
  have ha : O.C.sumAng=arccos e := by
    conv_rhs => rw [← O.angle]
    exact (arccos_cos O.range.1.le (by linarith [O.range.2,pi_pos])).symm
  rw [O.Xi_formula,Orbit.σ,ha,hz,hv];rfl

/-- No independently supplied orbit is needed. The equivalence holds both
    for simultaneous planar attainment and for any specified horizon ≥ 2. -/
theorem choices (H : Interior p ℓ) (he : 0≤e) (hu : e<1) (hl : ℓ<0)
    (B : Best p ℓ e h) (hI : Ioi 0⊆I) :
    ∃ z>0, alignedCos H e z=e ∧ steps H e z=h ∧
      (All Plane p ℓ e (factorSq p ℓ h e) I ↔ xi H e h z≤1) ∧
      (∀ N : ℕ,2≤N → (factorSq p ℓ h e^N∈costs p ℓ e N I true ↔ xi H e h z≤1)) ∧
      (1<xi H e h z →
        ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
          (F : Smooth E) (X : ℕ → E) (N : ℕ),Admissible F p ℓ → 0<F.f (X 0) →
          Closest F e I (X 0) (X 1) → 2≤N → (∀ i<N,Move F e I (X i) (X (i+1))) →
          F.f (X N)<factorSq p ℓ h e^N*F.f (X 0)) := by
  obtain ⟨z,hz,hA⟩ := (best_iff_aligned H he hu).mp B
  obtain ⟨κ',b,d,O,h₀,h₁,_,_⟩ := coupled H he hu hz.1 hA
  obtain ⟨ht,hc⟩ := from_aligned H he hu hA
  refine ⟨z,hz.1,hc,ht,?_⟩
  rw [← formula O h₀ h₁]
  exact ⟨criterion H O hl hI, fun _ hn => criterion_finite H O hl hI hn,
    fun hs _ _ _ _ _ _ _ H₀ hx hm hn hu => chain_strict H O hs hI H₀ hx hm hn hu⟩

end PL01.Family.Relative.Direct.Decimal
