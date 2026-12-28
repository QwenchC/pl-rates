import Papers.MissingFit
/-! Paper II, Theorem on the failure of bounded-size tests.
A linear-size planar family. The full list is impossible even in larger hosts. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}

def Interpolated [CompleteSpace E] (p ℓ : ℝ) (D : Set (Site E)) : Prop :=
  ∃ F : Smooth E, Realizes F p ℓ D ∧ ∀ x, F.f x=0 ↔ x=0

lemma Interpolated.mono [CompleteSpace E] {p ℓ : ℝ} {S D : Set (Site E)}
    (h : Interpolated p ℓ D) (hs : S ⊆ D) : Interpolated p ℓ S := by
  obtain ⟨F,⟨hl,hp,he,hf⟩,hu⟩ := h
  exact ⟨F,⟨hl,hp,he,fun _ hz => hf _ (hs hz)⟩,hu⟩

lemma omitted (J : Finset (Option (Fin (k+2)))) (hJ : J.card ≤ k) :
    ∃ z : Fin (k+2), 0 < z.val ∧ some z ∉ J := by
  by_contra! he
  let f : Fin (k+1) → J := fun i => ⟨some i.succ,he i.succ (by simp)⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Fin.succ_injective _ (Option.some.inj (congrArg Subtype.val h))
  have hh := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_coe] at hh
  omega

lemma Layout.repairs [CompleteSpace E] (L : Layout a m) (B : Axes E)
    (hs : CurveHull.Stable a m L.d0 B.e L.δ)
    (hk : 0<K) (he : 2*a+max (-m) 0=K*(L.u/4))
    (hr : ∀ j, j<n → 0<j → Nonempty (Repair L.b ε n j)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : Fin n, 0<z.val →
      Interpolated (a/(1+a)) (-m/(1-m)) (L.data B n ε K h '' {q | q ≠ some z}) := by
  apply eventually_all.mpr
  intro z
  by_cases h : 0<z.val
  · obtain ⟨R⟩ := hr z.val z.isLt h
    exact (L.ready B R).mono fun _ H _ => H.missing_fit hs hk he z rfl
  exact Eventually.of_forall fun _ hz => (h hz).elim

theorem obstruction (ha : 0<a) (hm : m ≤ 1/2) (hp : 0<a+m) (k : ℕ) :
    ∃ d : Option (Fin (k+2)) → Site H2,
      (∀ H : Host H2, ¬∃ F : Smooth H.V, Realizes F (a/(1+a)) (-m/(1-m)) (range (H.post ∘ d))) ∧
      ∀ J : Finset (Option (Fin (k+2))), J.card ≤ k →
        Interpolated (a/(1+a)) (-m/(1-m)) (d '' (J:Set _)) := by
  obtain ⟨L,hS⟩ := layout standard ha hm hp
  let K := (2*a+max (-m) 0)/(L.u/4)
  have hu := L.hu
  have hk : 0<K := div_pos (add_pos_of_pos_of_nonneg (by positivity) (le_max_right _ _)) (by positivity)
  have he : 2*a+max (-m) 0=K*(L.u/4) := (div_mul_cancel₀ _ (by positivity : L.u/4 ≠ 0)).symm
  obtain ⟨ε,hε,hR⟩ := Ladder.repair L.hb (k+2)
  obtain ⟨h,hi,hr⟩ := ((L.impossible standard K (show 0<k+2 by omega) hε).and
    (L.repairs standard hS hk he hR)).exists
  refine ⟨L.data standard (k+2) ε K h,hi,?_⟩
  intro J hJ
  obtain ⟨z,hz,hm⟩ := omitted J hJ
  apply (hr z hz).mono
  exact image_mono (fun _ hv he => hm (he ▸ hv))

theorem planar_arity {p ℓ : ℝ} (hp : 0<p) (hp' : p<1) (hl : -1 ≤ ℓ) (hl' : ℓ<p) (k : ℕ) :
    ∃ d : Option (Fin (k+2)) → Site H2,
      (∀ H : Host H2, ¬∃ F : Smooth H.V, Realizes F p ℓ (range (H.post ∘ d))) ∧
      ∀ J : Finset (Option (Fin (k+2))), J.card ≤ k → Interpolated p ℓ (d '' (J:Set _)) := by
  have h1 := sub_pos.mpr hp'
  have h2 := sub_pos.mpr (hl'.trans hp')
  have ha := div_pos hp h1
  have hm : -ℓ/(1-ℓ) ≤ 1/2 := by rw [div_le_iff₀ h2];linarith
  have h3 : 0<p/(1-p) + -ℓ/(1-ℓ) := by field_simp;linarith
  have h4 := obstruction ha hm h3 k
  have e1 : p/(1-p)/(1+p/(1-p))=p := by field_simp;ring
  have e2 : -(-ℓ/(1-ℓ))/(1- -ℓ/(1-ℓ))=ℓ := by field_simp;ring
  rwa [e1,e2] at h4

end PL01.Family.Interp.PlaneTest
