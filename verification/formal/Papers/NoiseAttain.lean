import Papers.NoiseClosure
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}

/-- Any positive level approached by every finite relaxation can be attained
or exceeded with one family of data on all positive rational indices. -/
lemma simultaneous (hc : 0≤c) (hx : 0<x)
    (ha : ∀ J : Finset ℚ, ∀ y<x, ∃ A, Part c J A ∧ y< score c A) :
    ∃ A, Valid c A ∧ x≤ score c A := by
  classical
  let W : Filter (Finset ℚ × ℝ) := atTop ×ˢ 𝓝[<] x
  let U := Ultrafilter.of W
  have h₁ : Tendsto Prod.fst (U:Filter (Finset ℚ × ℝ)) atTop :=
    tendsto_fst.mono_left (Ultrafilter.of_le W)
  have h₂ : Tendsto Prod.snd (U:Filter (Finset ℚ × ℝ)) (𝓝[<] x) :=
    tendsto_snd.mono_left (Ultrafilter.of_le W)
  have h₃ := h₂.mono_right nhdsWithin_le_nhds
  have pick (p : Finset ℚ × ℝ) : ∃ A, Part c p.1 A ∧ (p.2<x → p.2< score c A) := by
    by_cases h : p.2<x
    · obtain ⟨A,F,e⟩ := ha _ _ h
      exact ⟨A,F,fun _ => e⟩
    exact ⟨_,(idle_ok hc).part p.1,fun e => (h e).elim⟩
  choose f hf hb using pick
  have hv : Prod.snd ≤ᶠ[(U:Filter (Finset ℚ × ℝ))] fun p => score c (f p) := by
    filter_upwards [h₂.eventually self_mem_nhdsWithin] with p hp
    exact (hb p hp).le
  have hnet : Net c U f := by
    constructor
    · intro J
      filter_upwards [h₁.eventually (eventually_ge_atTop J)] with p hp
      exact (hf p).less hp
    filter_upwards [hv,h₃.eventually (lt_mem_nhds hx)] with p h e
    exact (le_of_lt e).trans h
  have h := extract hc U hnet
  exact ⟨_,h.close hnet,le_of_tendsto_of_tendsto h₃ (h.value c) hv⟩

lemma H_pos (hc : 0≤c) : 0<H c :=
  (add_pos_of_pos_of_nonneg cpos (mul_nonneg (mul_pos (by norm_num) mpos).le hc)).trans_le (top_idle hc)

theorem attained (hc : 0≤c) : ∃ A, Valid c A ∧ score c A=H c := by
  have ha (J : Finset ℚ) (y : ℝ) (hy : y<H c) : ∃ A,Part c J A ∧ y< score c A := by
    obtain ⟨_,⟨A,F,rfl⟩,e⟩ := exists_lt_of_lt_csSup (live hc) hy
    exact ⟨A,F.part J,e⟩
  obtain ⟨A,F,h⟩ := simultaneous hc (H_pos hc) ha
  exact ⟨A,F,(score_le F hc).antisymm h⟩

theorem original_max (hc : 0≤c) : IsGreatest (rawValues c) (H c) := by
  have hb : ∀ x∈rawValues c,x≤H c := by
    rintro _ ⟨I,F,rfl⟩
    exact (encode F).2 ▸ score_le (encode F).1 hc
  obtain ⟨A,F,h⟩ := attained hc
  obtain ⟨G,g⟩ := decode F
  rw [h] at g
  exact ⟨⟨_,G,(hb _ ⟨_,G,rfl⟩).antisymm g⟩,fun _ h => hb _ h⟩

theorem finite_limit (hc : 0≤c) : Tendsto (upperValue c) atTop (𝓝 (H c)) := by
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall (fun J => hx.trans_le (from_above hc J)),?_⟩
  intro x hx
  have hu : ∃ J, upperValue c J<x := by
    by_contra! h
    have hf (J : Finset ℚ) (y : ℝ) (hy : y<x) : ∃ A,Part c J A ∧ y< score c A := by
      obtain ⟨_,⟨A,F,rfl⟩,e⟩ := exists_lt_of_lt_csSup (part_live hc J) (hy.trans_le (h J))
      exact ⟨A,F,e⟩
    obtain ⟨A,F,e⟩ := simultaneous hc ((H_pos hc).trans hx) hf
    exact hx.not_ge (e.trans (score_le F hc))
  obtain ⟨J,hJ⟩ := hu
  exact (eventually_ge_atTop J).mono (fun _ h => (upper_mono hc h).trans_lt hJ)

end PL01.Family.Coin.Noise
