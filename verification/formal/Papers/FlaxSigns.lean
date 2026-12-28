import Papers.FlaxOrigin
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}

namespace Delta
lemma range₀ : (0:ℝ)∈Icc (-1/1024) (115/1024) := by norm_num
lemma base₀ : (atE path 0).Base := (regular range₀).base
theorem increasing : Switch readmon (-1/1024) (115/1024) 0 :=
  mon_oneWay.switch range₀ (base₀.main_zero rfl).2.2.2.1
theorem enough : Switch readfree (-1/1024) (115/1024) 0 :=
  free_oneWay.switch range₀ (base₀.vanish rfl).1
theorem order : Switch (-readsep) (-1/1024) (115/1024) 0 :=
  sep_oneWay.switch range₀ (neg_eq_zero.mpr (base₀.main_zero rfl).2.2.2.2)
theorem spare : Switch readallow (-1/1024) (115/1024) 0 := by
  have h : Rising readallow (-1/1024) (115/1024) := by
    apply rises (fun _ ht => readallow_an ht)
    intro x hx
    have hh : 0<readallow x ∨ 0<deriv readallow x := (regular hx).allow_posOrUp
    exact hh.imp_right Or.inr
  exact h.switch range₀ (base₀.vanish rfl).2
lemma domain (hs : s∈Icc (0:ℝ) mark) : s∈Icc (-1/1024) (115/1024) :=
  ⟨range₀.1.trans hs.1,hs.2.trans atMark.inside.2⟩
theorem good (hs : s∈Ioc (0:ℝ) mark) : (atE path s).Good := by
  have h := domain (Ioc_subset_Icc_self hs)
  have hn := atMark.before h hs.2
  rw [Pi.neg_apply,neg_nonpos] at hn
  exact ⟨(regular h).base,hs.1,hn,(enough.right _ h hs.1).le,(increasing.right _ h hs.1).le⟩
end Delta

end PL01.Family.TwoQuery.Slate
