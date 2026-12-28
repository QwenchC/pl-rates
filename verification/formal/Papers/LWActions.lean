/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Yury Kudryashov, Kim Morrison
-/
/- Excerpt adapted for PL01, 2026-12-26/27, pinned toolchain. See third_party/README.md.
   Source: https://github.com/leanprover-community/mathlib4/blob/5c8ad56960976888c5b34594e3854b60b45f7f8c/Mathlib/Algebra/MonoidAlgebra/Basic.lean -/

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
noncomputable section
open scoped AddMonoidAlgebra
namespace AddMonoidAlgebra
variable {R M : Type*}
section comapDomAlgAut

variable {G : Type*} [Group G] [AddMonoid M] [DistribMulAction G M] [CommSemiring R]

variable (R M G) in
/-- An action of `G` on `M` by additive automorphisms induces an action of `G` on `R[M]`
by `R`-algebra automorphisms, through the exponents. -/
def comapDomAlgAut : G →* R[M] ≃ₐ[R] R[M] :=
  (AddMonoidHom.toMultiplicative (domCongrAut R R (M := M))).comp (DistribMulAction.toAddAut G M)

theorem comapDomAlgAut_apply (g : G) :
    comapDomAlgAut R M G g = domCongr R R (DistribMulAction.toAddEquiv M g) :=
  rfl

/-- The action of `G` on `R[M]` through the exponents, `(g • x).coeff m = x.coeff (g⁻¹ • m)`.

This is not an instance: for `M = R` it would conflict with actions on the coefficients. -/
@[instance_reducible]
def comapMulSemiringAction : MulSemiringAction G R[M] :=
  .compHom _ (comapDomAlgAut R M G)

attribute [local instance] comapMulSemiringAction

theorem comapSMul_def (g : G) (x : R[M]) : g • x = comapDomAlgAut R M G g x :=
  rfl

@[simp]
theorem coeff_comapSMul (g : G) (x : R[M]) (m : M) : (g • x).coeff m = x.coeff (g⁻¹ • m) := by
  simp [comapSMul_def, comapDomAlgAut_apply]

@[simp]
theorem comapSMul_single (g : G) (m : M) (r : R) : g • single m r = single (g • m) r := by
  simp [comapSMul_def, comapDomAlgAut_apply]

theorem comapSMulCommClass : SMulCommClass G R R[M] where
  smul_comm g r x := by simp [comapSMul_def]
end comapDomAlgAut
end AddMonoidAlgebra
