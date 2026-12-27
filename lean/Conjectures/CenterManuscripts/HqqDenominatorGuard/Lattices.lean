import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ArithmeticBase

/- SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach SerreTorsionUniform library. The dependency
list is reduced to the modular-form prerequisites. Declarations have distinct names. Sections are grouped
and results concerning non-CM curves and other applications omitted.
Original authors and files are identified below. Full notices in Lattices. -/

/-
SPDX-License-Identifier: Apache-2.0
Serre uniformity for rational curves with an explicit exceptional set
Adapted from lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
The Serre uniformity argument is due to Alpöge et al. with Claude and
was rewritten by Luke Sernau with Claude. The files S00 through S59
adapt that proof with a revised dependency layout, namespace adjustments,
expanded expressions and explicit proof steps. M117 supplies the shared
portion from the approved Merel port. The additional proof here connects
the rational CM list to the hypothesis of the uniformity theorem.
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/NOTICE
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/ATTRIBUTION.md
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/LICENSE

abc, Riemann, Vojta and related theorems, in Lean4
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product is a rewriting of the public Lean4 proof in the release of Alpöge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/).
The definitions in src/Definitions and the statements of the stronger forms in src/Theorems are adapted, with
changes, from the statement files of that release, and lakefile.toml is adapted from it. The other Lean4 files were
written with that release's proofs as a guide.
The material from the release is included under Apache 2.0.

This product depends on, but does not include, Lean4 (https://github.com/leanprover/lean4) and Mathlib
(https://github.com/leanprover-community/mathlib4), both under the Apache License, Version 2.0, and Mathlib's
dependencies. The build tool fetches Mathlib and its dependencies from their public repositories at the revisions
pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible
under the Apache License, Version 2.0, and Cli (leanprover/lean4-cli) under the MIT License (Copyright (c) 2021
mhuisi).

Some declarations, or parts of their proofs, adapt definitions, statements and proofs from Mathlib, with changes
(copyright the Mathlib authors, Apache License, Version 2.0).
See ATTRIBUTION.md.


Attribution for material adapted in this archive
# Attribution

## The release
This project is a rewriting of the public Lean4 proof in the release of Alpöge et al. (<https://math.mit.edu/~drew/alpoge-anon-claude/>). The definitions in `src/Definitions` and the statements of the stronger forms in `src/Theorems` are adapted, with changes, from the statement files of that release, and `lakefile.toml` is adapted from it. The other Lean4 files were written with that release's proofs as a guide. The material from the release is included under Apache 2.0.

## Other sources
Comments cite the literature; the citations were supplied by Claude and no person has checked them. Some proofs follow a text closely: the uniformisation theorem (Marshall's notes, Ahlfors), the Morse lemma (Stacks Project, 0CBY), Khovanskii's bound (order of proof after Lotz–Natarajan and Sottile), André–Oort from Zilber–Pink (Daw–Ren). The first outline of Landau's lemma (`Lib.Analysis.Mellin.Laplace`) followed the Lean4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions (<https://github.com/lsernau/grh-lean>) and Montgomery–Vaughan, Lemma 15.1.

## Mathlib
Each declaration below adapts or closely follows, in whole or in part and with changes, a definition, statement or proof from Mathlib (Apache License, Version 2.0). Names may omit a namespace. Mathlib names and files are those of commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

| file | declaration | Mathlib declaration | Mathlib file |
|---|---|---|---|
| `src/Lib/Elliptic/WeierstrassP.lean` | `PeriodPair.exists_weierstrassP_eq` | `PeriodPair.relation_eq_zero` | `Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` |
| `src/Lib/Group/Translation.lean` | `Matrix.SpecialLinearGroup.translation` | `Matrix.GeneralLinearGroup.upperRightHom` | `Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean` |
| `src/Lib/Modular/Expansions/JInvariant.lean` | `Modular.exists_three_div_four_le_im_smul` | `ModularGroup.exists_one_half_le_im_smul` | `Mathlib/NumberTheory/Modular.lean` |
| `src/Lib/Modular/Expansions/LevelOne.lean` | `Modular.qExpansion_E₄_coeff` | `ModularForm.E₄_qExpansion_coeff_one` | `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` |
| `src/Lib/Modular/Expansions/LevelOne.lean` | `Modular.qExpansion_E₆_coeff` | `ModularForm.E₆_qExpansion_coeff_one` | `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` |
| `src/Lib/Modular/Forms/Hecke.lean` | `Modular.slash_coe_eq_iff` | `ModularForm.slash_action_eq'_iff` | `Mathlib/NumberTheory/ModularForms/SlashActions.lean` |
| `src/Lib/Modular/Forms/Hecke.lean` | `Modular.slash_mul` | `ModularForm.slash_mul` | `Mathlib/NumberTheory/ModularForms/SlashActions.lean` |
| `src/Lib/Modular/Functions/Fricke.lean` | `Modular.exists_hasSum_twistedSigma` | `tsum_prod_pow_eq_tsum_sigma` | `Mathlib/NumberTheory/TsumDivisorsAntidiagonal.lean` |
| `src/Lib/Modular/Functions/InvariantDerivative.lean` | `Modular.norm_taylorCoeff_le` | `Derivative.norm_normalizedDerivOfComplex_le` | `Mathlib/NumberTheory/ModularForms/Derivative.lean` |
| `src/Lib/NumberField/Galois/RootsOfUnity.lean` | `IsPrimitiveRoot.coe_autToPow_eq` | `IsPrimitiveRoot.autToPow_eq_modularCyclotomicCharacter` | `Mathlib/NumberTheory/Cyclotomic/CyclotomicCharacter.lean` |
| `src/Lib/NumberField/Galois/RootsOfUnity.lean` | `NumberField.irreducible_cyclotomic_of_coprime_discr` | `IsCyclotomicExtension.Rat.adjoin_singleton_eq_top_aux` | `Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean` |

Apache License text, with typographic quotation marks and line breaks
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 %) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, anno-
      tations, el-
      aborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, im-
      port, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syn-
      tax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Elliptic/WeierstrassP.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Filter Topology Bornology

namespace PeriodPair

variable (L : PeriodPair) {z w : ℂ}

theorem hqq_analyticAt_weierstrassP (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

theorem hqq_analyticAt_derivWeierstrassP (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

theorem hqq_weierstrassP_eq_of_sub_mem (h : z - w ∈ L.lattice) : ℘[L] z = ℘[L] w := by
  simpa using L.weierstrassP_add_coe w ⟨z - w, h⟩

theorem hqq_tendsto_weierstrassP (hz : z ∈ L.lattice) : Tendsto ℘[L] (𝓝[≠] z) (cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg ((L.order_weierstrassP z hz).trans_lt (by decide))

theorem hqq_isConnected_notMem_lattice (L' : PeriodPair) (z w : ℂ) :
    IsConnected {t | z + t ∉ L.lattice ∧ w + t ∉ L'.lattice} := by
  have countable (L : PeriodPair) (z : ℂ) : {t | z + t ∈ L.lattice}.Countable :=
    L.latticeEquivProd.injective.countable.to_set.preimage (add_right_injective z)
  simpa using! ((countable L z).union (countable L' w)).isConnected_compl_of_one_lt_rank (by simp)

open Classical in

theorem hqq_exists_weierstrassP_eq (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by

  by_contra! hx
  let f (z : ℂ) := if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have entire : Differentiable ℂ f := fun z ↦ by

    have agrees : (fun u ↦ (℘[L] u - x)⁻¹) =ᶠ[𝓝[≠] z] f := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
        self_mem_nhdsWithin] with u isolated ne using (ite_eq_right fun hu ↦ isolated ⟨hu, ne⟩).symm
    have limit : Tendsto (fun u ↦ (℘[L] u - x)⁻¹) (𝓝[≠] z) (𝓝 (f z)) := by
      unfold f
      split_ifs with hz
      · exact tendsto_inv₀_cobounded.comp
          ((tendsto_sub_const_cobounded x).comp (L.hqq_tendsto_weierstrassP hz))
      · exact (((L.hqq_analyticAt_weierstrassP hz).continuousAt.tendsto.sub_const x).inv₀
          (sub_ne_zero.2 (hx z hz))).mono_left nhdsWithin_le_nhds
    exact ((MeromorphicAt.congr (by fun_prop) agrees).analyticAt
      (continuousAt_iff_punctured_nhds.2 (limit.congr' agrees))).differentiableAt
  have compact := IsZLattice.isCompact_range_of_periodic L.lattice f entire.continuous
    fun z l hl ↦ by simp [f, L.lattice.add_mem_iff_left hl, L.weierstrassP_add_coe z ⟨l, hl⟩]
  have half := L.ω₁_div_two_notMem_lattice
  simpa [f, half, sub_eq_zero, hx _ half] using
    entire.apply_eq_apply_of_bounded compact.isBounded (L.ω₁ / 2) 0

theorem hqq_hasDerivAt_weierstrassP (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z :=
  L.deriv_weierstrassP ▸ (L.hqq_analyticAt_weierstrassP hz).differentiableAt.hasDerivAt

theorem hqq_hasDerivAt_derivWeierstrassP (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by

  have product (u) (hu : u ∉ L.lattice) : ℘'[L] u *
      (deriv ℘'[L] u - (6 * ℘[L] u ^ 2 - L.g₂ / 2)) = 0 := by
    have cubic : (℘'[L] · ^ 2) =ᶠ[𝓝 u] fun v ↦ 4 * ℘[L] v ^ 3 - L.g₂ * ℘[L] v - L.g₃ :=
      mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hu) L.derivWeierstrassP_sq
    have dh := (L.hqq_analyticAt_weierstrassP hu).differentiableAt
    have dh' := (L.hqq_analyticAt_derivWeierstrassP hu).differentiableAt
    have derivative := cubic.deriv_eq
    simp (disch := fun_prop (disch := assumption)) at derivative
    linear_combination derivative / 2

  obtain zero | zero := L.analyticOnNhd_derivWeierstrassP.eq_zero_or_eq_zero_of_mul_eq_zero
    (fun u hu ↦ by
      have hp := L.hqq_analyticAt_weierstrassP (z := u) hu
      have hq := L.hqq_analyticAt_derivWeierstrassP (z := u) hu
      fun_prop (disch := assumption)) product
    (by simpa using! (L.hqq_isConnected_notMem_lattice L 0 0).2)
  · have root (x) : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0 := by
      obtain ⟨u, hu, rfl⟩ := L.hqq_exists_weierstrassP_eq x
      simp [← L.derivWeierstrassP_sq u hu, zero u hu]
    grind [root 0, root 1, root 2]
  · exact (L.hqq_analyticAt_derivWeierstrassP hz).differentiableAt.hasDerivAt.congr_deriv
      (sub_eq_zero.1 (zero z hz))

variable {c : ℂ} (hc : c ≠ 0)
include hc

theorem hqq_exists_mul_mem_iff : ∃ L' : PeriodPair, ∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice := by
  refine ⟨⟨c * L.ω₁, c * L.ω₂, LinearIndependent.pair_iff.2 fun s t h => ?_⟩, fun z => ?_⟩
  · exact LinearIndependent.pair_iff.1 L.indep s t <|
      mul_left_cancel₀ hc (by simpa [mul_add, mul_left_comm] using h)
  · simp only [mem_lattice, mul_left_comm _ c, ← mul_add, mul_right_inj' hc]

variable {L} {L' : PeriodPair} (h : ∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice)
include h

theorem hqq_tsum_lattice_eq_of_mul_mem_iff (f : ℂ → ℂ) :
    ∑' l : L'.lattice, f l = ∑' l : L.lattice, f (c * l) :=
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun z => (h z).symm
  (e.tsum_eq fun l => f l).symm

theorem hqq_G_eq_div_of_mul_mem_iff (n : ℕ) : L'.G n = L.G n / c ^ n := by
  rw [G, G, hqq_tsum_lattice_eq_of_mul_mem_iff hc h fun l => (l ^ n)⁻¹, ← tsum_div_const]
  exact tsum_congr fun l => by ring

theorem hqq_weierstrassP_mul (z : ℂ) : ℘[L'] (c * z) = ℘[L] z / c ^ 2 := by
  rw [weierstrassP, weierstrassP, ← tsum_div_const,
    hqq_tsum_lattice_eq_of_mul_mem_iff hc h fun l => 1 / (c * z - l) ^ 2 - 1 / l ^ 2]
  exact tsum_congr fun l => by field_simp

end PeriodPair
end

section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Elliptic/Uniformization.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Real Filter Topology

namespace Modular.HqqCM

noncomputable def periodPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := LinearIndependent.pair_iff.2 fun s t h => by
    have hs : s = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
    simpa [hs] using h

theorem coe_latticeEquivProd_symm (τ : ℍ) (x : ℤ × ℤ) :
    ((periodPair τ).latticeEquivProd.symm x : ℂ) = x.1 * τ + x.2 :=
  ((periodPair τ).latticeEquiv_symm_apply x).trans (by simp [periodPair])

noncomputable def latticePoint (τ : ℍ) : (Fin 2 → ℤ) →+ ℂ :=
  .mk' (fun v => v 0 - v 1 * (τ : ℂ)) fun v w => by
    push_cast [Pi.add_apply]
    ring

@[simp] theorem latticePoint_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    latticePoint τ v = v 0 - v 1 * (τ : ℂ) := rfl

theorem latticePoint_injective (τ : ℍ) : Function.Injective (latticePoint τ) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  have second : v 1 = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
  simpa [funext_iff, second] using h

theorem mem_periodPair_lattice {τ : ℍ} {z : ℂ} :
    z ∈ (periodPair τ).lattice ↔ ∃ v, latticePoint τ v = z := by
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨m, n, h⟩ => ⟨![n, -m], by simpa [periodPair, add_comm] using h⟩,
    fun ⟨v, h⟩ => ⟨-v 1, v 0, by simpa [periodPair, neg_add_eq_sub] using h⟩⟩

theorem periodPair_G {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    (periodPair τ).G k = 2 * riemannZeta k * E hk τ := by
  let e := (finTwoArrowEquiv ℤ).trans (periodPair τ).latticeEquivProd.symm.toEquiv
  calc (periodPair τ).G k = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
        simp [PeriodPair.G, ← e.tsum_eq, e, coe_latticeEquivProd_symm, EisensteinSeries.eisSummand]
    _ = 2 * riemannZeta k * (1 / 2 * eisensteinSeries (N := 1) 0 k τ) := by
        rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk]
        ring

theorem riemannZeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel
  have euler := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [bernoulli_six, Nat.factorial] at euler
  linear_combination euler

end Modular.HqqCM

namespace WeierstrassCurve

open PeriodPair

variable (W : WeierstrassCurve ℂ) (L : PeriodPair) {z w : ℂ}

def hqq_IsPeriodPair : Prop := L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def hqq_uniformisingX (z : ℂ) : ℂ := ℘[L] z - W.b₂ / 12

noncomputable def hqq_uniformisingY (z : ℂ) : ℂ := (℘'[L] z - W.a₁ * W.hqq_uniformisingX L z - W.a₃) / 2

theorem hqq_exists_uniformisingX_eq (x : ℂ) : ∃ z ∉ L.lattice, W.hqq_uniformisingX L z = x := by
  simpa [hqq_uniformisingX, sub_eq_iff_eq_add] using L.hqq_exists_weierstrassP_eq (x + W.b₂ / 12)

theorem hqq_hasDerivAt_uniformisingX (hz : z ∉ L.lattice) : HasDerivAt (W.hqq_uniformisingX L)
    (2 * W.hqq_uniformisingY L z + W.a₁ * W.hqq_uniformisingX L z + W.a₃) z :=
  ((L.hqq_hasDerivAt_weierstrassP hz).sub_const _).congr_deriv (by grind [hqq_uniformisingY])

namespace hqq_IsPeriodPair

variable {W L} (h : W.hqq_IsPeriodPair L)
include h

theorem hasDerivAt_uniformisingY (hz : z ∉ L.lattice) : HasDerivAt (W.hqq_uniformisingY L)
    (3 * W.hqq_uniformisingX L z ^ 2 + 2 * W.a₂ * W.hqq_uniformisingX L z + W.a₄ -
      W.a₁ * W.hqq_uniformisingY L z) z := by
  have dx := (W.hqq_hasDerivAt_uniformisingX L hz).const_mul W.a₁
  refine ((((L.hqq_hasDerivAt_derivWeierstrassP hz).sub dx).sub_const _).div_const 2).congr_deriv ?_
  simp only [h.1, hqq_uniformisingX, c₄, b₂, b₄]
  ring

variable [W.IsElliptic]

theorem nonsingular (hz : z ∉ L.lattice) :
    W.toAffine.Nonsingular (W.hqq_uniformisingX L z) (W.hqq_uniformisingY L z) := by

  have cubic := L.derivWeierstrassP_sq z hz
  simp only [h.1, h.2, c₄, c₆, b₂, b₄, b₆] at cubic
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff, hqq_uniformisingY, hqq_uniformisingX, b₂]
  linear_combination cubic / 4

open Classical in

noncomputable def point (z : ℂ) : W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (h.nonsingular hz)

theorem point_of_notMem (hz : z ∉ L.lattice) : h.point z = .some _ _ (h.nonsingular hz) :=
  dite_eq_right hz

theorem point_eq_zero_iff : h.point z = 0 ↔ z ∈ L.lattice := by
  by_cases hz : z ∈ L.lattice <;> simp [point, hz, Affine.Point.some_ne_zero]

theorem point_add_of_mem (z : ℂ) (hw : w ∈ L.lattice) : h.point (z + w) = h.point z := by
  by_cases hz : z ∈ L.lattice <;> simp [point, hz, hqq_uniformisingX, hqq_uniformisingY,
    L.lattice.add_mem_iff_left hw, L.weierstrassP_add_coe z ⟨w, hw⟩,
    L.derivWeierstrassP_add_coe z ⟨w, hw⟩]

theorem point_surjective : Function.Surjective h.point := by
  rintro (_ | ⟨x, y, hxy⟩)
  · exact ⟨0, h.point_eq_zero_iff.2 (zero_mem _)⟩

  obtain ⟨z, hz, rfl⟩ := W.hqq_exists_uniformisingX_eq L x
  obtain rfl | rfl := Affine.Y_eq_of_X_eq hxy.1 (h.nonsingular hz).1 rfl
  · exact ⟨z, h.point_of_notMem hz⟩
  · use -z
    simp [point, hz, hqq_uniformisingX, hqq_uniformisingY]
    ring

theorem eventually_point_add_add_point_sub_eq {L' : PeriodPair} (h' : W.hqq_IsPeriodPair L')
    (hz : z ∉ L.lattice) (hw : w ∉ L'.lattice)
    (ne : W.hqq_uniformisingX L z ≠ W.hqq_uniformisingX L' w) :
    ∀ᶠ t in 𝓝 0, h.point (z + t) + h'.point (w - t) = h.point z + h'.point w := by

  let x₁ t := W.hqq_uniformisingX L (z + t)
  let y₁ t := W.hqq_uniformisingY L (z + t)
  let x₂ t := W.hqq_uniformisingX L' (w - t)
  let y₂ t := W.hqq_uniformisingY L' (w - t)
  let m t := (y₁ t - y₂ t) / (x₁ t - x₂ t)
  let x₃ t := W.toAffine.addX (x₁ t) (x₂ t) (m t)
  let y₃ t := W.toAffine.negAddY (x₁ t) (x₂ t) (y₁ t) (m t)
  have chord : ∀ᶠ t in 𝓝 0, z + t ∉ L.lattice ∧ w - t ∉ L'.lattice ∧ x₁ t - x₂ t ≠ 0 := by
    have off {L : PeriodPair} {f : ℂ → ℂ} (hf : Continuous f) (start : f 0 ∉ L.lattice) :
        ∀ᶠ t in 𝓝 0, f t ∉ L.lattice :=
      (L.isClosed_lattice.preimage hf).isOpen_compl.eventually_mem start
    have analytic : AnalyticAt ℂ (x₁ - x₂) 0 := by
      unfold x₁ x₂ hqq_uniformisingX
      have hp : AnalyticAt ℂ ℘[L] (z + 0) := L.hqq_analyticAt_weierstrassP (by simpa)
      have hq : AnalyticAt ℂ ℘[L'] (w - 0) := L'.hqq_analyticAt_weierstrassP (by simpa)
      fun_prop (disch := simpa)
    refine (off (by fun_prop) (by simpa)).and ((off (by fun_prop) (by simpa)).and ?_)
    exact analytic.continuousAt.eventually_ne (by simpa [x₁, x₂, sub_eq_zero])

  have velocity : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t ↦ (x₃ t, y₃ t)) 0 t := by
    filter_upwards [chord] with t ⟨h₁, h₂, ne⟩
    have eq₁ := (Affine.equation_iff ..).1 (h.nonsingular h₁).1
    have eq₂ := (Affine.equation_iff ..).1 (h'.nonsingular h₂).1
    have dx₁ := (W.hqq_hasDerivAt_uniformisingX L h₁).comp_const_add
    have dy₁ := (h.hasDerivAt_uniformisingY h₁).comp_const_add
    have dx₂ := (W.hqq_hasDerivAt_uniformisingX L' h₂).comp_const_sub
    have dy₂ := (h'.hasDerivAt_uniformisingY h₂).comp_const_sub
    have dm : HasDerivAt m (x₁ t - x₂ t) t :=
      ((dy₁.fun_sub dy₂).fun_div (dx₁.fun_sub dx₂) ne).congr_deriv <|
        div_eq_of_eq_mul (pow_ne_zero 2 ne) (by linear_combination 2 * (eq₂ - eq₁))
    have dx₃ : HasDerivAt x₃ 0 t :=
      (((((dm.fun_pow 2).add (dm.const_mul _)).sub_const _).sub dx₁).sub dx₂).congr_deriv (by grind)
    have dy₃ : HasDerivAt y₃ 0 t := ((dm.fun_mul (dx₃.fun_sub dx₁)).add dy₁).congr_deriv <| by
      simp only [x₃, m, Affine.addX]
      field_simp
      linear_combination eq₂ - eq₁
    exact dx₃.prodMk dy₃

  filter_upwards [chord, Complex.eventually_eq_of_hasDerivAt_zero velocity]
    with t ⟨h₁, h₂, ne'⟩ (rest : (x₃ t, y₃ t) = (x₃ 0, y₃ 0))
  simp (disch := grind) only [point_of_notMem, Affine.Point.add_of_X_ne',
    Affine.slope_of_X_ne, neg_inj, Affine.Point.some.injEq]
  simpa [x₃, y₃, m, x₁, y₁, x₂, y₂] using rest

theorem point_add_sub_point_eq {L' : PeriodPair} (h' : W.hqq_IsPeriodPair L') {u v : ℂ}
    (hu : u ∉ L.lattice ∧ u + w ∉ L.lattice) (hv : v ∉ L'.lattice ∧ v + w ∉ L'.lattice) :
    h.point (u + w) - h.point u = h'.point (v + w) - h'.point v := by

  let f (t : ℂ) := h.point (u + t) - h'.point (v + t)
  have near (t) (ht : u + t ∉ L.lattice ∧ v + t ∉ L'.lattice) : ∀ᶠ t' in 𝓝 t, f t' = f t := by
    obtain ⟨x, hx⟩ :=
      Infinite.exists_notMem_finset {W.hqq_uniformisingX L (u + t), W.hqq_uniformisingX L' (v + t)}
    obtain ⟨z, hz, rfl⟩ := W.hqq_exists_uniformisingX_eq L x
    rw [← map_add_left_nhds_zero, eventually_map]
    filter_upwards [h.eventually_point_add_add_point_sub_eq h ht.1 hz (by grind),
      h'.eventually_point_add_add_point_sub_eq h ht.2 hz (by grind)] with s left right
    simp only [f, ← add_assoc]
    linear_combination (norm := abel) left - right

  have constant : f w = f 0 := eq_of_germ_isConstant_on (fun t ht ↦ ⟨f t, near t ht⟩)
    (L.hqq_isConnected_notMem_lattice L' u v).2 ⟨hu.2, hv.2⟩ (by simp [hu, hv])
  simpa [f, sub_eq_sub_iff_sub_eq_sub] using constant

theorem point_sub_of_ne (ne_zero : h.point z ≠ 0) (ne : h.point z ≠ h.point w) :
    h.point (z - w) = h.point z - h.point w := by
  by_cases hw : w ∈ L.lattice
  · simpa [h.point_eq_zero_iff.2 hw] using (h.point_add_of_mem (z - w) hw).symm

  obtain ⟨v, hv⟩ : ∃ v, h.point (v + (z - w)) = h.point z - h.point w :=
    h.point_surjective.comp (add_right_surjective (z - w)) _
  suffices mem : v ∈ L.lattice by rw [← hv, add_comm, h.point_add_of_mem _ mem]
  by_contra off
  have off' : v + (z - w) ∉ L.lattice := by rwa [← h.point_eq_zero_iff, hv, sub_eq_zero]
  have same : h.point (v + (z - w)) - h.point v = h.point (w + (z - w)) - h.point w :=
    h.point_add_sub_point_eq h ⟨off, off'⟩ ⟨hw, by simpa [← h.point_eq_zero_iff]⟩
  have zero : h.point v = 0 := by simpa [hv] using same
  exact off (h.point_eq_zero_iff.1 zero)

theorem point_add (z w : ℂ) : h.point (z + w) = h.point z + h.point w := by

  have : Infinite W.toAffine.Point := .of_surjective (·.xRep 0) fun x ↦ by
    obtain ⟨t, ht, rfl⟩ := W.hqq_exists_uniformisingX_eq L x
    exact ⟨h.point t, by simp [h.point_of_notMem ht]⟩
  obtain ⟨P, general⟩ :=
    Infinite.exists_notMem_finset {0, h.point z, h.point (z + w), h.point z + h.point w}
  obtain ⟨t, rfl⟩ := h.point_surjective P
  have first : h.point (t - z) = h.point t - h.point z := h.point_sub_of_ne (by grind) (by grind)
  refine sub_right_injective (b := h.point t) ?_
  calc h.point t - h.point (z + w) = h.point (t - z - w) := by
        rw [sub_sub, h.point_sub_of_ne] <;> grind
    _ = h.point t - (h.point z + h.point w) := by rw [h.point_sub_of_ne] <;> grind

theorem lattice_eq {L' : PeriodPair} (h' : W.hqq_IsPeriodPair L') : L.lattice = L'.lattice := by

  ext w
  have general (L : PeriodPair) : ∃ u, u ∉ L.lattice ∧ u + w ∉ L.lattice := by
    simpa [add_comm] using! (L.hqq_isConnected_notMem_lattice L 0 w).nonempty
  obtain ⟨u, hu⟩ := general L
  obtain ⟨v, hv⟩ := general L'
  have agree : h.point w = h'.point w := by
    simpa [point_add] using h.point_add_sub_point_eq h' hu hv
  rw [← h.point_eq_zero_iff, ← h'.point_eq_zero_iff, agree]

end hqq_IsPeriodPair

end WeierstrassCurve

namespace Modular.HqqCM

variable (τ : ℍ)

noncomputable def weierstrassCurve : WeierstrassCurve ℂ := ⟨0, 0, 0, -E₄ τ / 48, -E₆ τ / 864⟩

@[simp] theorem weierstrassCurve_c₄ : (weierstrassCurve τ).c₄ = E₄ τ := by
  grind [weierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

@[simp] theorem weierstrassCurve_c₆ : (weierstrassCurve τ).c₆ = E₆ τ := by
  grind [weierstrassCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₆]

@[simp] theorem weierstrassCurve_Δ : (weierstrassCurve τ).Δ = discriminant τ := by
  have relation : 1728 * (weierstrassCurve τ).Δ = E₄ τ ^ 3 - E₆ τ ^ 2 := by
    simpa using (weierstrassCurve τ).c_relation
  simp [discriminant_eq_E₄_cube_sub_E₆_sq, ← relation]

instance : (weierstrassCurve τ).IsElliptic := ⟨by simp [discriminant_ne_zero]⟩

open WeierstrassCurve PeriodPair in

theorem exists_isPeriodPair {τ : ℍ} {W : WeierstrassCurve ℂ} {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W) :
    ∃ L, W.hqq_IsPeriodPair L ∧ ∀ z, 2 * π * C.u.1 * z ∈ L.lattice ↔ z ∈ (periodPair τ).lattice := by
  have ne : 2 * π * C.u.1 ≠ 0 := by simp
  obtain ⟨L, hL⟩ := hqq_exists_mul_mem_iff (periodPair τ) ne

  have G_eq k (hk : 3 ≤ k) : L.G k = 2 * riemannZeta k * E hk τ / (2 * π * C.u.1) ^ k := by
    rw [hqq_G_eq_div_of_mul_mem_iff ne hL, periodPair_G]
  subst hC
  refine ⟨L, ⟨?_, ?_⟩, hL⟩
  · suffices 60 * L.G 4 = C.u⁻¹ ^ 4 * E₄ τ / 12 by simpa [variableChange_c₄]
    simp [G_eq, riemannZeta_four]
    field
  · suffices 140 * L.G 6 = C.u⁻¹ ^ 6 * E₆ τ / 216 by simpa [variableChange_c₆]
    simp [G_eq, riemannZeta_six]
    field

open WeierstrassCurve PeriodPair in

theorem exists_uniformisation {τ : ℍ} {W : WeierstrassCurve ℂ} [W.IsElliptic] {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧
      (∀ z, φ z = 0 ↔ z ∈ (periodPair τ).lattice) ∧ ∀ z ∉ (periodPair τ).lattice, ∃ y hxy,
        φ z = .some (℘[periodPair τ] z / (2 * π * C.u.1) ^ 2 - W.b₂ / 12) y hxy := by

  obtain ⟨L, h, mem_iff⟩ := exists_isPeriodPair hC
  have hc : 2 * π * C.u.1 ≠ 0 := by simp
  refine ⟨.mk' (fun z => h.point (2 * π * C.u.1 * z)) fun z z' => by rw [mul_add, h.point_add],
    h.point_surjective.comp (mul_left_surjective₀ hc),
    fun z => h.point_eq_zero_iff.trans (mem_iff z), fun z hz => ?_⟩
  rw [← hqq_weierstrassP_mul hc mem_iff]
  exact ⟨_, _, h.point_of_notMem ((mem_iff z).not.2 hz)⟩

end Modular.HqqCM
end

section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Hecke/IntegerMatrix.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Matrix Finset
open scoped MatrixGroups CongruenceSubgroup

theorem Function.Periodic.hqq_sum_range_add_left {β : Type*} [AddCancelCommMonoid β] {f : ℕ → β}
    {d : ℕ} (hf : Function.Periodic f d) (c : ℕ) :
    ∑ b ∈ range d, f (c + b) = ∑ b ∈ range d, f b := by

  have split : ∑ b ∈ range c, f b + ∑ b ∈ range d, f (c + b) =
      ∑ b ∈ range d, f b + ∑ b ∈ range c, f (d + b) := by
    rw [← sum_range_add, ← sum_range_add, add_comm]
  simpa only [add_comm d, hf _, add_comm (∑ b ∈ range c, f b), add_left_inj] using split

theorem Function.Periodic.hqq_nsmul_sum_range_zmod {N : ℕ} [NeZero N] {β : Type*} [AddCancelCommMonoid β]
    {f : ZMod N → β} {d : ℕ} (hf : Function.Periodic (fun b : ℕ => f b) d) :
    N • ∑ b ∈ range d, f b = d • ∑ b, f b := by

  have shift (c : ZMod N) : ∑ b ∈ range d, f (c + b) = ∑ b ∈ range d, f b := by
    simpa using hf.hqq_sum_range_add_left c.val
  have translate (b : ZMod N) : ∑ c, f (c + b) = ∑ c, f c := Equiv.sum_comp (.addRight b) f
  calc N • ∑ b ∈ range d, f b = ∑ c, ∑ b ∈ range d, f (c + b) := by simp [shift]
    _ = ∑ b ∈ range d, ∑ c, f (c + b) := sum_comm
    _ = d • ∑ b, f b := by simp [translate]

namespace Modular.HqqCM

abbrev MatInt := Matrix (Fin 2) (Fin 2) ℤ

abbrev MatMod (N : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod N)

variable {X Y : MatInt}

section Reduction

variable {N : ℕ}

def reduce (N : ℕ) : MatInt →+* MatMod N := (Int.castRingHom (ZMod N)).mapMatrix

@[simp] theorem reduce_apply (X : MatInt) (i j) : reduce N X i j = X i j := rfl

theorem det_reduce (X : MatInt) : (reduce N X).det = X.det := (Int.cast_det X).symm

theorem adjugate_reduce (X : MatInt) : (reduce N X).adjugate = reduce N X.adjugate :=
  ((Int.castRingHom (ZMod N)).map_adjugate X).symm

theorem mapMatrix_reduce {L : ℕ} (dvd : N ∣ L) (X : MatInt) :
    (ZMod.castHom dvd (ZMod N)).mapMatrix (reduce L X) = reduce N X :=
  Matrix.ext fun i j => map_intCast (ZMod.castHom dvd (ZMod N)) (X i j)

theorem isUnit_reduce (N : ℕ) (g : SL(2, ℤ)) : IsUnit (reduce N g) := by
  simp [isUnit_iff_isUnit_det, det_reduce]

theorem mem_Gamma_iff_reduce {g : SL(2, ℤ)} : g ∈ Γ(N) ↔ reduce N g = 1 := Subtype.ext_iff

theorem reduce_eq_zero_iff : reduce N X = 0 ↔ ∃ Y, X = (N : ℤ) • Y := by
  simp only [← Matrix.ext_iff, reduce_apply, Matrix.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd,
    dvd_def, Classical.skolem]
  rfl

theorem reduce_mulVec (X : MatInt) (v : Fin 2 → ℤ) :
    reduce N X *ᵥ (Int.cast ∘ v) = Int.cast ∘ (X *ᵥ v) :=
  (funext ((Int.castRingHom _).map_mulVec X v)).symm

theorem exists_eq_mul_triangular (hX : X.det ≠ 0) : ∃ (g : SL(2, ℤ)) (a b d : ℤ),
    X = g * !![a, b; 0, d] ∧ 0 < a ∧ b ∈ Set.Ico 0 |d| := by

  let C (A : FixedDetMatrix (Fin 2) ℤ X.det) := ∃ (g : SL(2, ℤ)) (a b d : ℤ),
    A.1 = g * !![a, b; 0, d] ∧ 0 < a ∧ b ∈ Set.Ico 0 |d|
  have smul (γ : SL(2, ℤ)) (A) : C A → C (γ • A) := fun ⟨g, a, b, d, eq, bounds⟩ =>
    ⟨γ * g, a, b, d, by simp [FixedDetMatrices.smul_coe, eq, Matrix.mul_assoc], bounds⟩
  refine FixedDetMatrices.induction_on (C := C) (A := ⟨X, rfl⟩) hX ?_ (smul _) (smul _)
  exact fun A hc ha hb hd =>
    ⟨1, _, _, _, by simpa [hc] using A.1.eta_fin_two, ha, hb, lt_of_abs_lt hd⟩

theorem exists_coe_eq (M : SL(2, ZMod N)) : ∃ γ : SL(2, ℤ), γ = M := by

  obtain ⟨M, hM⟩ := M
  suffices ∃ g : SL(2, ℤ), reduce N g = M from this.imp fun _ => Subtype.ext
  nontriviality ZMod N
  obtain ⟨X, rfl⟩ : ∃ X, reduce N X = M := ZMod.intCast_surjective.comp_left.comp_left M
  rw [det_reduce] at hM
  obtain ⟨g, a, b, d, rfl, -⟩ :=
    exists_eq_mul_triangular (X := X) fun zero => by simp [zero] at hM
  have inverse : (a * d : ZMod N) = 1 := by simpa using hM
  let γ : SL(2, ℤ) := ⟨!![a, 1; a * d - 1, d] * !![1, d * (b - 1); 0, 1], by simp [-cons_mul]⟩
  have congruent : reduce N γ = reduce N !![a, b; 0, d] := by
    simp [γ, ← Matrix.ext_iff, ← mul_assoc, inverse]
  exact ⟨g * γ, by simp [congruent]⟩

end Reduction

section Hecke

variable {m : ℕ} {Z : MatInt}

def heckeReps (m : ℕ) : Finset MatInt :=
  (m.divisorsAntidiagonal.sigma fun x => range x.2).image fun ⟨(a, d), b⟩ => !![a, b; 0, d]

theorem mem_heckeReps : Z ∈ heckeReps m ↔
    ∃ a b d : ℕ, 0 < a ∧ b < d ∧ a * d = m ∧ Z = !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] := by
  simp only [heckeReps, mem_image, mem_sigma, Nat.mem_divisorsAntidiagonal, mem_range, Sigma.exists,
    Prod.exists]
  grind [mul_eq_zero]

theorem pos_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : 0 < m :=
  Nat.pos_of_ne_zero fun zero => by simp [heckeReps, zero] at hZ

theorem det_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : Z.det = m := by
  obtain ⟨a, b, d, -, -, rfl, rfl⟩ := mem_heckeReps.1 hZ
  simp

theorem det_pos_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : 0 < Z.det := by
  simpa [det_of_mem_heckeReps hZ] using pos_of_mem_heckeReps hZ

theorem sum_heckeReps {β : Type*} [AddCommMonoid β] (Φ : MatInt → β) :
    ∑ Z ∈ heckeReps m, Φ Z = ∑ x ∈ m.divisorsAntidiagonal, ∑ b ∈ range x.2,
      Φ !![(x.1 : ℤ), (b : ℤ); 0, (x.2 : ℤ)] := by
  rw [heckeReps, sum_image, sum_sigma]

  rintro ⟨⟨a, d⟩, b⟩ - ⟨⟨a', d'⟩, b'⟩ - eq
  simp_all

theorem exists_mem_heckeReps_adjugate_eq_vecMulVec {p : ℕ} [Fact p.Prime] {w : Fin 2 → ZMod p}
    (hw : w ≠ 0) : ∃ Z ∈ heckeReps p, Z 0 0 = (if w 1 = 0 then p else 1 : ℕ) ∧
      ∃ u ≠ 0, reduce p Z.adjugate = vecMulVec w u := by
  split_ifs with h
  ·
    have first : w 0 ≠ 0 := by simpa [funext_iff, h] using hw
    have mem : !![(p : ℤ), 0; 0, 1] ∈ heckeReps p :=
      mem_heckeReps.2 ⟨p, 0, 1, NeZero.pos p, one_pos, mul_one p, rfl⟩
    exact ⟨_, mem, rfl, ![(w 0)⁻¹, 0], by simp [← Matrix.ext_iff, h, first]⟩
  ·
    let b := (-w 0 / w 1).val
    have mem : !![1, (b : ℤ); 0, p] ∈ heckeReps p :=
      mem_heckeReps.2 ⟨1, b, p, one_pos, ZMod.val_lt _, one_mul p, rfl⟩
    exact ⟨_, mem, rfl, ![0, (w 1)⁻¹], by simp [b, ← Matrix.ext_iff, h, div_eq_mul_inv]⟩

theorem exists_eq_mul_heckeReps (hm : 0 < m) (hX : X.det = m) :
    ∃ Z ∈ heckeReps m, ∃ g : SL(2, ℤ), X = g * Z := by
  obtain ⟨g, a, b, d, rfl, ha, hb, hd⟩ := exists_eq_mul_triangular (X := X) (by omega)
  have det_eq : a * d = m := by simpa using hX
  have d_pos : 0 < d := pos_of_mul_pos_right (by omega) ha.le
  lift a to ℕ using ha.le
  lift b to ℕ using hb
  lift d to ℕ using d_pos.le
  exact ⟨_, mem_heckeReps.2 ⟨a, b, d, mod_cast ha, by simpa using hd, mod_cast det_eq, rfl⟩, g, rfl⟩

theorem mul_adjugate_eq_zero_iff (hX : X ∈ heckeReps m) (hZ : Z ∈ heckeReps m) :
    reduce m X * reduce m Z.adjugate = 0 ↔ X = Z := by

  refine ⟨fun kills => ?_,
    fun eq => by simp [eq, ← map_mul, mul_adjugate, det_of_mem_heckeReps hZ]⟩
  simp only [← map_mul, ← Matrix.ext_iff, reduce_apply, Matrix.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at kills
  obtain ⟨a, b, d, ha, hb, rfl, rfl⟩ := mem_heckeReps.1 hZ
  obtain ⟨a', b', d', -, hb', det_eq, rfl⟩ := mem_heckeReps.1 hX

  have a_dvd : a ∣ a' := by
    simpa [mul_dvd_mul_iff_right, hb.pos.ne', Int.natCast_dvd_natCast] using kills 0 0
  have d_dvd : d ∣ d' := by
    simpa [mul_comm, mul_dvd_mul_iff_left, ha.ne', Int.natCast_dvd_natCast] using kills 1 1

  obtain rfl : a = a' := Nat.dvd_antisymm a_dvd <|
    Nat.dvd_of_mul_dvd_mul_right hb.pos ((mul_dvd_mul_left a' d_dvd).trans det_eq.dvd)
  obtain rfl : d = d' := (mul_left_cancel₀ ha.ne' det_eq).symm

  have congruent : b ≡ b' [MOD d] := by
    simpa [Nat.modEq_iff_dvd, mul_comm _ (a : ℤ), neg_add_eq_sub, ← mul_sub,
      mul_dvd_mul_iff_left, ha.ne'] using kills 0 1
  rw [congruent.eq_of_lt_of_lt hb hb']

theorem eq_of_mem_heckeReps_of_mul_eq_mul {Z' : MatInt} (hZ : Z ∈ heckeReps m)
    (hZ' : Z' ∈ heckeReps m) {γ γ' : SL(2, ℤ)} (h : γ * Z = γ' * Z') : Z = Z' := by

  rw [← mul_adjugate_eq_zero_iff hZ hZ', ← (isUnit_reduce m γ).mul_right_eq_zero, ← mul_assoc,
    ← map_mul, h, map_mul, mul_assoc, (mul_adjugate_eq_zero_iff hZ' hZ').2 rfl, mul_zero]

theorem sum_heckeReps_adjugate (hZ : Z ∈ heckeReps m) (f : MatInt → ℂ) :
    ∑ X ∈ heckeReps m with reduce m X * reduce m Z.adjugate = 0, f X = f Z := by
  simp [filter_congr fun _ hX => mul_adjugate_eq_zero_iff hX hZ, filter_eq', hZ]

theorem sum_heckeReps_mul {β : Type*} [AddCommMonoid β] {Φ : MatInt → β}
    (hΦ : ∀ γ : SL(2, ℤ), ∀ Z ∈ heckeReps m, Φ (γ * Z) = Φ Z) (g : SL(2, ℤ)) :
    ∑ Z ∈ heckeReps m, Φ (Z * g) = ∑ Z ∈ heckeReps m, Φ Z := by

  choose! ρ mem γ hρ using fun Z (hZ : Z ∈ heckeReps m) => exists_eq_mul_heckeReps
    (X := Z * g) (pos_of_mem_heckeReps hZ) (by simp [det_of_mem_heckeReps hZ])
  have injOn : Set.InjOn ρ (heckeReps m) := fun Z hZ Z' hZ' eq => by

    refine eq_of_mem_heckeReps_of_mul_eq_mul hZ hZ' (γ := (γ Z)⁻¹) (γ' := (γ Z')⁻¹)
      (g.toGL.mul_left_inj.1 ?_)
    simp [hρ Z hZ, hρ Z' hZ', eq, Matrix.mul_assoc, ← Matrix.mul_assoc (adjugate _), adjugate_mul]
  refine sum_nbij ρ mem injOn (surjOn_of_injOn_of_card_le ρ mem injOn le_rfl) fun Z hZ => ?_
  rw [hρ Z hZ, hΦ _ _ (mem Z hZ)]

end Hecke

end Modular.HqqCM
end
