import Conjectures.BenGreen.AnalyticityDichotomy.Block05

-- SPDX-License-Identifier: Apache-2.0
/- Ported to v4.36, reorganized, adjusted proofs and connected to
the requested formulation. Based on Ali Uyar, Sidon-analyticity dichotomy.
https://github.com/aliuyar1234/sidon-analyticity-dichotomy-lean4
705242c2093cb2e0c62b53cd6669be971d4fde33
Includes the Sidon library by Mark Lewko, Apache-2.0, with adaptations by Ali Uyar.
https://github.com/mrklwk/sidon-decomposition
da9acc7e8752b9d75def28d6ed71bece592f771b
The adapted bundle is licensed under Apache-2.0. Uyar's notice follows.

MIT License

Copyright (c) 2026 Ali Uyar

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ’Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

theorem Conjectures.BenGreen.AnalyticityDichotomy : by
  classical
  exact
    let A := fun L : Set ℤ => {g : L → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ, MeasureTheory.Integrable f AddCircle.haarAddCircle ∧ ∀ l : L, g l = fourierCoeff f (l : ℤ)}
    let D := fun L : Set ℤ => A L = {g : L → ℂ | Filter.Tendsto g Filter.cofinite (nhds 0)}
    ∀ L : Set ℤ, D L ∨ ∀ F : ℝ → ℂ, (∀ g ∈ A L, (∀ l, (g l).im = 0) → (fun l => F (g l).re) ∈ A L) → AnalyticAt ℝ F 0 := by
  exact Green411.exact_global
