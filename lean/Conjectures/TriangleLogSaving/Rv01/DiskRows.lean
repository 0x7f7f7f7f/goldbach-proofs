import Conjectures.TriangleLogSaving.Rv01.DiskLines

noncomputable section
namespace TriangleRv01.Circle.Plan
open Osc Low Complex MeasureTheory Finset
open PrimeRows (X coord)
open scoped Classical

private lemma product_law {α : Type} {K : ℕ} {s : Finset α} (j : α → ℕ)
    (hj : Set.InjOn j (s : Set α)) (f : α → ℝ → ℂ)
    (hf : ∀ i ∈ s, K < j i → ∀ t, f i t = 0) :
    (∫ y : X K, exp ((∑ i ∈ s, f i (coord y (j i)))*I) ∂law K) =
      ∏ i ∈ s, ∫ t, exp (f i t * I) ∂unitLaw := by
  let w := s.filter (fun i => j i ≤ K)
  have hw : w ⊆ s := filter_subset _ _
  have hn : ∀ i ∈ s, i ∉ w → ∀ t, exp (f i t * I) = 1 := by
    intro i hi h t
    have he : K < j i := lt_of_not_ge fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
    rw [hf _ hi he _,zero_mul,exp_zero]
  let J := fun i => Fin.ofNat (K+1) (j i)
  have hm : Set.InjOn J (w : Set α) := by
    intro i hi l hl he
    refine hj (hw hi) (hw hl) ?_
    have h := congrArg Fin.val he
    simpa only [J,num_eq (mem_filter.mp hi).2,num_eq (mem_filter.mp hl).2] using h
  calc
    _ = ∫ y : X K, ∏ i ∈ w, exp (f i (y (J i)) * I) ∂law K := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [sum_mul,exp_sum]
      exact (prod_subset hw fun i hi hh => hn i hi hh _).symm
    _ = ∏ i ∈ w, ∫ t, exp (f i t * I) ∂unitLaw :=
      cube_prod_inj w J hm (fun i t => exp (f i t * I))
    _ = _ := by
      refine prod_subset hw ?_
      intro i hi hh
      simp only [hn i hi hh,integral_const,probReal_univ,one_smul]

variable {c : Case} (a : Plan c) {U : ℕ → ℕ → ℂ} {z : ℂ}

def key (_a : Plan c) (w : ℕ × ℕ) := w.1*c.p^w.2

lemma key_inj : Set.InjOn a.key ((a.rows ×ˢ a.e.layers : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨r,k⟩ hr ⟨s,j⟩ hs hh
  rcases mem_product.mp hr with ⟨hr,hk⟩
  rcases mem_product.mp hs with ⟨hs,hj⟩
  obtain ⟨hr,_,hf⟩ := a.row_mem hr
  obtain ⟨hs,_,hg⟩ := a.row_mem hs
  change r*c.p^k = s*c.p^j at hh
  have he := congrArg (fun n : ℕ => n.factorization c.p) hh
  simp only [a.e.val_mul hr hf,a.e.val_mul hs hg] at he
  subst j
  exact Prod.ext (Nat.mul_right_cancel (pow_pos a.e.legal.prime.pos k) hh) rfl

def angleAt (_a : Plan c) (q r k : ℕ) (y : X c.K) :=
  let m := if q=c.p then r else r*c.p^k
  atLine m (coord y m)

def series (q : ℕ) (U : ℕ → ℕ → ℂ) (z : ℂ) (y : X c.K) :=
  ∑ r ∈ a.rows, ∑ k ∈ a.e.layers, piece U z r k (a.angleAt q r k y)

private lemma all_bound (h : a.Estimates U) (hz : ‖z‖ = c.b.w (-3)) {F : ℕ → ℂ}
    (hf : ∀ r ∈ a.rows, ‖F r‖ ≤ Real.exp (a.toll U r + 7*(a.d U z r)^2)) :
    ‖∏ r ∈ a.rows, F r‖ ≤ Real.exp 2 := by
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) hf).trans ?_
  rw [← Real.exp_sum]
  exact Real.exp_le_exp.mpr (a.budget h hz)

lemma series_bound (h : a.Estimates U) (hz : ‖z‖ = c.b.w (-3)) (q : ℕ) :
    ‖∫ y, exp (a.series q U z y * I) ∂law c.K‖ ≤ Real.exp 2 := by
  by_cases he : q = c.p
  · have hu := product_law (K:=c.K) (s:=a.rows) id (fun _ _ _ _ h' => h')
      (a.joined U z) (fun r hr hn => ((not_lt.mpr (a.row_mem hr).2.1) hn).elim)
    simp only [series,angleAt,if_pos he]
    simp only [joined,id_eq] at hu
    rw [hu]
    exact a.all_bound h hz fun r _ => a.avg_joined h z r
  have hf : ∀ i ∈ a.rows ×ˢ a.e.layers, c.K < a.key i → ∀ t, a.separate U z i t = 0 := by
    rintro ⟨r,k⟩ hi hn t
    obtain ⟨hr,hk⟩ := mem_product.mp hi
    simp only [separate,piece,sample,h.inactive _ hr _ hk hn,zero_mul,zero_re,ofReal_zero,mul_zero]
  have hu := product_law a.key a.key_inj (a.separate U z) hf
  rw [prod_product] at hu
  simp only [sum_product,key,separate] at hu
  simp only [series,angleAt,if_neg he]
  rw [hu]
  exact a.all_bound h hz fun r hr => a.avg_separate h z hr

end TriangleRv01.Circle.Plan
end
