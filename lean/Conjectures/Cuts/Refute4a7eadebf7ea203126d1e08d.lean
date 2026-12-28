import Mathlib

open MeasureTheory in
private theorem hcBad (g : Bool → ℂ) (hg : g false = 0) :
    letI : MeasurableSpace Bool := ⊥
    ∫ x, g x ∂(MeasureTheory.Measure.dirac true) = 0 := by
  let : MeasurableSpace Bool := ⊥
  by_contra h
  have hm := (Integrable.of_integral_ne_zero h).aemeasurable
  obtain ⟨c,hc⟩ := eq_const_of_measurable_bot hm.measurable_mk
  have he := hm.ae_eq_mk
  rw [hc] at he
  obtain ⟨s,hsub,hs,hs0⟩ := exists_measurable_superset_of_null he
  have hfc : g false = c := by
    by_contra hn
    have hmem : false ∈ s := hsub hn
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · exact hmem
    simp at hs0
  have hz : c = 0 := hfc.symm.trans hg
  apply h
  rw [integral_congr_ae he,hz,integral_zero]

theorem Conjectures.Cuts.Refute4a7eadebf7ea203126d1e08d : ¬ (by
  classical
  exact ((∀ (X G:Type) [TopologicalSpace X] [Group G]
      (A N:Set X) (g:G → X → X) (s:X ≃ₜ X)
      (T:Submodule ℂ (LocallyConstant X ℂ)) (δ:T ≃ₗ[ℂ] T)
      (D:T →ₗ[ℂ] ℂ) (n:ℕ) (roots: X → Finset (Fin n)),
      IsOpen A → IsClosed A → Disjoint A N →
      (∀ f, f∈T ↔ HasCompactSupport (f:X → ℂ)) →
      (∀ f x, (δ f).val x=f.val (s x)) →
      (∀ h x, s (g h x)=g h (s x)) → Set.MapsTo s N N →
      (∀ h (f u:T), (∀ x, f.val (g h x)=u.val x) → D u=D f) →
      (∀ f:T, (∀ x∈N, f.val x=0) → D f=0) →
      (∀ x, roots x=Finset.univ → x∈N) →
      (∀ f:T, ∃ a:T, (∀ x, a.val x=A.indicator (f.val:X → ℂ) x) ∧
        IsCompact (tsupport (a.val:X → ℂ)) ∧
        tsupport (a.val:X → ℂ)⊆A ∩ tsupport (f.val:X → ℂ) ∧
        ∀ x∈tsupport (a.val:X → ℂ), (roots x).card<n) ∧
      let E:=D.comp δ.toLinearMap
      (∀ f:T, (∀ x∈N, f.val x=0) → E f=0) ∧
      ∀ h (f u:T), (∀ x, f.val (g h x)=u.val x) → E u=E f) ∧
    ∀ (R I X U:Type) [CommRing R] [Algebra ℂ R] [Fintype I]
      [TopologicalSpace X] [MeasurableSpace X] [T2Space X]
      (B:Subalgebra ℂ R) (T:R) (q:ℝ) (k b h:ℕ) (r N:I → ℕ)
      (coeff:R → ℤ → ℂ) (Z:U → R)
      (Φ:U → Finset (Fin h)) (M:U → X → Finset (Fin h))
      (A Null:U → Set X) (μ:U → MeasureTheory.Measure X) (v:U → X → ℤ)
      (θ:U → Fin k → ℕ → X → ℂ) (f:U → LocallyConstant X ℂ),
      let J:=Σ i:I, Fin (N i+1) × (Fin k → Fin (N i+1))
      let L:=fun a:J => (r a.1:ℤ)+2*(N a.1:ℤ)-a.2.1.val-↑(∑ j,(a.2.2 j).val)
      let F:=fun a:J => 1-algebraMap ℂ R ((q:ℂ)^(-((b:ℤ)*L a)))*T^(2*N a.1*b)
      let Q:=∏ a:J,F a
      let shell:=fun (t:U) (a:LocallyConstant X ℂ) (e:ℕ) (n:ℤ) =>
        ∫ x in {x | v t x=n}, a x*(∏ i,θ t i e x) ∂μ t
      T∈B → 1<q → 0<b → (∀ i, 0<N i ∧ 2*N i≤h) →
      Function.Injective coeff → (∀ t, HasCompactSupport (f t:X → ℂ) ∧
        coeff (Z t)=shell t (f t) 0) →
      (∀ t, Φ t=∅ → Z t∈B) →
      (∀ t, IsOpen (A t) ∧ IsClosed (A t) ∧ Disjoint (A t) (Null t)) →
      (∀ t x, M t x⊆Φ t ∧ (M t x=Φ t → x∈Null t)) →
      (∀ t, (Φ t).Nonempty →
        ∃ (d:ℕ) (p y a:Fin d → R) (e:Fin d → ℕ) (g:Fin d → LocallyConstant X ℂ),
          Z t=∑ j,p j*y j ∧ ∀ j, p j∈B ∧ (a j=1 ∨ ∃ i:J, F i=a j) ∧
          e j<b ∧ HasCompactSupport (g j:X → ℂ) ∧
          coeff (a j*y j)=fun n => ∫ x in A t ∩ {x | v t x=n},
            g j x*(∏ i,θ t i (e j) x) ∂μ t) →
      (∀ t e, e<b → ∀ g:LocallyConstant X ℂ, HasCompactSupport (g:X → ℂ) →
        tsupport (g:X → ℂ)⊆A t →
        ∃ (d:ℕ) (z:Fin d → X) (u:Fin d → U) (c:Fin d → R),
          (∀ j, z j∈tsupport (g:X → ℂ) ∧ Φ (u j)=M t (z j) ∧ c j∈B) ∧
          shell t g e=coeff (∑ j,c j*Z (u j))) →
      (∀ (w:List ℕ), w.Pairwise (· > ·) → (∀ i∈w, 0 < i ∧ i≤h) → w.length≤h) ∧
      (∀ t, ∀ x∈A t, (M t x).card<(Φ t).card) ∧
      (∀ t, Q^(Φ t).card*Z t∈B) ∧
      ∀ t, (∏ a:J,(F a)^h)*Z t∈B)) := by
  classical
  intro H
  -- A clopen set need not be measurable. On the discrete space Bool with
  -- the trivial sigma algebra, every integrable test supported at true
  -- integrates to zero, whereas the constant function integrates to one
  -- even after restricting the measure to that singleton.
  let : MeasurableSpace Bool := ⊥
  let μ : MeasureTheory.Measure Bool := MeasureTheory.Measure.dirac true
  let C := fun (p : ℂ × ℂ) (n : ℤ) => if n = 0 then p.1 else if n = 1 then p.2 else 0
  let z : ℂ × ℂ := (1,0)
  have hc : Function.Injective C := by
    intro a b eq
    exact Prod.ext (by simpa [C] using congrFun eq 0) (by simpa [C] using congrFun eq 1)
  have hμ : μ {true} = 1 := by simp [μ, MeasureTheory.Measure.dirac_apply_of_mem]
  have h := H.2 (ℂ × ℂ) Empty Bool Unit ⊥ 0 2 0 1 1
    (fun _ => 0) (fun _ => 0) C (fun _ => z) (fun _ => Finset.univ)
    (fun _ _ => ∅) (fun _ => {true}) (fun _ => ∅)
    (fun _ => μ) (fun _ _ => 0) (fun _ _ _ _ => 1) (fun _ => 1)
    (by simp) (by norm_num) (by decide) (fun i => nomatch i) hc
    (by
      intro t
      refine ⟨isClosed_tsupport _ |>.isCompact, ?_⟩
      funext n
      by_cases hn : n = 0
      · subst n; simp [C, z, μ]
      · have hno : (0 : ℤ) ≠ n := Ne.symm hn
        simp [C,z,hn,hno])
    (by simp)
    (by intro t; exact ⟨isOpen_discrete _, isClosed_discrete _, by simp⟩)
    (by simp)
    (by
      intro t ht
      refine ⟨1, fun _ => 1, fun _ => z, fun _ => 1, fun _ => 0, fun _ => 1,
        by simp, fun j => ⟨by simp, Or.inl rfl, by simp, (isClosed_tsupport _).isCompact, ?_⟩⟩
      funext n
      by_cases hn : n = 0
      · subst n
        simp [C, z, MeasureTheory.Measure.real, hμ]
      · have hno : (0 : ℤ) ≠ n := Ne.symm hn
        simp [C, z, hn, hno])
    (by
      intro t e he g hg hs
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, (fun i => nomatch i), ?_⟩
      have gf : g false = 0 := by
        by_contra hn
        exact (show false ∉ ({true}:Set Bool) by simp) (hs (subset_tsupport _ hn))
      funext n
      by_cases hn : n = 0
      · subst n
        simp only [Set.setOf_true, MeasureTheory.Measure.restrict_univ]
        simpa [C, μ] using hcBad (g : Bool → ℂ) gf
      · have hno : (0 : ℤ) ≠ n := Ne.symm hn
        simp [C, hno])
  have hz : z ∈ (⊥ : Subalgebra ℂ (ℂ × ℂ)) := by simpa using h.2.2.2 ()
  obtain ⟨a,ha⟩ := Algebra.mem_bot.mp hz
  have a1 : a = 1 := congrArg Prod.fst ha
  have a2 : a = 0 := congrArg Prod.snd ha
  exact one_ne_zero (a1.symm.trans a2)
