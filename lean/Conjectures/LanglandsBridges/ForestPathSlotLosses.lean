import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel


private def fpPath {n : ℕ} (A : Finset (Fin n × Fin n)) : Prop :=
  (∃ h : Fin n → ℕ, ∀ p ∈ A, h p.1 < h p.2) ∧
  (∀ p ∈ A, ∀ q ∈ A, (p.1 = q.1 → p = q)) ∧
  (∀ p ∈ A, ∀ q ∈ A, (p.2 = q.2 → p = q))

private def fpSame {n g : ℕ} (site : Fin n → Fin g)
    (A : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ A, site p.1 = site p.2

private def fpIndep {n g : ℕ} (k : Type*) [Field k]
    (fixed : Bool) (site : Fin n → Fin g)
    (A : Finset (Fin n × Fin n)) : Prop :=
  ∀ y : Fin n × Fin n → k, ∃ x : Fin g → k,
    (∀ j : Fin g, (fixed = true → j.val = 0 → x j = 0)) ∧
    ∀ p ∈ A, x (site p.2) - x (site p.1) = y p

private theorem fpMinFiber {n g : ℕ} (site : Fin n → Fin g)
    (hs : Function.Surjective site) :
    ∃ first : Fin g → Fin n,
      (∀ j, site (first j) = j) ∧
      ∀ i, first (site i) ≤ i := by
  classical
  let F (j : Fin g) : Finset (Fin n) :=
    Finset.univ.filter (fun i => site i = j)
  have hF (j : Fin g) : (F j).Nonempty := by
    obtain ⟨i, hi⟩ := hs j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let first (j : Fin g) : Fin n := (F j).min' (hF j)
  have hfirst (j : Fin g) : first j ∈ F j :=
    Finset.min'_mem (F j) (hF j)
  refine ⟨first, ?_, ?_⟩
  · intro j
    exact (Finset.mem_filter.mp (hfirst j)).2
  · intro i
    exact Finset.min'_le (F (site i)) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

private theorem fpWithin {n g : ℕ} (site : Fin n → Fin g)
    (hs : Function.Surjective site) :
    ∃ A : Finset (Fin n × Fin n),
      fpPath A ∧ fpSame site A ∧ A.card = n - g := by
  classical
  obtain ⟨first, hfirst, hfirstle⟩ := fpMinFiber site hs
  have hfinj : Function.Injective first := by
    intro j j' h
    simpa only [hfirst] using congrArg site h
  let T : Finset (Fin n) := Finset.univ.image first
  let S : Finset (Fin n) := Finset.univ \ T
  have hT : T.card = g := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hfinj]
    simp
  have hS : S.card = n - g := by
    dsimp only [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), hT]
    simp
  have hlt (i : Fin n) (hi : i ∈ S) : first (site i) < i := by
    refine lt_of_le_of_ne (hfirstle i) ?_
    intro h
    have hm : i ∈ T := Finset.mem_image.mpr
      ⟨site i, Finset.mem_univ _, h⟩
    exact (Finset.mem_sdiff.mp hi).2 hm
  let P (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun j => site j = site i ∧ j < i)
  have hP (i : { x // x ∈ S }) : (P i.1).Nonempty := by
    refine ⟨first (site i.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨hfirst _, hlt i.1 i.2⟩
  let pred (i : { x // x ∈ S }) : Fin n := (P i.1).max' (hP i)
  have hpredmem (i : { x // x ∈ S }) : pred i ∈ P i.1 :=
    Finset.max'_mem (P i.1) (hP i)
  have hpred (i : { x // x ∈ S }) : site (pred i) = site i.1 ∧ pred i < i.1 :=
    (Finset.mem_filter.mp (hpredmem i)).2
  have hpredmax (i : { x // x ∈ S }) (j : Fin n)
      (hsite : site j = site i.1) (hji : j < i.1) :
      j ≤ pred i :=
    Finset.le_max' (P i.1) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsite, hji⟩)
  let f (i : { x // x ∈ S }) : Fin n × Fin n := (pred i, i.1)
  have hfin : Function.Injective f := by
    intro i j h
    exact Subtype.ext (congrArg Prod.snd h)
  let A := S.attach.image f
  have hcard : A.card = n - g := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ hfin]
    simpa using hS
  have hpath : fpPath A := by
    refine ⟨⟨fun i => i.val, ?_⟩, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      exact (hpred i).2
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
      change pred i = pred j at hpq
      have hsite : site i.1 = site j.1 :=
        (hpred i).1.symm.trans ((congrArg site hpq).trans (hpred j).1)
      have hij : i.1 = j.1 := by
        rcases lt_trichotomy i.1 j.1 with h | h | h
        · have hh := hpredmax j i.1 hsite h
          rw [← hpq] at hh
          exact False.elim ((not_lt_of_ge hh) (hpred i).2)
        · exact h
        · have hh := hpredmax i j.1 hsite.symm h
          rw [hpq] at hh
          exact False.elim ((not_lt_of_ge hh) (hpred j).2)
      have hij' : i = j := Subtype.ext hij
      rw [hij']
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
      change i.1 = j.1 at hpq
      rw [(Subtype.ext hpq : i = j)]
  have hsame : fpSame site A := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact (hpred i).1
  exact ⟨A, hpath, hsame, hcard⟩

private theorem fpAcross {n g : ℕ} (k : Type*) [Field k]
    (fixed : Bool) (site : Fin n → Fin g)
    (hs : Function.Surjective site) :
    ∃ B : Finset (Fin n × Fin n),
      fpPath B ∧ fpIndep k fixed site B ∧ B.card = g - 1 := by
  classical
  obtain ⟨first, hfirst, hfirstle⟩ := fpMinFiber site hs
  let lo (i : Fin (g-1)) : Fin g := ⟨i.val, by omega⟩
  let hi (i : Fin (g-1)) : Fin g := ⟨i.val + 1, by omega⟩
  let f (i : Fin (g-1)) : Fin n × Fin n := (first (lo i), first (hi i))
  have hleft : ∀ i, site (f i).1 = lo i := fun i => hfirst (lo i)
  have hright : ∀ i, site (f i).2 = hi i := fun i => hfirst (hi i)
  have hleftinj {i j : Fin (g - 1)} (h : (f i).1 = (f j).1) : i = j := by
    have hh : lo i = lo j := by
      simpa only [hleft] using congrArg site h
    apply Fin.ext
    have hh' : (lo i).val = (lo j).val := congrArg (fun z : Fin g => z.val) hh
    exact hh'
  have hrightinj {i j : Fin (g - 1)} (h : (f i).2 = (f j).2) : i = j := by
    have hh : hi i = hi j := by
      simpa only [hright] using congrArg site h
    apply Fin.ext
    have hh' := congrArg (fun z : Fin g => z.val) hh
    change i.val + 1 = j.val + 1 at hh'
    omega
  let B := Finset.univ.image f
  have hcard : B.card = g - 1 := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ (fun _ _ h => hleftinj (congrArg Prod.fst h))]
    simp
  have hpath : fpPath B := by
    refine ⟨⟨fun i => (site i).val, ?_⟩, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      change (site (f i).1).val < (site (f i).2).val
      rw [hleft, hright]
      change i.val < i.val + 1
      omega
    · intro p hp q hq h
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      rw [hleftinj h]
    · intro p hp q hq h
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      rw [hrightinj h]
  have hindep : fpIndep k fixed site B := by
    intro y
    let pre (j : Fin g) : Finset (Fin (g-1)) :=
      Finset.univ.filter (fun i => i.val < j.val)
    let x (j : Fin g) : k := (pre j).sum (fun i => y (f i))
    refine ⟨x, ?_, ?_⟩
    · intro j _ hj
      have he : pre j = ∅ := by
        ext i
        simp [pre, hj]
      simp [x, he]
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rw [hleft, hright]
      have he : pre (hi i) = insert i (pre (lo i)) := by
        ext j
        simp only [pre, hi, lo, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert]
        constructor
        · intro hh
          by_cases hji : j = i
          · exact Or.inl hji
          · right
            have hn : j.val ≠ i.val := fun h => hji (Fin.ext h)
            omega
        · intro hh
          rcases hh with h | h
          · rw [h]
            omega
          · omega
      have hnot : i ∉ pre (lo i) := by
        simp [pre, lo]
      change (pre (hi i)).sum _ - (pre (lo i)).sum _ = y (f i)
      rw [he, Finset.sum_insert hnot]
      abel
  exact ⟨B, hpath, hindep, hcard⟩

private theorem fpLinear {E : Type*} [Field E] {d u v : ℕ}
    (R : (Fin d → E) →ₗ[E] (Fin u → E))
    (C : (Fin v → E) →ₗ[E] (Fin d → E))
    (hR : ∃ l : (Fin u → E) →ₗ[E] (Fin d → E), l.comp R = LinearMap.id)
    (hC : ∃ l : (Fin d → E) →ₗ[E] (Fin v → E), C.comp l = LinearMap.id) :
    LinearMap.range (R.comp C) = LinearMap.range R ∧
      Module.finrank E ↥(LinearMap.range (R.comp C)) = d := by
  obtain ⟨l, hl⟩ := hR
  obtain ⟨q, hq⟩ := hC
  have hleft : Function.LeftInverse l R := by
    intro x
    have h := LinearMap.congr_fun hl x
    exact h
  have hright : Function.RightInverse q C := by
    intro x
    have h := LinearMap.congr_fun hq x
    exact h
  have hsurj := hright.surjective
  have hinj := hleft.injective
  have hrange : LinearMap.range (R.comp C) = LinearMap.range R := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨C y, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hsurj y
      exact ⟨z, by simpa only [LinearMap.comp_apply, hz]⟩
  refine ⟨hrange, ?_⟩
  rw [hrange]
  have hdim := (LinearEquiv.ofInjective R hinj).finrank_eq
  simpa using hdim.symm

private theorem fpMain
    (witness : Bool → Prop) (hw : ∀ b, witness b)
    (deg : (Fin 8 → ℤ) → ℤ) (mu : Fin 8 → ℤ)
    (hdeg : ∀ t : ℕ, deg (t • mu) = 6 * (t : ℤ))
    (k E : Type) [Field k] [CharP k 3] [Field E] [CharZero E]
    (n r : ℕ) (fixed : Bool) (hn : 0 < n)
    (site : Fin n → Fin (if fixed then r+1 else r))
    (hs : Function.Surjective site) :
    let g := if fixed then r+1 else r
    let a := n - g
    let b := g - 1
    let I := Fin n
    let Edge := Finset (I × I)
    (∃ A B : Edge, fpPath A ∧ fpSame site A ∧ A.card = a ∧
      fpPath B ∧ fpIndep k fixed site B ∧ B.card = b) ∧
    (fixed = true → a = n-r-1 ∧ b = r) ∧
    (fixed = false → a = n-r ∧ b = r-1) ∧
    (g = 1 → a = n-1) ∧ (g = n → b = n-1) ∧
    ∀ (kind : I → Bool) (d : ℕ) (u v : ℕ → ℕ),
      let V := fun l : ℕ => Fin l → E
      ∀ (R : ∀ s, V d →ₗ[E] V (u s)) (C : ∀ s, V (v s) →ₗ[E] V d),
        (∀ A : Edge, (fpPath A → fpSame site A → (∀ i, witness (kind i)) →
          ∀ s, (s ≤ A.card → ∃ l : V (u s) →ₗ[E] V d, l.comp (R s) = LinearMap.id))) →
        (∀ B : Edge, (fpPath B → fpIndep k fixed site B → (∀ i, witness (kind i)) →
          ∀ s, (s ≤ B.card → ∃ l : V d →ₗ[E] V (v s), (C s).comp l = LinearMap.id))) →
        (∀ s, (s ≤ a → ∃ l : V (u s) →ₗ[E] V d, l.comp (R s) = LinearMap.id)) ∧
        (∀ s, (s ≤ b → ∃ l : V d →ₗ[E] V (v s), (C s).comp l = LinearMap.id)) ∧
        (∀ s, (s ≤ min a b → LinearMap.range ((R s).comp (C s)) =
          LinearMap.range (R s) ∧
          Module.finrank E ↥(LinearMap.range ((R s).comp (C s))) = d)) ∧
        (fixed = true → n = 2*r+1 → (∀ i, kind i = false) →
          ∀ h : I → ℕ, (∀ i, 3 ≤ h i) →
            (∑ i, deg (h i • mu)) - (r : ℤ) =
              6 * (∑ i, (h i : ℤ)) - (r : ℤ) ∧
            LinearMap.range ((R r).comp (C r)) = LinearMap.range (R r) ∧
            Module.finrank E ↥(LinearMap.range ((R r).comp (C r))) = d) := by
  classical
  obtain ⟨A, hApath, hAsame, hAcard⟩ := fpWithin site hs
  obtain ⟨B, hBpath, hBindep, hBcard⟩ := fpAcross k fixed site hs
  dsimp only
  refine ⟨⟨A, B, hApath, hAsame, hAcard, hBpath, hBindep, hBcard⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hf
    simp [hf] <;> omega
  · intro hf
    simp [hf]
  · intro hg
    rw [hg]
  · intro hg
    rw [hg]
  · intro kind d u v R C hR hC
    have hkind : ∀ i, witness (kind i) := fun i => hw (kind i)
    have hL : ∀ s, s ≤ n - (if fixed then r+1 else r) →
        ∃ l : (Fin (u s) → E) →ₗ[E] (Fin d → E),
          l.comp (R s) = LinearMap.id := by
      intro s h
      exact hR A hApath hAsame hkind s (by simpa [hAcard] using h)
    have hQ : ∀ s, s ≤ (if fixed then r+1 else r) - 1 →
        ∃ l : (Fin d → E) →ₗ[E] (Fin (v s) → E),
          (C s).comp l = LinearMap.id := by
      intro s h
      exact hC B hBpath hBindep hkind s (by simpa [hBcard] using h)
    have hRange : ∀ s, s ≤ min (n - (if fixed then r+1 else r))
        ((if fixed then r+1 else r) - 1) →
        LinearMap.range ((R s).comp (C s)) = LinearMap.range (R s) ∧
        Module.finrank E ↥(LinearMap.range ((R s).comp (C s))) = d := by
      intro s h
      exact fpLinear (R s) (C s) (hL s (le_trans h (min_le_left _ _)))
        (hQ s (le_trans h (min_le_right _ _)))
    refine ⟨hL, hQ, hRange, ?_⟩
    intro hf hn' _ h _
    constructor
    · simp_rw [hdeg]
      rw [Finset.mul_sum]
    · apply hRange
      apply le_min <;> simp [hf, hn'] <;> omega

private abbrev fpW := Fin 8 → ℤ
private def fpE (i j : Fin 8) : ℤ := if i = j then 1 else 0
private def fpMu : fpW := fpE 6
private def fpNu : fpW := fpE 3
private def fpDeg (x : fpW) : ℤ :=
  12*x 0 + 6*x 1 + 8*x 2 + 4*x 3 + 10*x 4 + 8*x 5 + 6*x 6 + 3*x 7
private def fpRefl (x : fpW) (i : Fin 6) : fpW :=
  let j : Fin 8 := ⟨i.val, by omega⟩
  let row := ![(2 : ℕ) • fpE 0 - fpE 1 - fpE 2 - fpE 4, (2 : ℕ) • fpE 1 - fpE 0,
    (2 : ℕ) • fpE 2 - fpE 0 - fpE 3, (2 : ℕ) • fpE 3 - fpE 2,
    (2 : ℕ) • fpE 4 - fpE 0 - fpE 5, (2 : ℕ) • fpE 5 - fpE 4 - fpE 6]
  x - (x j) • row i
private def fpSlot (b : Bool) : fpW := if b then fpNu else fpE 5
private def fpOut (b : Bool) : fpW := if b then fpE 5 + fpMu else (3 : ℕ) • fpMu
private def fpTarget : fpW := fpNu + fpMu
private def fpWitness (b : Bool) : Prop :=
  (¬ (3 : ℤ) ∣ fpDeg (fpSlot b)) ∧
  (∀ x : fpW, fpDeg (x + fpOut b) = fpDeg x + fpDeg (fpSlot b) + fpDeg fpTarget) ∧
  ∃ w : List (Fin 6), fpSlot b + w.foldl fpRefl fpTarget = fpOut b

private theorem fpDegreeMu (t : ℕ) : fpDeg (t • fpMu) = 6 * (t : ℤ) := by
  norm_num [fpDeg, fpMu, fpE, Pi.smul_apply, nsmul_eq_mul] <;> ring

private theorem fpWitnessAll : ∀ b, fpWitness b := by
  intro b
  cases b
  · refine ⟨?_, ?_, [3,2,0,1,4,0,2,3,5,4,0,1,2,0,4,5], ?_⟩
    · decide
    · intro x
      norm_num [fpDeg, fpSlot, fpOut, fpMu, fpNu, fpE, fpTarget,
        Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] <;> ring
    · funext j
      fin_cases j <;> decide
  · refine ⟨?_, ?_, [3,2,0,1,4,0,2,3], ?_⟩
    · decide
    · intro x
      norm_num [fpDeg, fpSlot, fpOut, fpMu, fpNu, fpE, fpTarget,
        Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] <;> ring
    · funext j
      fin_cases j <;> decide

theorem Conjectures.LanglandsBridges.ForestPathSlotLosses : (by
  classical
  exact
    let W := Fin 8 → ℤ
    let e := fun i j : Fin 8 => if i = j then (1 : ℤ) else 0
    let μ := e 6
    let ν := e 3
    let deg := fun x : W =>
      12*x 0 + 6*x 1 + 8*x 2 + 4*x 3 + 10*x 4 + 8*x 5 + 6*x 6 + 3*x 7
    let refl := fun (x : W) (i : Fin 6) =>
      let j : Fin 8 := ⟨i.val, by omega⟩
      let row := ![(2 : ℕ) • e 0 - e 1 - e 2 - e 4, (2 : ℕ) • e 1 - e 0,
        (2 : ℕ) • e 2 - e 0 - e 3, (2 : ℕ) • e 3 - e 2, (2 : ℕ) • e 4 - e 0 - e 5,
        (2 : ℕ) • e 5 - e 4 - e 6]
      x - (x j) • row i
    let slot := fun b : Bool => if b then ν else e 5
    let out := fun b : Bool => if b then e 5 + μ else (3 : ℕ) • μ
    let target := ν + μ
    let witness := fun b : Bool =>
      (¬ (3 : ℤ) ∣ deg (slot b)) ∧
      (∀ x : W, deg (x + out b) = deg x + deg (slot b) + deg target) ∧
      ∃ w : List (Fin 6), slot b + w.foldl refl target = out b
    (∀ b, witness b) ∧
    ∀ (k E : Type) [Field k] [CharP k 3] [Field E] [CharZero E]
      (n r : ℕ) (fixed : Bool),
      let g := if fixed then r+1 else r
      let a := n - g
      let b := g - 1
      let I := Fin n
      let J := Fin g
      let Edge := Finset (I × I)
      0 < n → ∀ (site : I → J), Function.Surjective site →
      let path := fun (A : Edge) =>
        (∃ h : I → ℕ, ∀ p ∈ A, h p.1 < h p.2) ∧
        (∀ p ∈ A, ∀ q ∈ A, (p.1 = q.1 → p = q)) ∧
        (∀ p ∈ A, ∀ q ∈ A, (p.2 = q.2 → p = q))
      let same := fun A : Edge => ∀ p ∈ A, site p.1 = site p.2
      let indep := fun A : Edge =>
        ∀ y : I × I → k, ∃ x : J → k,
          (∀ j : J, (fixed = true → j.val = 0 → x j = 0)) ∧
          ∀ p ∈ A, x (site p.2) - x (site p.1) = y p
      (∃ A B : Edge, path A ∧ same A ∧ A.card = a ∧
        path B ∧ indep B ∧ B.card = b) ∧
      (fixed = true → a = n-r-1 ∧ b = r) ∧
      (fixed = false → a = n-r ∧ b = r-1) ∧
      (g = 1 → a = n-1) ∧ (g = n → b = n-1) ∧
      ∀ (kind : I → Bool) (d : ℕ) (u v : ℕ → ℕ),
        let V := fun l : ℕ => Fin l → E
        ∀ (R : ∀ s, V d →ₗ[E] V (u s)) (C : ∀ s, V (v s) →ₗ[E] V d),
          (∀ A : Edge, (path A → same A → (∀ i, witness (kind i)) →
            ∀ s, (s ≤ A.card → ∃ l : V (u s) →ₗ[E] V d, l.comp (R s) = LinearMap.id))) →
          (∀ B : Edge, (path B → indep B → (∀ i, witness (kind i)) →
            ∀ s, (s ≤ B.card → ∃ l : V d →ₗ[E] V (v s), (C s).comp l = LinearMap.id))) →
          (∀ s, (s ≤ a → ∃ l : V (u s) →ₗ[E] V d, l.comp (R s) = LinearMap.id)) ∧
          (∀ s, (s ≤ b → ∃ l : V d →ₗ[E] V (v s), (C s).comp l = LinearMap.id)) ∧
          (∀ s, (s ≤ min a b → LinearMap.range ((R s).comp (C s)) =
            LinearMap.range (R s) ∧
            Module.finrank E ↥(LinearMap.range ((R s).comp (C s))) = d)) ∧
          (fixed = true → n = 2*r+1 → (∀ i, kind i = false) →
            ∀ h : I → ℕ, (∀ i, 3 ≤ h i) →
              (∑ i, deg (h i • μ)) - (r : ℤ) =
                6 * (∑ i, (h i : ℤ)) - (r : ℤ) ∧
              LinearMap.range ((R r).comp (C r)) = LinearMap.range (R r) ∧
              Module.finrank E ↥(LinearMap.range ((R r).comp (C r))) = d)) := by
  classical
  refine ⟨fpWitnessAll, ?_⟩
  intro k E _ _ _ _ n r fixed
  dsimp only
  intro hn site hs
  exact fpMain fpWitness fpWitnessAll fpDeg fpMu fpDegreeMu k E n r fixed hn site hs
