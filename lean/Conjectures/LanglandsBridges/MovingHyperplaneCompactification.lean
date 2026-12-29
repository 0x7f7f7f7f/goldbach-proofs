import Mathlib

private theorem mhFibre : (by
  classical
  exact
    ∀ (q : ℕ), 0 < q → ∀ b : Fin q,
      let I := Fin q
      let J := Finset I × Option I
      let full : Finset I := Finset.univ
      let keep := fun (s : Finset I) (j : Option I) =>
        Option.elim j True (fun i => i ∈ s)
      let eqs := fun {R : Type} [CommRing R] (x : J → R) =>
        (∑ i : I, x (full, some i)) = 0 ∧
        (∀ s j, ¬ keep s j → x (s,j) = 0) ∧
        ∀ s t : Finset I, s ⊆ t → ∀ i j : Option I, keep s i → keep s j →
          x (s,i) * x (t,j) = x (s,j) * x (t,i)
      let norm := fun {R : Type} [CommRing R] (p : Finset I → Option I) (x : J → R) =>
        ∀ s, x (s,p s) = 1
      ∀ (k : Type) [Field k],
        let point := fun x : J → k => eqs x ∧ ∀ s : Finset I, ∃ i, x (s,i) ≠ 0
        let h : J := (full,none)
        let pole := fun (x : J → k) (i : I) => x ({i},none)
        let affine := fun (d : k) (μ r : I → k) (x : J → k) =>
          ∀ i, (μ i * r i - if i = b then d else 0) * pole x i = x ({i},some i)
        ∀ (d : k) (μ : I → k), (∀ i, μ i ≠ 0) →
          (∀ x : J → k, point x →
            ((x h = 0) ↔ ∃ i, pole x i = 0) ∧
            (x h ≠ 0 → ∃! r : I → k, (∑ i, μ i * r i) = d ∧ affine d μ r x)) ∧
          ∀ r : I → k, (∑ i, μ i * r i) = d →
            ∃! x : J → k, point x ∧ norm (fun _ => none) x ∧ affine d μ r x) := by
  classical
  intro q _ b I J full keep eqs norm k _ point h pole affine d μ hμ
  have row (x : J → k) (hx : point x) (i : I) (s : Finset I) (his : i ∈ s) :
      pole x i * x (s, some i) = x ({i}, some i) * x (s, none) :=
    hx.1.2.2 {i} s (Finset.singleton_subset_iff.mpr his) none (some i)
      trivial (Finset.mem_singleton_self i)
  constructor
  · intro x hx
    have hd (i : I) : pole x i * x (full, some i) = x ({i}, some i) * x h :=
      row x hx i full (Finset.mem_univ i)
    have iff0 : x h = 0 ↔ ∃ i, pole x i = 0 := by
      constructor
      · intro hz
        obtain ⟨_ | i, hi⟩ := hx.2 full
        · exact (hi hz).elim
        · exact ⟨i, (mul_eq_zero.mp ((hd i).trans (by rw [hz, mul_zero]))).resolve_right hi⟩
      · rintro ⟨i, hi⟩
        have hn : x ({i}, some i) ≠ 0 := by
          obtain ⟨_ | j, hj⟩ := hx.2 {i}
          · exact (hj hi).elim
          · have hji : j ∈ ({i} : Finset I) := by
              by_contra he
              exact hj (hx.1.2.1 {i} (some j) he)
            rwa [Finset.mem_singleton.mp hji] at hj
        exact (mul_eq_zero.mp ((hd i).symm.trans (by rw [hi, zero_mul]))).resolve_left hn
    refine ⟨iff0, ?_⟩
    intro hn
    let r : I → k := fun i => (x (full, some i) / x h + if i = b then d else 0) / μ i
    have mr (i : I) : μ i * r i = x (full, some i) / x h + if i = b then d else 0 :=
      mul_div_cancel₀ _ (hμ i)
    have ha : affine d μ r x := by
      intro i
      rw [mr, add_sub_cancel_right, div_mul_eq_mul_div, div_eq_iff hn, mul_comm]
      exact hd i
    refine ⟨r, ⟨?_, ha⟩, ?_⟩
    · simp_rw [mr]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, hx.1.1]
      simp
    · intro r' hr'
      funext i
      apply mul_left_cancel₀ (hμ i)
      have hp : pole x i ≠ 0 := fun hi => hn (iff0.mpr ⟨i, hi⟩)
      exact sub_left_inj.mp (mul_right_cancel₀ hp ((hr'.2 i).trans (ha i).symm))
  · intro r hr
    let a : I → k := fun i => μ i * r i - if i = b then d else 0
    let v : Option I → k := fun j => Option.elim j 1 a
    let x : J → k := fun p => if keep p.1 p.2 then v p.2 else 0
    have hv (s : Finset I) (j : Option I) (hj : keep s j) : x (s, j) = v j :=
      ite_eq_left hj
    have hm (s t : Finset I) (hst : s ⊆ t) (j : Option I) (hj : keep s j) : keep t j := by
      cases j with
      | none => trivial
      | some i => exact hst hj
    have hx : norm (fun _ => none) x := fun s => hv s none trivial
    have hi (i : I) (s : Finset I) (his : i ∈ s) : x (s, some i) = a i :=
      hv s (some i) his
    refine ⟨x, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, hx, ?_⟩, ?_⟩
    · simp_rw [fun i => hi i full (Finset.mem_univ i)]
      simp [a, Finset.sum_sub_distrib, hr]
    · intro s j hj
      exact ite_eq_right hj
    · intro s t hst i j hsi hsj
      rw [hv s i hsi, hv s j hsj, hv t i (hm s t hst i hsi), hv t j (hm s t hst j hsj)]
      exact mul_comm _ _
    · intro s
      exact ⟨none, by rw [hx s]; exact one_ne_zero⟩
    · intro i
      change a i * x ({i}, none) = _
      rw [hx {i}, mul_one, hi i _ (Finset.mem_singleton_self i)]
    · rintro y ⟨hy, hny, hay⟩
      funext ⟨s, j⟩
      cases j with
      | none => exact (hny s).trans (hx s).symm
      | some i =>
        by_cases his : i ∈ s
        · have hyi := row y hy i s his
          have hayi : a i * y ({i}, none) = y ({i}, some i) := hay i
          change y ({i}, none) * y (s, some i) = _ at hyi
          rw [hny {i}, one_mul, hny s, mul_one, ← hayi, hny {i}, mul_one] at hyi
          exact hyi.trans (hi i s his).symm
        · exact (hy.1.2.1 s (some i) his).trans (ite_eq_right (show ¬ keep s (some i) from his)).symm

namespace HypRows

abbrev Idx (I : Type) := Finset I × Option I

def keep {I : Type} (s : Finset I) (j : Option I) : Prop :=
  Option.elim j True (fun i => i ∈ s)

def Rows {I R : Type} [CommRing R] (T : Finset I) (x : Idx I → R) : Prop :=
  (∀ s ⊆ T, ∀ j, ¬ keep s j → x (s,j) = 0) ∧
  ∀ s t : Finset I, s ⊆ t → t ⊆ T → ∀ i j : Option I, keep s i → keep s j →
    x (s,i) * x (t,j) = x (s,j) * x (t,i)

def Norm {I R : Type} [CommRing R] (T : Finset I) (p : Finset I → Option I)
    (x : Idx I → R) : Prop := ∀ s ⊆ T, x (s,p s) = 1

def Law {I : Type} (T : Finset I) (p : Finset I → Option I) (f : I → Idx I)
    (Y : ∀ (R : Type) [CommRing R], (I → R) → Idx I → R) : Prop :=
  (∀ s ⊆ T, keep s (p s)) ∧
  (∀ i ∈ T, (f i).1 ⊆ T) ∧
  (∀ (R : Type) [CommRing R] (z : I → R),
    Rows T (Y R z) ∧ Norm T p (Y R z) ∧ (∀ i ∈ T, Y R z (f i) = z i) ∧
      ((∀ i ∈ T, z i = 1) → Y R z (T, none) = 1)) ∧
  (∀ (R : Type) [CommRing R] (y : Idx I → R), Rows T y → Norm T p y →
    ∀ z : I → R, (∀ i ∈ T, z i = y (f i)) → ∀ s ⊆ T, ∀ j, Y R z (s,j) = y (s,j)) ∧
  (∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (z : I → R)
    (w : I → S), (∀ i ∈ T, φ (z i) = w i) →
      ∀ s ⊆ T, ∀ j, φ (Y R z (s,j)) = Y S w (s,j))

end HypRows

namespace HypRows

variable {I : Type}

private theorem mhB_mono {s t : Finset I} (h : s ⊆ t) {j : Option I}
    (hj : keep s j) : keep t j := by
  cases j with
  | none => trivial
  | some i => exact h (show i ∈ s from hj)

private theorem mhB_restrict {R : Type} [CommRing R] {T U : Finset I}
    (h : U ⊆ T) {x : Idx I → R} (hx : Rows T x) : Rows U x :=
  ⟨fun s hs => hx.1 s (hs.trans h), fun s t hs ht => hx.2 s t hs (ht.trans h)⟩

private theorem mhB_nonzero {k : Type} [Field k] {T : Finset I} {x : Idx I → k}
    (hx : Rows T x) (hn : ∀ s ⊆ T, ∃ j, x (s,j) ≠ 0)
    {j : Option I} (hj : x (T,j) ≠ 0) {s : Finset I} (hs : s ⊆ T)
    (hjs : keep s j) : x (s,j) ≠ 0 := by
  obtain ⟨l, hl⟩ := hn s hs
  have hls : keep s l := by
    by_contra h
    exact hl (hx.1 s hs l h)
  have he := hx.2 s T hs (Finset.Subset.refl _) l j hls hjs
  intro hz
  rw [hz, zero_mul] at he
  exact mul_ne_zero hl hj he

private theorem mhB_plain (T : Finset I) : ∃ Y, Law T (fun _ => none)
    (fun i => (T, some i)) Y := by
  classical
  let Y : ∀ (R : Type) [CommRing R], (I → R) → Idx I → R :=
    fun R _ z q => if keep q.1 q.2 then Option.elim q.2 1 z else 0
  have yes (R : Type) [CommRing R] (z : I → R) {s : Finset I} {j : Option I}
      (h : keep s j) : Y R z (s,j) = Option.elim j 1 z := ite_eq_left h
  have no (R : Type) [CommRing R] (z : I → R) {s : Finset I} {j : Option I}
      (h : ¬ keep s j) : Y R z (s,j) = 0 := ite_eq_right h
  refine ⟨Y, fun _ _ => trivial, fun _ _ => Finset.Subset.refl T, ?_, ?_, ?_⟩
  · intro R _ z
    refine ⟨⟨fun _ _ _ h => no R z h, ?_⟩, ?_, ?_, ?_⟩
    · intro s t hst _ i j hi hj
      rw [yes R z hi, yes R z hj, yes R z (mhB_mono hst hi),
        yes R z (mhB_mono hst hj), mul_comm]
    · exact fun s _ => yes R z (s := s) (j := none) trivial
    · exact fun i hi => yes R z (s := T) (j := some i) hi
    · exact fun _ => yes R z (s := T) (j := none) trivial
  · intro R _ y hy hp z hz s hs j
    by_cases hj : keep s j
    · have he := hy.2 s T hs (Finset.Subset.refl _) j none hj trivial
      rw [hp T (Finset.Subset.refl _), hp s hs, mul_one, one_mul] at he
      rw [he, yes R z hj]
      cases j with
      | none => exact (hp T (Finset.Subset.refl _)).symm
      | some i => exact hz i (hs (show i ∈ s from hj))
    · rw [no R z hj, hy.1 s hs j hj]
  · intro R S _ _ φ z w h s hs j
    by_cases hj : keep s j
    · rw [yes R z hj, yes S w hj]
      cases j with
      | none => exact map_one φ
      | some i => exact h i (hs (show i ∈ s from hj))
    · rw [no R z hj, no S w hj, map_zero]

end HypRows

namespace HypRows

private theorem mhB_insert {I : Type} [DecidableEq I] {T : Finset I} {i : I} (hi : i ∈ T)
    {p : Finset I → Option I} {f : I → Idx I}
    {Y : ∀ (R : Type) [CommRing R], (I → R) → Idx I → R}
    (h : Law (T.erase i) p f Y) :
    ∃ f' Y', Law T (fun s => if i ∈ s then some i else p s) f' Y' := by
  classical
  let U := T.erase i
  have hu : U ⊆ T := Finset.erase_subset _ _
  have hiu : i ∉ U := Finset.notMem_erase _ _
  have sub {s : Finset I} (hs : s ⊆ T) (his : i ∉ s) : s ⊆ U := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun he => his (he ▸ hj), hs hj⟩
  have ok {j : Option I} (hj : keep T j) (he : j ≠ some i) : keep U j := by
    cases j with
    | none => trivial
    | some a => exact Finset.mem_erase.mpr ⟨fun e => he (congrArg some e), hj⟩
  have ne {s : Finset I} (his : i ∉ s) {j : Option I} (hj : keep s j) : j ≠ some i := by
    rintro rfl
    exact his hj
  obtain ⟨hp, hf, hmake, hinv, hnat⟩ := h
  have hpU : keep U (p U) := hp U (Finset.Subset.refl _)
  have hpn := ne hiu hpU
  let f' := fun j : I => if j = i then (T, p U) else f j
  have hfi : f' i = (T,p U) := by simp [f']
  have hfu {j : I} (hj : j ∈ U) : f' j = f j :=
    ite_eq_right (Finset.mem_erase.mp hj).1
  let Y' : ∀ (R : Type) [CommRing R], (I → R) → Idx I → R := fun R _ z q =>
    if i ∈ q.1 then
      if q.2 = some i then 1 else if keep q.1 q.2 then z i * Y R z (U,q.2) else 0
    else Y R z q
  have old (R : Type) [CommRing R] (z : I → R) {s : Finset I}
      (his : i ∉ s) (j : Option I) : Y' R z (s,j) = Y R z (s,j) := ite_eq_right his
  have row (R : Type) [CommRing R] (z : I → R) {s : Finset I}
      (his : i ∈ s) {j : Option I} (hj : keep s j) :
      Y' R z (s,j) = if j = some i then 1 else z i * Y R z (U,j) := by
    simp [Y', his, hj]
  have drop (R : Type) [CommRing R] (z : I → R) {s : Finset I}
      (his : i ∈ s) {j : Option I} (hj : ¬keep s j) : Y' R z (s,j) = 0 := by
    have he : j ≠ some i := by rintro rfl; exact hj his
    simp [Y', his, he, hj]
  refine ⟨f', Y', ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    dsimp only
    split
    · exact ‹i ∈ s›
    · exact hp s (sub hs ‹i ∉ s›)
  · intro j hj
    by_cases he : j = i
    · subst j
      rw [hfi]
    · have hju : j ∈ U := Finset.mem_erase.mpr ⟨he, hj⟩
      rw [hfu hju]
      exact (hf j hju).trans hu
  · intro R _ z
    obtain ⟨hr, hn, hz, ho⟩ := hmake R z
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro s hs j hj
      by_cases his : i ∈ s
      · exact drop R z his hj
      · rw [old R z his]
        exact hr.1 s (sub hs his) j hj
    · intro s t hst ht j l hj hl
      by_cases hit : i ∈ t
      · by_cases his : i ∈ s
        · rw [row R z his hj, row R z his hl, row R z hit (mhB_mono hst hj),
            row R z hit (mhB_mono hst hl), mul_comm]
        · rw [old R z his, old R z his, row R z hit (mhB_mono hst hj),
            row R z hit (mhB_mono hst hl), ite_eq_right (ne his hj),
            ite_eq_right (ne his hl), mul_left_comm, mul_left_comm (Y R z (s,l)),
            hr.2 s U (sub (hst.trans ht) his) (Finset.Subset.refl _) j l hj hl]
      · have his : i ∉ s := fun h' => hit (hst h')
        rw [old R z his, old R z his, old R z hit, old R z hit]
        exact hr.2 s t hst (sub ht hit) j l hj hl
    · intro s hs
      dsimp only
      by_cases his : i ∈ s
      · rw [ite_eq_left his, row R z his (j := some i) his, ite_eq_left rfl]
      · rw [ite_eq_right his, old R z his]
        exact hn s (sub hs his)
    · intro j hj
      by_cases he : j = i
      · subst j
        rw [hfi, row R z hi (mhB_mono hu hpU), ite_eq_right hpn,
          hn U (Finset.Subset.refl _), mul_one]
      · have hju : j ∈ U := Finset.mem_erase.mpr ⟨he, hj⟩
        have hfj : i ∉ (f j).1 := fun hv => hiu (hf j hju hv)
        rw [hfu hju]
        exact (old R z hfj (f j).2).trans (hz j hju)
    · intro h₁
      rw [row R z hi (j := none) trivial, ite_eq_right (by simp), h₁ i hi, one_mul]
      exact ho (fun j hj => h₁ j (hu hj))
  · intro R _ y hy hy' z hz s hs j
    have hn (t : Finset I) (ht : t ⊆ U) : y (t, p t) = 1 := by
      have hit : i ∉ t := fun h' => hiu (ht h')
      simpa only [ite_eq_right hit] using hy' t (ht.trans hu)
    have hyi (t : Finset I) (ht : t ⊆ T) (hit : i ∈ t) : y (t, some i) = 1 := by
      simpa only [ite_eq_left hit] using hy' t ht
    have hzU (l : I) (hl : l ∈ U) : z l = y (f l) := by rw [hz l (hu hl), hfu hl]
    have back := hinv R y (mhB_restrict hu hy) hn z hzU
    by_cases his : i ∈ s
    · by_cases hj : keep s j
      · rw [row R z his hj]
        by_cases he : j = some i
        · rw [ite_eq_left he, he, hyi s hs his]
        · have hjs := hy.2 s T hs (Finset.Subset.refl _) j (some i) hj his
          rw [hyi T (Finset.Subset.refl _) hi, hyi s hs his, mul_one, one_mul] at hjs
          have hju := hy.2 U T hu (Finset.Subset.refl _) (p U) j hpU (ok (mhB_mono hs hj) he)
          rw [hn U (Finset.Subset.refl _), one_mul] at hju
          rw [ite_eq_right he, hz i hi, hfi, back U (Finset.Subset.refl _) j, hjs, hju, mul_comm]
      · rw [drop R z his hj, hy.1 s hs j hj]
    · rw [old R z his]
      exact back s (sub hs his) j
  · intro R S _ _ φ z w hφ s hs j
    have prev := hnat R S φ z w (fun l hl => hφ l (hu hl))
    by_cases his : i ∈ s
    · by_cases hj : keep s j
      · rw [row R z his hj, row S w his hj]
        split
        · exact map_one _
        · rw [map_mul, hφ i hi, prev U (Finset.Subset.refl _)]
      · rw [drop R z his hj, drop S w his hj, map_zero]
    · rw [old R z his, old S w his]
      exact prev s (sub hs his) j

end HypRows

open HypRows in
private theorem mhFree {I k : Type} [DecidableEq I] [Field k] (T : Finset I) (x : Idx I → k)
    (hx : Rows T x) (hn : ∀ s ⊆ T, ∃ j, x (s,j) ≠ 0) :
    ∃ (p : Finset I → Option I) (f : I → Idx I)
      (Y : ∀ (R : Type) [CommRing R], (I → R) → Idx I → R),
      (∀ s ⊆ T, x (s,p s) ≠ 0) ∧ Law T p f Y := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : x (T,none) ≠ 0
    · obtain ⟨Y, hY⟩ := mhB_plain T
      exact ⟨_, _, Y, fun _ hs => mhB_nonzero hx hn ht hs trivial, hY⟩
    obtain ⟨j, hj⟩ := hn T (Finset.Subset.refl _)
    cases j with
    | none => contradiction
    | some i =>
      have hi : i ∈ T := by
        by_contra hi
        exact hj (hx.1 T (Finset.Subset.refl _) (some i) hi)
      have hu := Finset.erase_subset i T
      obtain ⟨p, f, Y, hp, h⟩ := ih (T.erase i) (Finset.erase_ssubset hi)
        (mhB_restrict hu hx) (fun s hs => hn s (hs.trans hu))
      obtain ⟨f', Y', hl⟩ := mhB_insert hi h
      refine ⟨_, _, _, ?_, hl⟩
      intro s hs
      split
      · exact mhB_nonzero hx hn hj hs ‹i ∈ s›
      · apply hp
        intro a ha
        exact Finset.mem_erase.mpr ⟨fun he => ‹i ∉ s› (he ▸ ha), hs ha⟩
namespace HypRows

def Good {I R : Type} [Fintype I] [CommRing R] (x : Idx I → R) : Prop :=
  (∑ i : I, x (Finset.univ, some i)) = 0 ∧
  (∀ s j, ¬ keep s j → x (s,j) = 0) ∧
  ∀ s t : Finset I, s ⊆ t → ∀ i j : Option I, keep s i → keep s j →
    x (s,i) * x (t,j) = x (s,j) * x (t,i)

def Normal {I R : Type} [CommRing R] (p : Finset I → Option I) (y : Idx I → R) : Prop :=
  ∀ s, y (s,p s) = 1

def Chart {I : Type} [Fintype I] (T : Finset I) (p : Finset I → Option I)
    (a : Idx I) (f : I → Idx I)
    (Y : ∀ (R : Type) [CommRing R], (I → R) → R → Idx I → R)
    (B H : ∀ (R : Type) [CommRing R], (I → R) → R) : Prop :=
  (∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (z : I → R) (w : I → S),
    (∀ i ∈ T, φ (z i) = w i) →
    φ (B R z) = B S w ∧ φ (H R z) = H S w ∧
      ∀ u j, φ (Y R z u j) = Y S w (φ u) j) ∧
  (∀ (R : Type) [CommRing R] (y : Idx I → R) (u : R), Good y → Normal p y →
    u * y a = 1 → ∀ z : I → R, (∀ i ∈ T, z i = y (f i)) →
      B R z = y a ∧ Y R z u = y) ∧
  (∀ (R : Type) [CommRing R] (z : I → R) (u : R), u * B R z = 1 →
    Good (Y R z u) ∧ Normal p (Y R z u) ∧ Y R z u a = B R z ∧
    Y R z u (Finset.univ,none) = H R z ∧ ∀ i ∈ T, Y R z u (f i) = z i)

def ExistsChart {I k : Type} [Fintype I] [Field k] (T : Finset I) (x : Idx I → k) : Prop :=
  ∃ (p : Finset I → Option I) (a : Idx I) (f : I → Idx I)
    (Y : ∀ (R : Type) [CommRing R], (I → R) → R → Idx I → R)
    (B H : ∀ (R : Type) [CommRing R], (I → R) → R),
    (∀ s, x (s,p s) ≠ 0) ∧ x a ≠ 0 ∧ (∃ z, B k z ≠ 0) ∧ (∃ z, H k z ≠ 0) ∧
    Chart T p a f Y B H

end HypRows

open HypRows MvPolynomial in
private theorem mhPoly {q : ℕ} {k : Type} [Field k] (T : Finset (Fin q)) (hT : T.card = q-1)
    (x : Idx (Fin q) → k) (hc : ExistsChart T x) :
    let I := Fin q
    let J := Idx I
    let h : J := (Finset.univ,none)
    ∃ (p : Finset I → Option I) (a : J)
            (F : Fin (q-1) → MvPolynomial (Option J) ℤ)
            (G : J → MvPolynomial (Option (Fin (q-1))) ℤ)
            (B H : MvPolynomial (Fin (q-1)) ℤ),
            (∀ s, x (s,p s) ≠ 0) ∧ x a ≠ 0 ∧
            MvPolynomial.map (Int.castRingHom k) (B * H) ≠ 0 ∧
            ∀ (R : Type) [CommRing R],
              let f := fun (y : J → R) (u : R) i =>
                MvPolynomial.eval₂ (Int.castRingHom R) (fun o => Option.elim o u y) (F i)
              let g := fun (z : Fin (q-1) → R) (u : R) j =>
                MvPolynomial.eval₂ (Int.castRingHom R) (fun o => Option.elim o u z) (G j)
              let ev := fun (z : Fin (q-1) → R) => MvPolynomial.eval₂ (Int.castRingHom R) z
              (∀ (y : J → R) (u : R), Good y → Normal p y → u * y a = 1 →
                ev (f y u) B = y a ∧ g (f y u) u = y) ∧
              (∀ (z : Fin (q-1) → R) (u : R), u * ev z B = 1 →
                Good (g z u) ∧ Normal p (g z u) ∧ g z u a = ev z B ∧
                g z u h = ev z H ∧ f (g z u) u = z) := by
  classical
  intro I J h
  obtain ⟨p,a,f,Y,B,H,hp,ha,⟨zb,hb⟩,⟨zh,hh⟩,hnat,hinv,hout⟩ := hc
  let e : Fin (q-1) ≃ ↥T := (Finset.equivFinOfCardEq hT).symm
  let extZ (R : Type) [Zero R] (z : Fin (q-1) → R) (i : Fin q) :=
    if hi : i ∈ T then z (e.symm ⟨i,hi⟩) else 0
  have he (R : Type) [Zero R] (z : Fin (q-1) → R) (i : Fin (q-1)) :
      extZ R z (e i).val = z i := by
    simp [extZ, (e i).property]
  let P := MvPolynomial (Fin (q-1)) ℤ
  let Q := MvPolynomial (Option (Fin (q-1))) ℤ
  let F (i : Fin (q-1)) : MvPolynomial (Option J) ℤ := X (some (f (e i).val))
  let G (j : J) := Y Q (extZ Q (fun i => X (some i))) (X none) j
  let Bp := B P (extZ P X)
  let Hp := H P (extZ P X)
  have evBH (R : Type) [CommRing R] (z : Fin (q-1) → R) (w : Fin q → R)
      (hw : ∀ i, w (e i).val = z i) :
      eval₂ (Int.castRingHom R) z Bp = B R w ∧ eval₂ (Int.castRingHom R) z Hp = H R w := by
    have hz : ∀ i ∈ T, eval₂Hom (Int.castRingHom R) z (extZ P X i) = w i := by
      intro i hi
      rw [show extZ P X i = X (e.symm ⟨i,hi⟩) from dite_eq_left hi, eval₂Hom_X']
      simpa using (hw (e.symm ⟨i,hi⟩)).symm
    have hn := hnat P R (eval₂Hom (Int.castRingHom R) z) (extZ P X) w hz
    exact ⟨hn.1, hn.2.1⟩
  refine ⟨p,a,F,G,Bp,Hp,hp,ha,?_,?_⟩
  · rw [map_mul]
    apply mul_ne_zero
    · intro hz
      have hval := (evBH k (fun i => zb (e i).val) zb (fun _ => rfl)).1
      rw [eval₂_eq_eval_map, hz, map_zero] at hval
      exact hb hval.symm
    · intro hz
      have hval := (evBH k (fun i => zh (e i).val) zh (fun _ => rfl)).2
      rw [eval₂_eq_eval_map, hz, map_zero] at hval
      exact hh hval.symm
  intro R instR read write ev
  have hread (y : J → R) (u : R) (i : Fin (q-1)) : read y u i = y (f (e i).val) :=
    eval₂_X (Int.castRingHom R) (fun o => Option.elim o u y) (some (f (e i).val))
  have hwrite (z : Fin (q-1) → R) (u : R) : write z u = Y R (extZ R z) u := by
    let φ := eval₂Hom (Int.castRingHom R) (fun o => Option.elim o u z)
    have hz : ∀ i ∈ T, φ (extZ Q (fun j => X (some j)) i) = extZ R z i := by
      intro i hi
      simp [φ, extZ, hi, Option.elim]
    funext j
    have hn := (hnat Q R φ (extZ Q (fun i => X (some i))) (extZ R z) hz).2.2 (X none) j
    rw [show φ (X none) = u from eval₂Hom_X' _ _ none] at hn
    exact hn
  constructor
  · intro y u hy hn hu
    have hw : ∀ i ∈ T, extZ R (read y u) i = y (f i) := by
      intro i hi
      simp [extZ, hi, hread]
    have hr := hinv R y u hy hn hu _ hw
    rw [hwrite]
    exact ⟨(evBH R _ _ (he R (read y u))).1.trans hr.1, hr.2⟩
  · intro z u hu
    have hval : ev z Bp = B R (extZ R z) ∧ ev z Hp = H R (extZ R z) :=
      evBH R _ _ (he R z)
    rw [hval.1] at hu
    obtain ⟨hy,hn,ha',hh',hf⟩ := hout R (extZ R z) u hu
    rw [hwrite, hval.1, hval.2]
    refine ⟨hy,hn,ha',hh',?_⟩
    funext i
    rw [hread, hf _ (e i).property, he]

open HypRows in
private theorem mhAffine {I k : Type} [Fintype I] [DecidableEq I] [Field k]
    (b : I) (x : Idx I → k) (hx : Good x) (hn : ∀ s, ∃ j, x (s,j) ≠ 0)
    (h0 : x (Finset.univ,none) ≠ 0) : ExistsChart (Finset.univ.erase b) x := by
  classical
  let U : Finset I := Finset.univ
  let T := U.erase b
  let p : Finset I → Option I := fun _ => none
  let a : Idx I := (U, none)
  let f : I → Idx I := fun i => (U, some i)
  let B : ∀ (R : Type) [CommRing R], (I → R) → R := fun _ _ _ => 1
  let v : ∀ (R : Type) [CommRing R], (I → R) → Option I → R :=
    fun _ _ z j => Option.elim j 1 (fun i => if i = b then -(∑ l ∈ T, z l) else z i)
  let Y : ∀ (R : Type) [CommRing R], (I → R) → R → Idx I → R :=
    fun R _ z _ t => if keep t.1 t.2 then v R z t.2 else 0
  have hkp (s : Finset I) : keep s none := trivial
  have hkt (s t : Finset I) (hst : s ⊆ t) (j : Option I) (hj : keep s j) : keep t j := by
    cases j with
    | none => trivial
    | some i => exact hst hj
  have hp (s : Finset I) : x (s,p s) ≠ 0 := by
    obtain ⟨j,hj⟩ := hn s
    have hj' : keep s j := by
      by_contra hn'
      exact hj (hx.2.1 s j hn')
    have he := hx.2.2 s U (Finset.subset_univ _) none j (hkp s) hj'
    intro hz
    change x (s,none) = 0 at hz
    rw [hz, zero_mul] at he
    exact (mul_ne_zero hj h0) he.symm
  have hY (R : Type) [CommRing R] (z : I → R) (u : R)
      (s : Finset I) (j : Option I) (hj : keep s j) : Y R z u (s,j) = v R z j :=
    ite_eq_left hj
  have hN (R : Type) [CommRing R] (z : I → R) (u : R) (s : Finset I) :
      Y R z u (s,none) = 1 := hY R z u s none (hkp s)
  have hV (R : Type) [CommRing R] (z : I → R) (i : I) (hi : i ∈ T) :
      v R z (some i) = z i := ite_eq_right (Finset.mem_erase.mp hi).1
  have hU (i : I) : keep U (some i) := Finset.mem_univ i
  refine ⟨p, a, f, Y, B, B, hp, h0, ⟨0, one_ne_zero⟩, ⟨0, one_ne_zero⟩, ?_, ?_, ?_⟩
  · intro R S _ _ φ z w hw
    refine ⟨map_one φ, map_one φ, ?_⟩
    rintro u ⟨s,j⟩
    by_cases hj : keep s j
    · rw [hY R z u s j hj, hY S w (φ u) s j hj]
      cases j with
      | none => exact map_one φ
      | some i =>
        by_cases h : i = b
        · subst i
          have hs : (∑ l ∈ T, φ (z l)) = ∑ l ∈ T, w l := Finset.sum_congr rfl hw
          simp [v, map_sum, hs]
        · have hi : i ∈ T := Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩
          rw [hV R z i hi, hV S w i hi, hw i hi]
    · simp [Y, hj]
  · intro R _ y u hy hny _ z hz
    have hv (j : Option I) : v R z j = y (U,j) := by
      cases j with
      | none => exact (hny U).symm
      | some i =>
        by_cases h : i = b
        · subst i
          have hs : (∑ l ∈ T, z l) = ∑ l ∈ T, y (U, some l) := Finset.sum_congr rfl hz
          have he : y (U, some b) + (∑ l ∈ T, y (U, some l)) = 0 :=
            (Finset.add_sum_erase U (fun i => y (U, some i)) (Finset.mem_univ b)).trans hy.1
          simp [v, hs, eq_neg_of_add_eq_zero_left he]
        · have hi : i ∈ T := Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩
          exact (hV R z i hi).trans (hz i hi)
    refine ⟨(hny U).symm, ?_⟩
    funext ⟨s,j⟩
    by_cases hj : keep s j
    · have he := hy.2.2 s U (Finset.subset_univ _) none j (hkp s) hj
      change ∀ t, y (t,none) = 1 at hny
      rw [hny s, one_mul, hny U, mul_one] at he
      exact (hY R z u s j hj).trans ((hv j).trans he)
    · exact (ite_eq_right hj).trans (hy.2.1 s j hj).symm
  · intro R _ z u _
    refine ⟨⟨?_, ?_, ?_⟩, hN R z u, hN R z u U, hN R z u U, ?_⟩
    · change (∑ i : I, Y R z u (U, some i)) = 0
      simp_rw [fun i => hY R z u U (some i) (hU i)]
      rw [← Finset.add_sum_erase U _ (Finset.mem_univ b)]
      have hs : (∑ i ∈ T, v R z (some i)) = ∑ i ∈ T, z i := Finset.sum_congr rfl (hV R z)
      rw [hs]
      simp [v]
    · intro s j hj
      exact ite_eq_right hj
    · intro s t hst i j hi hj
      rw [hY R z u s i hi, hY R z u s j hj, hY R z u t i (hkt s t hst i hi),
        hY R z u t j (hkt s t hst j hj)]
      exact mul_comm _ _
    · intro i hi
      exact (hY R z u U (some i) (hU i)).trans (hV R z i hi)

namespace HypRows

variable {I k R : Type} [Fintype I] [DecidableEq I] [Field k] [CommRing R]

private def restSet (i j : I) := (Finset.univ.erase i).erase j

private def polePivot (i j : I) (p : Finset I → Option I) (s : Finset I) : Option I :=
  if s ⊆ restSet i j then p s else if i ∈ s then some i else some j

private def poleRead (i j : I) (p : Finset I → Option I) (f : I → Idx I) (t : I) : Idx I :=
  if t = j then (Finset.univ, p (restSet i j)) else f t

private def poleB (i j : I) (c : R) (v : Idx I → R) : R :=
  -1 - c * ∑ t ∈ restSet i j, v (restSet i j, some t)

private def poleTop (i j : I) (c : R) (v : Idx I → R) (o : Option I) : R :=
  if o = some i then 1 else if o = some j then poleB i j c v else c * v (restSet i j,o)

open scoped Classical in
private noncomputable def poleOut (i j : I) (c u : R) (v : Idx I → R) (d : Idx I) : R :=
  if d.1 ⊆ restSet i j then v d else
  if keep d.1 d.2 then (if i ∈ d.1 then 1 else u) * poleTop i j c v d.2 else 0

omit [Fintype I] [DecidableEq I] in
private theorem keep_incl {s t : Finset I} (h : s ⊆ t) {o : Option I}
    (ho : keep s o) : keep t o := by
  cases o with
  | none => exact True.intro
  | some a => exact h (show a ∈ s from ho)

private theorem rest_sub {s : Finset I} {i j : I} (hi : i ∉ s) (hj : j ∉ s) : s ⊆ restSet i j := by
  intro t ht
  simp only [restSet, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨ne_of_mem_of_not_mem ht hj, ne_of_mem_of_not_mem ht hi⟩

private theorem full_big (i j : I) : ¬ (Finset.univ : Finset I) ⊆ restSet i j := by
  intro h
  have hj := h (Finset.mem_univ j)
  exact Finset.notMem_erase _ _ hj

private theorem poleTop_rest {i j : I} (c : R) (v : Idx I → R) {o : Option I}
    (ho : keep (restSet i j) o) : poleTop i j c v o = c * v (restSet i j,o) := by
  unfold poleTop
  have hi : o ≠ some i := by
    rintro rfl
    exact Finset.notMem_erase _ _ (Finset.mem_erase.mp (show i ∈ restSet i j from ho)).2
  have hj : o ≠ some j := by
    rintro rfl
    exact Finset.notMem_erase _ _ (show j ∈ restSet i j from ho)
  rw [ite_eq_right hi, ite_eq_right hj]

private theorem poleOut_big {i j : I} {s : Finset I} (c u : R) (v : Idx I → R)
    (hs : ¬s ⊆ restSet i j) {o : Option I} (ho : keep s o) :
    poleOut i j c u v (s,o) = (if i ∈ s then 1 else u) * poleTop i j c v o := by
  simp only [poleOut, hs, ho, ite_true, ite_false]

private theorem poleOut_full (i j : I) (c u : R) (v : Idx I → R) (o : Option I) :
    poleOut i j c u v (Finset.univ,o) = poleTop i j c v o := by
  have h : keep Finset.univ o := by cases o <;> simp [keep]
  rw [poleOut_big _ _ _ (full_big i j) h, ite_eq_left (Finset.mem_univ i), one_mul]

private theorem poleTop_sum {i j : I} (hj : j ≠ i) (c : R) (v : Idx I → R) :
    ∑ t : I, poleTop i j c v (some t) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [hj])]
  have hr : (∑ t ∈ restSet i j, poleTop i j c v (some t)) =
      c * ∑ t ∈ restSet i j, v (restSet i j,some t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ ht => poleTop_rest c v ht)
  change poleTop i j c v (some i) + (poleTop i j c v (some j) +
    (∑ t ∈ restSet i j, poleTop i j c v (some t))) = 0
  rw [hr]
  simp [poleTop, hj, poleB]

private theorem poleOut_good {i j : I} (hj : j ≠ i) (c u : R) (v : Idx I → R)
    (hv : Rows (restSet i j) v) : Good (poleOut i j c u v) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [poleOut_full]
    exact poleTop_sum hj c v
  · intro s o ho
    by_cases hs : s ⊆ restSet i j
    · simp only [poleOut, hs, ite_true]
      exact hv.1 s hs o ho
    · simp only [poleOut, hs, ho, ite_false]
  · intro s t hst a b ha hb
    have ha' := keep_incl hst ha
    have hb' := keep_incl hst hb
    by_cases ht : t ⊆ restSet i j
    · have hs := hst.trans ht
      simp only [poleOut, ht, hs, ite_true]
      exact hv.2 s t hst ht a b ha hb
    rw [poleOut_big c u v ht ha', poleOut_big c u v ht hb']
    by_cases hs : s ⊆ restSet i j
    · rw [poleTop_rest c v (keep_incl hs ha), poleTop_rest c v (keep_incl hs hb)]
      simp only [poleOut, hs, ite_true]
      linear_combination ((if i ∈ t then 1 else u) * c) * hv.2 s _ hs (Finset.Subset.refl _) a b ha hb
    · rw [poleOut_big c u v hs ha, poleOut_big c u v hs hb]
      ring

private theorem poleOut_norm {i j : I} (hj : j ≠ i) (c u : R) (v : Idx I → R)
    (p : Finset I → Option I) (hn : Norm (restSet i j) p v) (hu : u * poleB i j c v = 1) :
    Normal (polePivot i j p) (poleOut i j c u v) := by
  intro s
  by_cases hs : s ⊆ restSet i j
  · simp only [polePivot, poleOut, hs, ite_true]
    exact hn s hs
  · simp only [polePivot, hs, ite_false]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, poleOut_big c u v hs (show keep s (some i) from hi)]
      simp [poleTop, hi]
    · have hj' : j ∈ s := by by_contra h; exact hs (rest_sub hi h)
      rw [ite_eq_right hi, poleOut_big c u v hs (show keep s (some j) from hj')]
      simpa [hi, poleTop, hj] using hu

private theorem poleNat {i j : I} {S : Type} [CommRing S] (φ : R →+* S) (c : R) (d : S)
    (v : Idx I → R) (w : Idx I → S) (h : φ c = d)
    (hv : ∀ s ⊆ restSet i j, ∀ o, φ (v (s,o)) = w (s,o)) :
    φ (poleB i j c v) = poleB i j d w ∧ φ (c * v (restSet i j,none)) = d * w (restSet i j,none) ∧
    ∀ u a, φ (poleOut i j c u v a) = poleOut i j d (φ u) w a := by
  have hB : φ (poleB i j c v) = poleB i j d w := by
    simp only [poleB, map_sub, map_neg, map_one, map_mul, map_sum, h, hv _ (Finset.Subset.refl _)]
  refine ⟨hB, by rw [map_mul, h, hv _ (Finset.Subset.refl _)], ?_⟩
  rintro u ⟨s,o⟩
  by_cases hs : s ⊆ restSet i j
  · simp only [poleOut, hs, ite_true, hv _ hs]
  by_cases ho : keep s o
  · rw [poleOut_big _ _ _ hs ho, poleOut_big _ _ _ hs ho]
    simp only [map_mul, apply_ite φ, map_one, poleTop, hB, h, hv _ (Finset.Subset.refl _)]
  · simp only [poleOut, hs, ho, ite_false, map_zero]

private theorem polePair {I k : Type} [Fintype I] [DecidableEq I] [Field k]
    (x : Idx I → k) (hx : Good x) (hn : ∀ s, ∃ j, x (s,j) ≠ 0)
    (h0 : x (Finset.univ,none) = 0) :
    ∃ i j : I, j ≠ i ∧ x (Finset.univ,some i) ≠ 0 ∧ x (Finset.univ,some j) ≠ 0 := by
  obtain ⟨_ | i, hi⟩ := hn Finset.univ
  · exact (hi h0).elim
  by_contra! h
  apply hi
  have hsum := hx.1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hji => h i j hji hi)] at hsum
  exact hsum

private theorem poleRec {i j : I} (hj : j ≠ i) (p : Finset I → Option I)
    (hp : keep (restSet i j) (p (restSet i j))) (y v : Idx I → R)
    (hy : Good y) (hn : Normal (polePivot i j p) y) (u : R)
    (hu : u * y (Finset.univ,some j) = 1) (c : R) (hc : c = y (Finset.univ,p (restSet i j)))
    (hv : ∀ s ⊆ restSet i j, ∀ o, v (s,o) = y (s,o)) :
    poleB i j c v = y (Finset.univ,some j) ∧ poleOut i j c u v = y := by
  have h1 : y (Finset.univ,some i) = 1 := by
    simpa only [polePivot, full_big i j, ite_false, Finset.mem_univ, ite_true] using hn Finset.univ
  have h2 : y (restSet i j,p (restSet i j)) = 1 := by
    simpa only [polePivot, Finset.Subset.refl, ite_true] using hn (restSet i j)
  have hrest (o : Option I) (ho : keep (restSet i j) o) :
      poleTop i j c v o = y (Finset.univ,o) := by
    have h := hy.2.2 _ _ (Finset.subset_univ _) _ _ hp ho
    rw [h2, one_mul, ← hc] at h
    rw [poleTop_rest c v ho, hv _ (Finset.Subset.refl _), h, mul_comm]
  have hB : poleB i j c v = y (Finset.univ,some j) := by
    have h := hy.1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1,
      ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [hj])] at h
    have hm : (∑ t ∈ restSet i j, y (Finset.univ,some t)) =
        c * ∑ t ∈ restSet i j, v (restSet i j,some t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t ht => (hrest (some t) ht).symm.trans (poleTop_rest c v ht))
    rw [show (∑ t ∈ (Finset.univ.erase i).erase j, y (Finset.univ,some t)) = _ from hm] at h
    unfold poleB
    linear_combination -h
  have ht (o : Option I) : poleTop i j c v o = y (Finset.univ,o) := by
    cases o with
    | none => exact hrest _ True.intro
    | some a =>
      by_cases hai : a = i
      · subst a
        simp [poleTop, h1]
      by_cases haj : a = j
      · subst a
        simp [poleTop, hj, hB]
      exact hrest _ (show a ∈ restSet i j by simp [restSet, hai, haj])
  refine ⟨hB, ?_⟩
  funext ⟨s,o⟩
  by_cases hs : s ⊆ restSet i j
  · simp only [poleOut, hs, ite_true]
    exact hv s hs o
  by_cases ho : keep s o
  · rw [poleOut_big _ _ _ hs ho, ht]
    have hy' := hn s
    simp only [polePivot, hs, ite_false] at hy'
    by_cases hi : i ∈ s
    · have h := hy.2.2 s _ (Finset.subset_univ _) (some i) o hi ho
      rw [ite_eq_left hi] at hy' ⊢
      rwa [hy', h1, mul_one] at h
    · have hj' : j ∈ s := by by_contra h; exact hs (rest_sub hi h)
      have h := hy.2.2 s _ (Finset.subset_univ _) (some j) o hj' ho
      rw [ite_eq_right hi] at hy' ⊢
      rw [hy', one_mul] at h
      rw [h, mul_left_comm, hu, mul_one]
  · simp only [poleOut, hs, ho, ite_false, hy.2.1 s o ho]

private theorem mhPole (x : Idx I → k) (hx : Good x) (hn : ∀ s, ∃ o, x (s,o) ≠ 0)
    (h0 : x (Finset.univ,none) = 0) :
    ∃ i : I, ExistsChart (Finset.univ.erase i) x := by
  classical
  obtain ⟨i,j,hj,hi0,hj0⟩ := polePair x hx hn h0
  let T := restSet i j
  have hjT : j ∈ Finset.univ.erase i := by simp [hj]
  have ht : T ⊆ Finset.univ.erase i := Finset.erase_subset _ _
  have hrows {S : Type} [CommRing S] (y : Idx I → S) (hy : Good y) (s : Finset I) :
      Rows s y := ⟨fun t _ => hy.2.1 t, fun t r h _ => hy.2.2 t r h⟩
  obtain ⟨p,f,Y,hp,hY⟩ := mhFree T x (hrows x hx T) (fun s _ => hn s)
  obtain ⟨hk,hf,hrev,hfor,hmap⟩ := hY
  have hkn := hk T (Finset.Subset.refl _)
  refine ⟨i, polePivot i j p, (Finset.univ,some j), poleRead i j p f,
    (fun R _ z u => poleOut i j (z j) u (Y R z)), (fun R _ z => poleB i j (z j) (Y R z)),
    (fun R _ z => z j * Y R z (T, none)), ?_, hj0, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    by_cases hs : s ⊆ T
    · rw [polePivot, ite_eq_left hs]
      exact hp s hs
    rw [polePivot, ite_eq_right hs]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      exact mhB_nonzero (hrows x hx _) (fun r _ => hn r) hi0 (Finset.subset_univ s) hi
    · have hj' : j ∈ s := by by_contra h; exact hs (rest_sub hi h)
      rw [ite_eq_right hi]
      exact mhB_nonzero (hrows x hx _) (fun r _ => hn r) hj0 (Finset.subset_univ s) hj'
  · exact ⟨fun _ => 0, by simp [poleB]⟩
  · refine ⟨fun _ => 1, ?_⟩
    change 1 * Y k (fun _ => 1) (T, none) ≠ 0
    rw [(hrev k (fun _ => 1)).2.2.2 (by intros; rfl), one_mul]
    exact one_ne_zero
  · intro R S _ _ φ z w h
    exact poleNat φ _ _ _ _ (h j hjT) (hmap R S φ z w (fun t hmem => h t (ht hmem)))
  · intro R _ y u hy hny hu z hz
    have hnT : Norm T p y := by
      intro s hs
      have he := hny s
      rw [polePivot, ite_eq_left hs] at he
      exact he
    have hzT : ∀ t ∈ T, z t = y (f t) := by
      intro t h
      simpa only [poleRead, (Finset.mem_erase.mp h).1, ite_false] using hz t (ht h)
    have hc : z j = y (Finset.univ, p T) := by simpa [poleRead, T] using hz j hjT
    exact poleRec hj p hkn y (Y R z) hy hny u hu _ hc (hfor R y (hrows y hy T) hnT z hzT)
  · intro R _ z u hu
    obtain ⟨hv, hn', hr, _⟩ := hrev R z
    refine ⟨poleOut_good hj _ _ _ hv, poleOut_norm hj _ _ _ p hn' hu, ?_, ?_, ?_⟩
    · simp [poleOut_full, poleTop, hj]
    · simp [poleOut_full, poleTop, T]
    · intro t h
      change poleOut i j (z j) u (Y R z) (poleRead i j p f t) = z t
      by_cases he : t = j
      · subst t
        rw [poleRead, ite_eq_left rfl, poleOut_full]
        change poleTop i j (z j) (Y R z) (p T) = z j
        rw [poleTop_rest _ _ hkn,
          hn' T (Finset.Subset.refl _), mul_one]
      · have ht' : t ∈ T := Finset.mem_erase.mpr ⟨he, h⟩
        rw [poleRead, ite_eq_right he, poleOut, ite_eq_left (hf t ht')]
        exact hr t ht'

end HypRows

theorem Conjectures.LanglandsBridges.MovingHyperplaneCompactification : (by
  classical
  exact
    ∀ (q : ℕ), 0 < q → ∀ b : Fin q,
      let I := Fin q
      let J := Finset I × Option I
      let full : Finset I := Finset.univ
      let keep := fun (s : Finset I) (j : Option I) =>
        Option.elim j True (fun i => i ∈ s)
      let eqs := fun {R : Type} [CommRing R] (x : J → R) =>
        (∑ i : I, x (full, some i)) = 0 ∧
        (∀ s j, ¬ keep s j → x (s,j) = 0) ∧
        ∀ s t : Finset I, s ⊆ t → ∀ i j : Option I, keep s i → keep s j →
          x (s,i) * x (t,j) = x (s,j) * x (t,i)
      let norm := fun {R : Type} [CommRing R] (p : Finset I → Option I) (x : J → R) =>
        ∀ s, x (s,p s) = 1
      ∀ (k : Type) [Field k],
        let point := fun x : J → k => eqs x ∧ ∀ s : Finset I, ∃ i, x (s,i) ≠ 0
        let h : J := (full,none)
        let pole := fun (x : J → k) (i : I) => x ({i},none)
        let affine := fun (d : k) (μ r : I → k) (x : J → k) =>
          ∀ i, (μ i * r i - if i = b then d else 0) * pole x i = x ({i},some i)
        (∀ x : J → k, point x →
          ∃ (p : Finset I → Option I) (a : J)
            (F : Fin (q-1) → MvPolynomial (Option J) ℤ)
            (G : J → MvPolynomial (Option (Fin (q-1))) ℤ)
            (B H : MvPolynomial (Fin (q-1)) ℤ),
            (∀ s, x (s,p s) ≠ 0) ∧ x a ≠ 0 ∧
            MvPolynomial.map (Int.castRingHom k) (B * H) ≠ 0 ∧
            ∀ (R : Type) [CommRing R],
              let f := fun (y : J → R) (u : R) i =>
                MvPolynomial.eval₂ (Int.castRingHom R) (fun o => Option.elim o u y) (F i)
              let g := fun (z : Fin (q-1) → R) (u : R) j =>
                MvPolynomial.eval₂ (Int.castRingHom R) (fun o => Option.elim o u z) (G j)
              let ev := fun (z : Fin (q-1) → R) => MvPolynomial.eval₂ (Int.castRingHom R) z
              (∀ (y : J → R) (u : R), eqs y → norm p y → u * y a = 1 →
                ev (f y u) B = y a ∧ g (f y u) u = y) ∧
              (∀ (z : Fin (q-1) → R) (u : R), u * ev z B = 1 →
                eqs (g z u) ∧ norm p (g z u) ∧ g z u a = ev z B ∧
                g z u h = ev z H ∧ f (g z u) u = z)) ∧
        ∀ (d : k) (μ : I → k), (∀ i, μ i ≠ 0) →
          (∀ x : J → k, point x →
            ((x h = 0) ↔ ∃ i, pole x i = 0) ∧
            (x h ≠ 0 → ∃! r : I → k, (∑ i, μ i * r i) = d ∧ affine d μ r x)) ∧
          ∀ r : I → k, (∑ i, μ i * r i) = d →
            ∃! x : J → k, point x ∧ norm (fun _ => none) x ∧ affine d μ r x) := by
  classical
  intro q hq b I J full keep eqs norm k _ point h pole affine
  refine ⟨?_, mhFibre q hq b k⟩
  intro x hx
  have hcard (i : Fin q) : (Finset.univ.erase i).card = q - 1 := by simp
  by_cases h0 : x (Finset.univ,none) = 0
  · obtain ⟨i, hi⟩ := HypRows.mhPole x hx.1 hx.2 h0
    exact mhPoly _ (hcard i) x hi
  · exact mhPoly _ (hcard b) x (mhAffine b x hx.1 hx.2 h0)
