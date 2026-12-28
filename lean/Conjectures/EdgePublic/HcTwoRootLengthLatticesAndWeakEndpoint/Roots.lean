import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace RootPair

private def orbit {r : ℕ} (s : Fin r → Prop)
    (R : (Fin r → ℤ) → Fin r → (Fin r → ℤ)) :=
  {v : Fin r → ℤ | ∃ i, s i ∧ ∃ w : List (Fin r), w.foldl R (Pi.single i 1) = v}

private theorem certificate {r n : ℕ} (s : Fin r → Prop)
    (R : (Fin r → ℤ) → Fin r → (Fin r → ℤ))
    (d : Fin r → ℤ) (f : Fin n → Fin r → ℤ) (T : Fin n → Fin r → Fin n)
    (start : ∀ i, s i → ∃ k, ∀ j, f k j = if j = i then 1 else 0)
    (step : ∀ k i j, R (f k) i j = f (T k i) j)
    (reach : ∀ k, (∃ i, s i ∧ ∀ j, f k j = if j = i then 1 else 0) ∨
      ∃ l, l < k ∧ ∃ i, T l i = k)
    (uniq : ∀ k l, (∀ i, f k i = f l i) → k = l)
    (div : ∀ k i, d i ∣ f k i)
    (gen : ∀ i, ∃ k l, ∀ j, f k j - f l j = if j = i then d i else 0) :
    Nat.card (orbit s R) = n ∧
    ∀ v, v ∈ Submodule.span ℤ (orbit s R) ↔ ∀ i, d i ∣ v i := by
  have eqn : orbit s R = Set.range f := by
    ext v
    constructor
    · rintro ⟨i, hi, w, rfl⟩
      induction w using List.reverseRecOn with
      | nil =>
        obtain ⟨k, hk⟩ := start i hi
        exact ⟨k, funext fun j => by simpa [Pi.single_apply] using hk j⟩
      | append_singleton w a ih =>
        obtain ⟨k, hk⟩ := ih
        rw [List.foldl_append, ← hk]
        exact ⟨T k a, (funext (step k a)).symm⟩
    · rintro ⟨k, rfl⟩
      induction k using WellFoundedLT.induction with
      | ind k ih =>
        rcases reach k with ⟨i, hi, hk⟩ | ⟨l, hl, i, rfl⟩
        · exact ⟨i, hi, [], funext fun j => by simpa [Pi.single_apply] using (hk j).symm⟩
        · obtain ⟨a, ha, w, hw⟩ := ih l hl
          refine ⟨a, ha, w ++ [i], ?_⟩
          rw [List.foldl_append, hw]
          exact funext (step l i)
  rw [eqn]
  have hf : Function.Injective f := fun k l h => uniq k l (congrFun h)
  refine ⟨by rw [← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_fin], fun v => ?_⟩
  constructor
  · intro hv i
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨k,rfl⟩ := hx; exact div k i
    | zero => exact dvd_zero _
    | add x y _ _ hx hy => exact dvd_add hx hy
    | smul a x _ hx => exact dvd_mul_of_dvd_right hx a
  · intro hv
    have hmem (k) : f k ∈ Submodule.span ℤ (Set.range f) :=
      Submodule.subset_span (Set.mem_range_self k)
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨k,l,h⟩ := gen i
    have he : f k - f l = Pi.single i (d i) := funext fun j => by
      simpa [Pi.single_apply] using h j
    obtain ⟨b,hb⟩ := hv i
    rw [hb, mul_comm, ← smul_eq_mul, Pi.single_smul, ← he]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem k) (hmem l))

private def cart (r t : ℕ) (i j : Fin r) : ℤ :=
  if i = j then 2 else
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    if i.val < r / 2 ∧ ¬ j.val < r / 2 then -(t : ℤ) else -1
  else 0

private def reflectRoot (r t : ℕ) (v : Fin r → ℤ) (i : Fin r) :=
  v - Pi.single i (∑ j, cart r t i j * v j)

private def simple2 (v : Fin 2 → ℤ) (i j : Fin 2) : ℤ :=
  v j - if j = i then cart 2 3 i 0 * v 0 + cart 2 3 i 1 * v 1 else 0

private theorem ref2 : reflectRoot 2 3 = simple2 := by
  funext v i j
  simp [reflectRoot, simple2, Fin.sum_univ_succ, Pi.single_apply]

private def fS2 : Fin 6 → Fin 2 → ℤ :=
  ![![1, 0],
    ![-1, 0],
    ![1, 1],
    ![-1, -1],
    ![2, 1],
    ![-2, -1]]

private def trS2 : Fin 6 → Fin 2 → Fin 6 :=
  ![![1, 2],
    ![0, 3],
    ![4, 0],
    ![5, 1],
    ![2, 4],
    ![3, 5]]

private theorem certS2 :
    Nat.card (orbit (fun i : Fin 2 => i.val < 2 / 2 ↔ true = true) (reflectRoot 2 3)) = 6 ∧
    ∀ v, v ∈ Submodule.span ℤ (orbit (fun i : Fin 2 => i.val < 2 / 2 ↔ true = true) (reflectRoot 2 3)) ↔
      ∀ i, (fun _ : Fin 2 => (1 : ℤ)) i ∣ v i := by
  rw [ref2]
  apply certificate _ _ _ fS2 trS2
  all_goals decide +kernel

private def fL2 : Fin 6 → Fin 2 → ℤ :=
  ![![0, 1],
    ![3, 1],
    ![0, -1],
    ![3, 2],
    ![-3, -1],
    ![-3, -2]]

private def trL2 : Fin 6 → Fin 2 → Fin 6 :=
  ![![1, 2],
    ![0, 3],
    ![4, 0],
    ![3, 1],
    ![2, 5],
    ![5, 4]]

private theorem certL2 :
    Nat.card (orbit (fun i : Fin 2 => i.val < 2 / 2 ↔ false = true) (reflectRoot 2 3)) = 6 ∧
    ∀ v, v ∈ Submodule.span ℤ (orbit (fun i : Fin 2 => i.val < 2 / 2 ↔ false = true) (reflectRoot 2 3)) ↔
      ∀ i, (fun i : Fin 2 => if i.val < 2 / 2 then (3 : ℤ) else 1) i ∣ v i := by
  rw [ref2]
  apply certificate _ _ _ fL2 trL2
  all_goals decide +kernel

private def simple4 (v : Fin 4 → ℤ) (i j : Fin 4) : ℤ :=
  v j - if j = i then cart 4 2 i 0 * v 0 + cart 4 2 i 1 * v 1 + cart 4 2 i 2 * v 2 + cart 4 2 i 3 * v 3 else 0

private theorem ref4 : reflectRoot 4 2 = simple4 := by
  funext v i j
  simp [reflectRoot, simple4, Fin.sum_univ_succ, Pi.single_apply, add_assoc]

private def fS4 : Fin 24 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![-1, 0, 0, 0],
    ![1, 1, 0, 0],
    ![0, -1, 0, 0],
    ![0, 1, 1, 0],
    ![-1, -1, 0, 0],
    ![1, 1, 1, 0],
    ![0, -1, -1, 0],
    ![0, 1, 1, 1],
    ![-1, -1, -1, 0],
    ![1, 2, 1, 0],
    ![1, 1, 1, 1],
    ![0, -1, -1, -1],
    ![-1, -2, -1, 0],
    ![-1, -1, -1, -1],
    ![1, 2, 1, 1],
    ![-1, -2, -1, -1],
    ![1, 2, 2, 1],
    ![-1, -2, -2, -1],
    ![1, 3, 2, 1],
    ![-1, -3, -2, -1],
    ![2, 3, 2, 1],
    ![-2, -3, -2, -1]]

private def trS4 : Fin 24 → Fin 4 → Fin 24 :=
  ![![2, 3, 0, 0],
    ![3, 4, 5, 1],
    ![0, 6, 2, 2],
    ![1, 0, 7, 3],
    ![6, 1, 8, 4],
    ![7, 5, 1, 9],
    ![4, 2, 10, 6],
    ![5, 11, 3, 12],
    ![10, 8, 4, 13],
    ![12, 9, 9, 5],
    ![8, 14, 6, 15],
    ![11, 7, 11, 16],
    ![9, 16, 12, 7],
    ![15, 13, 13, 8],
    ![14, 10, 14, 17],
    ![13, 17, 15, 10],
    ![16, 12, 18, 11],
    ![17, 15, 19, 14],
    ![18, 20, 16, 18],
    ![19, 21, 17, 19],
    ![22, 18, 20, 20],
    ![23, 19, 21, 21],
    ![20, 22, 22, 22],
    ![21, 23, 23, 23]]

private theorem certS4 :
    Nat.card (orbit (fun i : Fin 4 => i.val < 4 / 2 ↔ true = true) (reflectRoot 4 2)) = 24 ∧
    ∀ v, v ∈ Submodule.span ℤ (orbit (fun i : Fin 4 => i.val < 4 / 2 ↔ true = true) (reflectRoot 4 2)) ↔
      ∀ i, (fun _ : Fin 4 => (1 : ℤ)) i ∣ v i := by
  rw [ref4]
  apply certificate _ _ _ fS4 trS4
  all_goals decide +kernel

private def fL4 : Fin 24 → Fin 4 → ℤ :=
  ![![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![0, 2, 1, 0],
    ![0, 0, -1, 0],
    ![0, 0, 1, 1],
    ![0, 0, 0, -1],
    ![2, 2, 1, 0],
    ![0, 2, 1, 1],
    ![0, -2, -1, 0],
    ![0, 0, -1, -1],
    ![2, 2, 1, 1],
    ![0, 2, 2, 1],
    ![-2, -2, -1, 0],
    ![0, -2, -1, -1],
    ![2, 2, 2, 1],
    ![-2, -2, -1, -1],
    ![0, -2, -2, -1],
    ![2, 4, 2, 1],
    ![-2, -2, -2, -1],
    ![2, 4, 3, 1],
    ![-2, -4, -2, -1],
    ![2, 4, 3, 2],
    ![-2, -4, -3, -1],
    ![-2, -4, -3, -2]]

private def trL4 : Fin 24 → Fin 4 → Fin 24 :=
  ![![0, 2, 3, 4],
    ![1, 1, 4, 5],
    ![6, 0, 2, 7],
    ![3, 8, 0, 9],
    ![4, 7, 1, 0],
    ![5, 5, 9, 1],
    ![2, 6, 6, 10],
    ![10, 4, 11, 2],
    ![12, 3, 8, 13],
    ![9, 13, 5, 3],
    ![7, 10, 14, 6],
    ![14, 11, 7, 11],
    ![8, 12, 12, 15],
    ![15, 9, 16, 8],
    ![11, 17, 10, 14],
    ![13, 15, 18, 12],
    ![18, 16, 13, 16],
    ![17, 14, 19, 17],
    ![16, 20, 15, 18],
    ![19, 19, 17, 21],
    ![20, 18, 22, 20],
    ![21, 21, 21, 19],
    ![22, 22, 20, 23],
    ![23, 23, 23, 22]]

private theorem certL4 :
    Nat.card (orbit (fun i : Fin 4 => i.val < 4 / 2 ↔ false = true) (reflectRoot 4 2)) = 24 ∧
    ∀ v, v ∈ Submodule.span ℤ (orbit (fun i : Fin 4 => i.val < 4 / 2 ↔ false = true) (reflectRoot 4 2)) ↔
      ∀ i, (fun i : Fin 4 => if i.val < 4 / 2 then (2 : ℤ) else 1) i ∣ v i := by
  rw [ref4]
  apply certificate _ _ _ fL4 trL4
  all_goals decide +kernel

private theorem fullSpan {r : ℕ} {S : Set (Fin r → ℤ)}
    (h : ∀ v, v ∈ Submodule.span ℤ S ↔ ∀ i, (1 : ℤ) ∣ v i) :
    Submodule.span ℤ S = ⊤ := by
  exact top_unique fun v _ => (h v).mpr fun _ => one_dvd _

private theorem longSpan {r t : ℕ} {S : Set (Fin r → ℤ)}
    (h : ∀ v, v ∈ Submodule.span ℤ S ↔ ∀ i, (if i.val < r / 2 then (t : ℤ) else 1) ∣ v i) :
    ∀ v, v ∈ Submodule.span ℤ S ↔ ∀ i, i.val < r / 2 → (t : ℤ) ∣ v i := by
  intro v
  rw [h]
  constructor
  · intro hv i hi
    simpa [hi] using hv i
  · intro hv i
    split
    · exact hv i ‹_›
    · exact one_dvd _

theorem roots (r t m : ℕ) (h : (r,t,m) ∈ [(2,3,3),(4,2,12)]) :
    let Z := Fin r → ℤ
    let short := fun i : Fin r => i.val < r / 2
    let C := fun i j : Fin r =>
      if i = j then (2 : ℤ) else
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        if short i ∧ ¬ short j then -(t : ℤ) else -1
      else 0
    let refl := fun (v : Z) (i : Fin r) =>
      v - Pi.single i (∑ j, C i j * v j)
    let roots := fun (b : Bool) =>
      {v : Z | ∃ i : Fin r, (short i ↔ b = true) ∧
        ∃ w : List (Fin r), w.foldl refl (Pi.single i 1) = v}
    Nat.card (roots true) = 2*m ∧ Nat.card (roots false) = 2*m ∧
    (Submodule.span ℤ (roots true) = ⊤) ∧
    (∀ v : Z, (v ∈ Submodule.span ℤ (roots false) ↔
      (∀ i, short i → (t : ℤ) ∣ v i))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨certS2.1, certL2.1, fullSpan certS2.2, longSpan (t := 3) certL2.2⟩
  · exact ⟨certS4.1, certL4.1, fullSpan certS4.2, longSpan (t := 2) certL4.2⟩

end RootPair
