import Mathlib
namespace Loss46
variable {k : Type} [Field k]
noncomputable def mono := fun z : ℤ => (HahnSeries.single z (1 : k) : (LaurentSeries k))
def regular := fun y : (LaurentSeries k) => ∀ i : ℤ, i < 0 → y.coeff i = 0
def poles := fun (u : ℕ) (A : (Matrix (Fin 248) (Fin 248) (LaurentSeries k))) =>
  ∀ (i j : Fin 248) (l : ℤ), l < -(u : ℤ) → (A i j).coeff l = 0
def pair := fun d : Fin 8 → ℤ =>
  ![2 * d 0 - d 1 - d 2 - d 4, 2 * d 1 - d 0, 2 * d 2 - d 0 - d 3,
    2 * d 3 - d 2, 2 * d 4 - d 0 - d 5, 2 * d 5 - d 4 - d 6]


theorem ar46 (d : Fin 8 → ℤ) (m : ℕ) (ha : ∀ i : Fin 6, 0 ≤ pair d i)
    (hb : 3 * pair d 0 + 2 * pair d 1 + 2 * pair d 2 + pair d 3 +
      2 * pair d 4 + pair d 5 ≤ 1) :
    (d 6 ≤ 4 * (m : ℤ) → d 3 ≤ 2 * (m : ℤ) + 2 * (((m+2)/3 : ℕ) : ℤ)) ∧
    (d 6 ≤ 6 * (m : ℤ) → d 1 ≤ 6 * (m : ℤ)) := by
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  have h4 := ha 4
  have h5 := ha 5
  have e0 : pair d 0 = 0 := by omega
  have e1 : pair d 1 = 0 := by omega
  have e2 : pair d 2 = 0 := by omega
  have e4 : pair d 4 = 0 := by omega
  have e35 : pair d 3 + pair d 5 ≤ 1 := by omega
  have h : d 1 = d 6 + pair d 3 + pair d 5 ∧ 3 * (d 2 - d 1) = d 1 + pair d 3 ∧
      d 3 = 2 * (d 2 - d 1) := by
    simp [pair] at e0 e1 e2 e4 ⊢
    omega
  omega


theorem poleMul46 {u v : ℕ} {A B : (Matrix (Fin 248) (Fin 248) (LaurentSeries k))} (ha : poles u A) (hb : poles v B) :
    poles (u+v) (A*B) := by
  intro i j l hl
  rw [Matrix.mul_apply, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun z hz => ?_
  simp only [Finset.mem_antidiagonal] at hz
  by_cases h : z.1 < -(u : ℤ)
  · exact mul_eq_zero_of_left (ha i a _ h) _
  · exact mul_eq_zero_of_right _ (hb a j _ (by omega))

theorem pos46 (z : ℤ) (hr : regular (mono (k:=k) z)) : 0 ≤ z := by
  by_contra! h
  have hz := hr z h
  rw [mono,HahnSeries.coeff_single_same] at hz
  exact one_ne_zero hz

theorem shift46 (c : (LaurentSeries k)) (b : ℤ) (hc : c.coeff 1 ≠ 0)
    (hr : regular (c * mono (-b))) : b ≤ 1 := by
  by_contra! h
  have hz := hr (1 + -b) (by omega)
  rw [mono,HahnSeries.coeff_mul_single_add,mul_one] at hz
  exact hc hz



theorem mats46
    (hm : ∀ {u v : ℕ} {A B : (Matrix (Fin 248) (Fin 248) (LaurentSeries k))}, poles u A → poles v B → poles (u+v) (A*B))
    (u h : ℕ) (P : Fin h → (Matrix (Fin 248) (Fin 248) (LaurentSeries k))) (B U : (Matrix (Fin 248) (Fin 248) (LaurentSeries k))) (q : Fin 248 → ℤ)
    (hp : ∀ i, poles u (P i)) (hb : poles 0 B) (hu : ∀ i, U i i = 1)
    (he : (List.ofFn P).prod * B = U * Matrix.diagonal (fun i => mono (q i)))
    (i : Fin 248) : -((u : ℤ) * h) ≤ q i := by
  have hall : ∀ L : List (Matrix (Fin 248) (Fin 248) (LaurentSeries k)), (∀ A ∈ L, poles u A) → poles (u * L.length) (L.prod * B) := by
    intro L
    induction L with
    | nil => simpa using hb
    | cons A L ih =>
      intro hL
      have hA := hL A (List.mem_cons_self ..)
      have htail := ih (fun X hX => hL X (List.mem_cons_of_mem _ hX))
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm, List.prod_cons, mul_assoc]
      exact hm hA htail
  have hprod := hall (List.ofFn P) (List.forall_mem_ofFn_iff.mpr hp)
  rw [List.length_ofFn, he] at hprod
  by_contra! hq
  have hc := hprod i i (q i) (by simpa only [Nat.cast_mul] using hq)
  rw [Matrix.mul_diagonal, hu, one_mul, mono, HahnSeries.coeff_single_same] at hc
  exact one_ne_zero hc


end Loss46


theorem Conjectures.LanglandsBridges.E8CollisionClusterLossBounds : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let F := LaurentSeries k
      let M := Matrix (Fin 248) (Fin 248) F
      let mono := fun z : ℤ => (HahnSeries.single z (1 : k) : F)
      let regular := fun y : F => ∀ i : ℤ, i < 0 → y.coeff i = 0
      let poles := fun (u : ℕ) (A : M) =>
        ∀ (i j : Fin 248) (l : ℤ), l < -(u : ℤ) → (A i j).coeff l = 0
      let pair := fun d : Fin 8 → ℤ =>
        ![2 * d 0 - d 1 - d 2 - d 4, 2 * d 1 - d 0, 2 * d 2 - d 0 - d 3,
          2 * d 3 - d 2, 2 * d 4 - d 0 - d 5, 2 * d 5 - d 4 - d 6]
      let test := fun (u h : ℕ) (d : Fin 8 → ℤ) (c : F) =>
        let a : Fin 6 → ℤ := pair d
        let b := 3 * a 0 + 2 * a 1 + 2 * a 2 + a 3 + 2 * a 4 + a 5
        regular c ∧ c.coeff 0 = 0 ∧ c.coeff 1 ≠ 0 ∧
        (∀ i, regular (mono (a i))) ∧ regular (c * mono (-b)) ∧
        ∃ (P : Fin h → M) (B U : M) (q : Fin 248 → ℤ),
          (∀ i, poles u (P i)) ∧ poles 0 B ∧
          (∀ i, U i i = 1) ∧ (∀ i j, j < i → U i j = 0) ∧
          q 0 = -d 7 ∧ q 1 = d 7 - d 6 ∧
          (List.ofFn P).prod * B = U * Matrix.diagonal (fun i => mono (q i))
      ∀ (s : ℕ) (m : Fin s → ℕ) (d : Fin s → Fin 8 → ℤ) (c : Fin s → F),
        let total : ℤ := ∑ j, (m j : ℤ)
        ((∀ j, test 2 (m j) (d j) (c j)) →
          (∑ j, d j 3) ≤ 2 * total + 2 * (∑ j, (((m j + 2) / 3 : ℕ) : ℤ))) ∧
        ((∀ j, test 3 (m j) (d j) (c j)) →
          (∑ j, d j 1) ≤ 6 * total)) := by
  intro k _ _ _ F M mono regular poles pair test s m d c total
  have step (u : ℕ) (j : Fin s) (hj : test u (m j) (d j) (c j)) :
      ((u = 2) → d j 3 ≤ 2 * (m j : ℤ) + 2 * (((m j+2)/3 : ℕ) : ℤ)) ∧
      ((u = 3) → d j 1 ≤ 6 * (m j : ℤ)) := by
    obtain ⟨_,_,hc,ha,hb,P,B,U,q,hp,hB,hU,_,hq0,hq1,he⟩ := hj
    have key := Loss46.ar46 (d j) (m j)
      (fun i => Loss46.pos46 (k := k) _ (ha i))
      (Loss46.shift46 (c j) _ hc hb)
    have bd := Loss46.mats46 (k := k) Loss46.poleMul46 u (m j) P B U q hp hB hU he
    have b0 := bd 0
    have b1 := bd 1
    rw [hq0] at b0
    rw [hq1] at b1
    constructor
    · rintro rfl
      apply key.1
      norm_num at b0 b1
      omega
    · rintro rfl
      apply key.2
      norm_num at b0 b1
      omega
  constructor
  · intro h
    unfold total
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (step 2 j (h j)).1 rfl
  · intro h
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (step 3 j (h j)).2 rfl
