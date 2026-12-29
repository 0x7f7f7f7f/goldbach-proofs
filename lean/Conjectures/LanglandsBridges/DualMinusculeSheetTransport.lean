import Mathlib

namespace DualMinusculeSheetData

abbrev Wt := (Fin 6 → ℤ) × ℤ

def cart (r : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![2*r 0-r 1-r 2-r 4, 2*r 1-r 0, 2*r 2-r 0-r 3, 2*r 3-r 2,
    2*r 4-r 0-r 5, 2*r 5-r 4]

def ee (i j : Fin 6) : ℤ := if i = j then (1 : ℤ) else 0

def flp (r : Fin 6 → ℤ) : Fin 6 → ℤ := ![r 0,r 1,r 4,r 5,r 2,r 3]

def cor (i : Fin 6) : Wt := (cart (ee i), ee i 5 - ee i 3)

def stp (x : Wt) (i : Fin 6) : Wt := x - x.1 i • cor i

def deg (x : Wt) : ℤ := x.1 2 + 2*x.1 3 - x.1 4 - 2*x.1 5 + 3*x.2

def orb (x : Wt) : Set Wt := {y | ∃ w : List (Fin 6), w.foldl stp x = y}

theorem deg_cor : ∀ i, deg (cor i) = 0 := by decide +kernel

/-! ## The longest element -/

def wlong : List (Fin 6) :=
  [0, 1, 0, 2, 0, 1, 3, 2, 0, 1, 4, 0, 1, 2, 0, 3, 2, 4, 0, 1, 5, 4, 0, 1, 2, 0, 3, 2, 4, 0,
    1, 5, 4, 0, 2, 3]

theorem stp_add (x y : Wt) (i : Fin 6) : stp (x + y) i = stp x i + stp y i := by
  simp only [stp, Prod.fst_add, Pi.add_apply, add_smul]
  abel

theorem stp_smul (n : ℤ) (x : Wt) (i : Fin 6) : stp (n • x) i = n • stp x i := by
  simp only [stp, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub]

theorem foldl_add (w : List (Fin 6)) :
    ∀ x y : Wt, w.foldl stp (x + y) = w.foldl stp x + w.foldl stp y := by
  induction w with
  | nil => intro x y; rfl
  | cons i w ih => intro x y; simp only [List.foldl_cons, stp_add, ih]

theorem foldl_smul (w : List (Fin 6)) :
    ∀ (n : ℤ) (x : Wt), w.foldl stp (n • x) = n • w.foldl stp x := by
  induction w with
  | nil => intro n x; rfl
  | cons i w ih => intro n x; simp only [List.foldl_cons, stp_smul, ih]

theorem wlong_basis : ∀ i : Fin 6, wlong.foldl stp (ee i, 0) = (-flp (ee i), 0) := by
  decide +kernel

theorem wlong_center : wlong.foldl stp (0, 1) = (0, 1) := by decide +kernel

theorem decomp (r : Fin 6 → ℤ) (t : ℤ) : ((r, t) : Wt) =
    r 0 • ((ee 0, 0) : Wt) + r 1 • ((ee 1, 0) : Wt) + r 2 • ((ee 2, 0) : Wt) +
    r 3 • ((ee 3, 0) : Wt) + r 4 • ((ee 4, 0) : Wt) + r 5 • ((ee 5, 0) : Wt) +
    t • ((0, 1) : Wt) := by
  refine Prod.ext ?_ ?_
  · funext m
    fin_cases m <;> simp [ee]
  · simp

theorem wlong_spec (x : Wt) : wlong.foldl stp x = (-flp x.1, x.2) := by
  obtain ⟨r, t⟩ := x
  rw [decomp r t]
  simp only [foldl_add, foldl_smul, wlong_basis, wlong_center]
  refine Prod.ext ?_ ?_
  · funext m
    fin_cases m <;> simp [flp, ee]
  · simp

/-! ## Minuscule orbits -/

def L3 : List Wt :=
  [(![0, 0, 0, 1, 0, 0], 0),
  (![0, 0, 1, -1, 0, 0], 1),
  (![1, 0, -1, 0, 0, 0], 1),
  (![-1, 1, 0, 0, 1, 0], 1),
  (![0, -1, 0, 0, 1, 0], 1),
  (![0, 1, 0, 0, -1, 1], 1),
  (![1, -1, 0, 0, -1, 1], 1),
  (![0, 1, 0, 0, 0, -1], 0),
  (![-1, 0, 1, 0, 0, 1], 1),
  (![1, -1, 0, 0, 0, -1], 0),
  (![0, 0, -1, 1, 0, 1], 1),
  (![-1, 0, 1, 0, 1, -1], 0),
  (![0, 0, 0, -1, 0, 1], 2),
  (![0, 0, -1, 1, 1, -1], 0),
  (![0, 0, 1, 0, -1, 0], 0),
  (![0, 0, 0, -1, 1, -1], 1),
  (![1, 0, -1, 1, -1, 0], 0),
  (![1, 0, 0, -1, -1, 0], 1),
  (![-1, 1, 0, 1, 0, 0], 0),
  (![-1, 1, 1, -1, 0, 0], 1),
  (![0, -1, 0, 1, 0, 0], 0),
  (![0, -1, 1, -1, 0, 0], 1),
  (![0, 1, -1, 0, 0, 0], 1),
  (![1, -1, -1, 0, 0, 0], 1),
  (![-1, 0, 0, 0, 1, 0], 1),
  (![0, 0, 0, 0, -1, 1], 1),
  (![0, 0, 0, 0, 0, -1], 0)]

def W3 : List (List (Fin 6)) :=
  [[], [3], [3, 2], [3, 2, 0], [3, 2, 0, 1], [3, 2, 0, 4], [3, 2, 0, 1, 4], [3, 2, 0, 4, 5],
    [3, 2, 0, 1, 4, 0], [3, 2, 0, 1, 4, 5], [3, 2, 0, 1, 4, 0, 2], [3, 2, 0, 1, 4, 0, 5],
    [3, 2, 0, 1, 4, 0, 2, 3], [3, 2, 0, 1, 4, 0, 2, 5], [3, 2, 0, 1, 4, 0, 5, 4],
    [3, 2, 0, 1, 4, 0, 2, 3, 5], [3, 2, 0, 1, 4, 0, 2, 5, 4], [3, 2, 0, 1, 4, 0, 2, 3, 5, 4],
    [3, 2, 0, 1, 4, 0, 2, 5, 4, 0], [3, 2, 0, 1, 4, 0, 2, 3, 5, 4, 0],
    [3, 2, 0, 1, 4, 0, 2, 5, 4, 0, 1], [3, 2, 0, 1, 4, 0, 2, 3, 5, 4, 0, 1],
    [3, 2, 0, 1, 4, 0, 2, 3, 5, 4, 0, 2], [3, 2, 0, 1, 4, 0, 2, 3, 5, 4, 0, 1, 2],
    [3, 2, 0, 1, 4, 0, 2, 3, 5, 4, 0, 1, 2, 0], [3, 2, 0, 1, 4, 0, 2, 3, 5, 4, 0, 1, 2, 0, 4],
    [3, 2, 0, 1, 4, 0, 2, 3, 5, 4, 0, 1, 2, 0, 4, 5]]

def L5 : List Wt :=
  [(![0, 0, 0, 0, 0, 1], 0),
  (![0, 0, 0, 0, 1, -1], -1),
  (![1, 0, 0, 0, -1, 0], -1),
  (![-1, 1, 1, 0, 0, 0], -1),
  (![0, -1, 1, 0, 0, 0], -1),
  (![0, 1, -1, 1, 0, 0], -1),
  (![1, -1, -1, 1, 0, 0], -1),
  (![0, 1, 0, -1, 0, 0], 0),
  (![-1, 0, 0, 1, 1, 0], -1),
  (![1, -1, 0, -1, 0, 0], 0),
  (![-1, 0, 1, -1, 1, 0], 0),
  (![0, 0, 0, 1, -1, 1], -1),
  (![0, 0, -1, 0, 1, 0], 0),
  (![0, 0, 1, -1, -1, 1], 0),
  (![0, 0, 0, 1, 0, -1], -2),
  (![1, 0, -1, 0, -1, 1], 0),
  (![0, 0, 1, -1, 0, -1], -1),
  (![-1, 1, 0, 0, 0, 1], 0),
  (![1, 0, -1, 0, 0, -1], -1),
  (![0, -1, 0, 0, 0, 1], 0),
  (![-1, 1, 0, 0, 1, -1], -1),
  (![0, -1, 0, 0, 1, -1], -1),
  (![0, 1, 0, 0, -1, 0], -1),
  (![1, -1, 0, 0, -1, 0], -1),
  (![-1, 0, 1, 0, 0, 0], -1),
  (![0, 0, -1, 1, 0, 0], -1),
  (![0, 0, 0, -1, 0, 0], 0)]

def W5 : List (List (Fin 6)) :=
  [[], [5], [5, 4], [5, 4, 0], [5, 4, 0, 1], [5, 4, 0, 2], [5, 4, 0, 1, 2], [5, 4, 0, 2, 3],
    [5, 4, 0, 1, 2, 0], [5, 4, 0, 1, 2, 3], [5, 4, 0, 1, 2, 0, 3], [5, 4, 0, 1, 2, 0, 4],
    [5, 4, 0, 1, 2, 0, 3, 2], [5, 4, 0, 1, 2, 0, 3, 4], [5, 4, 0, 1, 2, 0, 4, 5],
    [5, 4, 0, 1, 2, 0, 3, 2, 4], [5, 4, 0, 1, 2, 0, 3, 4, 5], [5, 4, 0, 1, 2, 0, 3, 2, 4, 0],
    [5, 4, 0, 1, 2, 0, 3, 2, 4, 5], [5, 4, 0, 1, 2, 0, 3, 2, 4, 0, 1],
    [5, 4, 0, 1, 2, 0, 3, 2, 4, 0, 5], [5, 4, 0, 1, 2, 0, 3, 2, 4, 0, 1, 5],
    [5, 4, 0, 1, 2, 0, 3, 2, 4, 0, 5, 4], [5, 4, 0, 1, 2, 0, 3, 2, 4, 0, 1, 5, 4],
    [5, 4, 0, 1, 2, 0, 3, 2, 4, 0, 1, 5, 4, 0], [5, 4, 0, 1, 2, 0, 3, 2, 4, 0, 1, 5, 4, 0, 2],
    [5, 4, 0, 1, 2, 0, 3, 2, 4, 0, 1, 5, 4, 0, 2, 3]]

theorem L3_words : W3.map (fun w => w.foldl stp (ee 3, 0)) = L3 := by decide +kernel
theorem L3_closed : ∀ y ∈ L3, ∀ i : Fin 6, stp y i ∈ L3 := by decide +kernel
theorem L3_nodup : L3.Nodup := by decide +kernel
theorem L3_start : ((ee 3, 0) : Wt) ∈ L3 := by decide +kernel
theorem L5_words : W5.map (fun w => w.foldl stp (ee 5, 0)) = L5 := by decide +kernel
theorem L5_closed : ∀ y ∈ L5, ∀ i : Fin 6, stp y i ∈ L5 := by decide +kernel
theorem L5_nodup : L5.Nodup := by decide +kernel
theorem L5_start : ((ee 5, 0) : Wt) ∈ L5 := by decide +kernel

theorem foldl_mem (L : List Wt) (hL : ∀ y ∈ L, ∀ i : Fin 6, stp y i ∈ L) :
    ∀ (w : List (Fin 6)) (y : Wt), y ∈ L → w.foldl stp y ∈ L := by
  intro w
  induction w with
  | nil => intro y hy; exact hy
  | cons i w ih => intro y hy; exact ih _ (hL y hy i)

theorem orb_eq_list (x : Wt) (L : List Wt) (ws : List (List (Fin 6))) (hx : x ∈ L)
    (hL : ∀ y ∈ L, ∀ i : Fin 6, stp y i ∈ L) (hws : ws.map (fun w => w.foldl stp x) = L) :
    orb x = {y | y ∈ L} := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact foldl_mem L hL w x hx
  · intro hy
    rw [Set.mem_setOf_eq, ← hws] at hy
    obtain ⟨w, -, hw⟩ := List.mem_map.mp hy
    exact ⟨w, hw⟩

theorem ncard_list (L : List Wt) (h : L.Nodup) : ({y | y ∈ L} : Set Wt).ncard = L.length := by
  rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup h]

theorem stp_shift (x : Wt) (c : ℤ) (i : Fin 6) : stp (x + (0, c)) i = stp x i + (0, c) := by
  simp only [stp, Prod.fst_add, add_zero]
  abel

theorem foldl_shift (c : ℤ) :
    ∀ (w : List (Fin 6)) (x : Wt), w.foldl stp (x + (0, c)) = w.foldl stp x + (0, c) := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons i w ih => intro x; simp only [List.foldl_cons, stp_shift, ih]

theorem orb_shift (r : Fin 6 → ℤ) (c : ℤ) :
    orb (r, c) = (fun y => y + ((0, c) : Wt)) '' orb (r, 0) := by
  have hrc : ((r, c) : Wt) = (r, 0) + (0, c) := by simp
  ext y
  simp only [orb, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.foldl stp (r, 0), ⟨w, rfl⟩, by rw [hrc, foldl_shift]⟩
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, by rw [hrc, foldl_shift]⟩

theorem ncard_shift (r : Fin 6 → ℤ) (c : ℤ) : (orb (r, c)).ncard = (orb (r, 0)).ncard := by
  rw [orb_shift r c]
  exact Set.ncard_image_of_injective _ (add_left_injective _)

theorem deg_stp (x : Wt) (i : Fin 6) : deg (stp x i) = deg x := by
  have h := deg_cor i
  simp only [deg, stp, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination (-(x.1 i)) * h

theorem deg_foldl : ∀ (w : List (Fin 6)) (x : Wt), deg (w.foldl stp x) = deg x := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons i w ih => intro x; rw [List.foldl_cons, ih, deg_stp]

theorem deg_orb {x y : Wt} (hy : y ∈ orb x) : deg y = deg x := by
  obtain ⟨w, rfl⟩ := hy
  exact deg_foldl w x

theorem root_bound (r : Fin 6 → ℤ) (hr : (∑ i, r i * cart r i) = 2) :
    |r 3| ≤ 1 ∧ |r 5| ≤ 1 := by
  simp [Fin.sum_univ_six, cart] at hr
  have h3 : 3 * r 3 ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (2*r 1 - r 0), sq_nonneg (2*r 5 - r 4), sq_nonneg (3*r 4 - 2*r 0),
      sq_nonneg (5*r 0 - 6*r 2), sq_nonneg (4*r 2 - 5*r 3)]
  have h5 : 3 * r 5 ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (2*r 1 - r 0), sq_nonneg (2*r 3 - r 2), sq_nonneg (3*r 2 - 2*r 0),
      sq_nonneg (5*r 0 - 6*r 4), sq_nonneg (4*r 4 - 5*r 5)]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem flp_three : -(-flp (ee 3)) = ee 5 := by decide +kernel

theorem part3 (j : ℤ) :
    (-(-flp (ee 3), j)) = ((ee 5, -j) : Wt) ∧
    deg (ee 3, j) = 2+3*j ∧ deg (ee 5, -j) = -2-3*j ∧
    (∀ x ∈ orb (ee 3, j) ∪ orb (ee 5, -j), deg x ≠ 0) ∧
    (orb (ee 3, j)).ncard = 27 ∧ (orb (ee 5, -j)).ncard = 27 ∧
    (orb (ee 3, j) ∪ orb (ee 5, -j)).ncard = 54 ∧
    (∀ r : Fin 6 → ℤ, (∑ i, r i * cart r i) = 2 → |r 3| ≤ 1 ∧ |r 5| ≤ 1) := by
  have hda : deg (ee 3, j) = 2 + 3 * j := by simp [deg, ee]
  have hdb : deg (ee 5, -j) = -2 - 3 * j := by simp [deg, ee]; ring
  have h3 : (orb (ee 3, j)).ncard = 27 := by
    rw [ncard_shift, orb_eq_list _ L3 W3 L3_start L3_closed L3_words, ncard_list L3 L3_nodup]
    rfl
  have h5 : (orb (ee 5, -j)).ncard = 27 := by
    rw [ncard_shift, orb_eq_list _ L5 W5 L5_start L5_closed L5_words, ncard_list L5 L5_nodup]
    rfl
  have hdisj : Disjoint (orb (ee 3, j)) (orb (ee 5, -j)) := by
    rw [Set.disjoint_left]
    intro x hx3 hx5
    have e3 := deg_orb hx3
    have e5 := deg_orb hx5
    omega
  refine ⟨?_, hda, hdb, ?_, h3, h5, ?_, root_bound⟩
  · refine Prod.ext ?_ ?_
    · exact flp_three
    · simp
  · intro x hx
    rcases hx with hx | hx
    · rw [deg_orb hx]; omega
    · rw [deg_orb hx]; omega
  · rw [Set.ncard_union_eq hdisj (Set.finite_of_ncard_ne_zero (by omega))
      (Set.finite_of_ncard_ne_zero (by omega)), h3, h5]

/-! ## Representation part -/

theorem part4 : ∀ (k G : Type) [Field k] [CharZero k] [Group G]
      (θ : G ≃* G) (χ : G →* kˣ), (∀ g, θ (θ g) = g) →
      (∀ g, χ (θ g) = (χ g)⁻¹) →
      let V := Fin 27 → k
      ∀ (ρ : G →* (V ≃ₗ[k] V)) (P : V ≃ₗ[k] Module.Dual k V),
        (∀ g x y, P (ρ g x) (ρ (θ g) y) = P x y) →
        ∀ j : ℤ,
          let U := fun g : G => fun x : V => ((χ g ^ j : kˣ) : k) • ρ g x
          let tr := fun (g : G) (d : Bool) (v : V × V) =>
            if d then (U g v.2,U (θ g) v.1) else (U g v.1,U (θ g) v.2)
          (∀ g x y, P (U g x) (U (θ g) y) = P x y) ∧
          (∀ v, tr 1 false v = v ∧ tr 1 true v = (v.2,v.1)) ∧
          (∀ g h d b v,
            tr g d (tr h b v) = tr (g * (if d then θ h else h)) (Bool.xor d b) v) ∧
          (∀ (ι L : Type) [Fintype ι] (leg : ι → L) (g : L → G) (d : L → Bool),
            let T := PiTensorProduct k (fun _ : ι => V × V)
            let block := PiTensorProduct.tprod k (s := fun _ : ι => V × V)
            ∃ A : T ≃ₗ[k] T, ∀ v : ι → V × V, A (block v) =
              block (fun i => tr (g (leg i)) (d (leg i)) (v i))) := by
  intro k G _ _ _ θ χ hθ hχ V ρ P hP j U tr
  have hU1 : ∀ x, U 1 x = x := by
    intro x
    simp only [U, map_one, one_zpow, Units.val_one, one_smul] <;> rfl
  have hUmul : ∀ g h x, U g (U h x) = U (g * h) x := by
    intro g h x
    simp only [U, map_smul, map_mul, mul_zpow, Units.val_mul, smul_smul] <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g x y
    simp only [U, map_smul, LinearMap.smul_apply, smul_eq_mul, hP, hχ, inv_zpow,
      Units.inv_mul_cancel_left]
  · intro v
    simp [tr, hU1]
  · intro g h d b v
    cases d <;> cases b <;> simp [tr, hUmul, map_mul, hθ]
  · intro ι L _ leg g d T block
    let Ue : G → (V ≃ₗ[k] V) := fun g => (ρ g).trans (LinearEquiv.smulOfUnit (χ g ^ j))
    let E : G → Bool → ((V × V) ≃ₗ[k] (V × V)) := fun g d =>
      if d then (LinearEquiv.prodComm k V V).trans ((Ue g).prodCongr (Ue (θ g)))
      else (Ue g).prodCongr (Ue (θ g))
    have hE : ∀ g d v, E g d v = tr g d v := by
      intro g d v
      cases d <;> rfl
    refine ⟨PiTensorProduct.congr (fun i => E (g (leg i)) (d (leg i))), fun v => ?_⟩
    refine (PiTensorProduct.congr_tprod _ v).trans ?_
    exact congrArg (fun f : ι → V × V => PiTensorProduct.tprod k f)
      (funext fun i => hE _ _ _)

end DualMinusculeSheetData

theorem Conjectures.LanglandsBridges.DualMinusculeSheetTransport : (by
  classical
  exact
    let D := Fin 6 → ℤ
    let B := D × ℤ
    let C : D → D := fun r =>
      ![2*r 0-r 1-r 2-r 4, 2*r 1-r 0, 2*r 2-r 0-r 3, 2*r 3-r 2,
        2*r 4-r 0-r 5, 2*r 5-r 4]
    let e := fun (i j : Fin 6) => if i = j then (1 : ℤ) else 0
    let flip := fun r : D => ![r 0,r 1,r 4,r 5,r 2,r 3]
    let cor := fun i : Fin 6 => (C (e i), e i 5 - e i 3)
    let step : B → Fin 6 → B := fun x i => x - x.1 i • cor i
    let degree := fun x : B => x.1 2 + 2*x.1 3 - x.1 4 - 2*x.1 5 + 3*x.2
    let orbit := fun x : B => {y | ∃ w : List (Fin 6), w.foldl step x = y}
    (∀ i, degree (cor i) = 0) ∧
    (∃ w : List (Fin 6), ∀ x : B, w.foldl step x = (-flip x.1, x.2)) ∧
    (∀ j : ℤ,
              let a : B := (e 3,j)
              let b : B := (e 5,-j);
              (-(-flip a.1,a.2)) = b ∧
              degree a = 2+3*j ∧ degree b = -2-3*j ∧
              (∀ x ∈ orbit a ∪ orbit b, degree x ≠ 0) ∧
              (orbit a).ncard = 27 ∧ (orbit b).ncard = 27 ∧
              (orbit a ∪ orbit b).ncard = 54 ∧
              (∀ r : D, (∑ i, r i * C r i) = 2 → |r 3| ≤ 1 ∧ |r 5| ≤ 1)) ∧
    (∀ (k G : Type) [Field k] [CharZero k] [Group G]
      (θ : G ≃* G) (χ : G →* kˣ), (∀ g, θ (θ g) = g) →
      (∀ g, χ (θ g) = (χ g)⁻¹) →
      let V := Fin 27 → k
      ∀ (ρ : G →* (V ≃ₗ[k] V)) (P : V ≃ₗ[k] Module.Dual k V),
        (∀ g x y, P (ρ g x) (ρ (θ g) y) = P x y) →
        ∀ j : ℤ,
          let U := fun g : G => fun x : V => ((χ g ^ j : kˣ) : k) • ρ g x
          let tr := fun (g : G) (d : Bool) (v : V × V) =>
            if d then (U g v.2,U (θ g) v.1) else (U g v.1,U (θ g) v.2)
          (∀ g x y, P (U g x) (U (θ g) y) = P x y) ∧
          (∀ v, tr 1 false v = v ∧ tr 1 true v = (v.2,v.1)) ∧
          (∀ g h d b v,
            tr g d (tr h b v) = tr (g * (if d then θ h else h)) (Bool.xor d b) v) ∧
          (∀ (ι L : Type) [Fintype ι] (leg : ι → L) (g : L → G) (d : L → Bool),
            let T := PiTensorProduct k (fun _ : ι => V × V)
            let block := PiTensorProduct.tprod k (s := fun _ : ι => V × V)
            ∃ A : T ≃ₗ[k] T, ∀ v : ι → V × V, A (block v) =
              block (fun i => tr (g (leg i)) (d (leg i)) (v i))))) := by
  exact ⟨DualMinusculeSheetData.deg_cor,
    ⟨DualMinusculeSheetData.wlong, DualMinusculeSheetData.wlong_spec⟩,
    DualMinusculeSheetData.part3, DualMinusculeSheetData.part4⟩
