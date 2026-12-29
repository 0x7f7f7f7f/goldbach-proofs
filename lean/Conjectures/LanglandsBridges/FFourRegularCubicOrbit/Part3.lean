import Conjectures.LanglandsBridges.FFourRegularCubicOrbit.Part2

open scoped BigOperators

namespace F4CubicOrbit

def f4_D_col_rows (i : Fin 24) (j : Fin 52) : List (Fin 52) :=
  if j.val < 4 then [⟨4 + i.val, by omega⟩]
  else if j.val = 28 + i.val then [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  else
    let s := f4_sum_idx ⟨i.val, by omega⟩ ⟨j.val - 4, by omega⟩
    if h : 0 < s then
      [⟨3 + s, by have := f4_sum_idx_le48 ⟨i.val, by omega⟩ ⟨j.val - 4, by omega⟩; omega⟩]
    else []

def f4_D_col_pos (i : Fin 24) (j : Fin 52) : List (Fin 52 × ℤ) :=
  (f4_D_col_rows i j).filterMap (fun l =>
    let v := f4_br52 ⟨4 + i.val, by omega⟩ j l
    if v = 0 then none else some (l, v))

theorem f4_D_col_rows_nodup (i : Fin 24) (j : Fin 52) : (f4_D_col_rows i j).Nodup := by
  dsimp [f4_D_col_rows]
  split_ifs
  · exact List.nodup_singleton _
  · decide
  · exact List.nodup_singleton _
  · exact List.nodup_nil

theorem f4_D_col_rows_complete (i : Fin 24) (j l : Fin 52)
    (hnot : l ∉ f4_D_col_rows i j) : f4_br52 ⟨4 + i.val, by omega⟩ j l = 0 := by
  dsimp only [f4_br52, f4_mk_br, f4_br_base]
  by_cases hj4 : j.val < 4
  · have nh : ¬ (4 ≤ 4 + i.val ∧ 4 ≤ j.val) := by omega
    have hi4 : ¬ (4 + i.val < 4) := by omega
    simp only [nh, hi4, hj4, ↓reduceDIte]
    by_cases hli : l = ⟨4 + i.val, by omega⟩
    · exfalso; apply hnot; dsimp [f4_D_col_rows]; rw [if_pos hj4, List.mem_singleton]; exact hli
    · exact if_neg hli
  · have hge : 4 ≤ 4 + i.val ∧ 4 ≤ j.val := by omega
    have hi4 : ¬ (4 + i.val < 4) := by omega
    rw [dif_pos hge]
    simp only [hi4, hj4, ↓reduceDIte]
    have ha_eq : (⟨4 + i.val - 4, by omega⟩ : Fin 48) = ⟨i.val, by omega⟩ := by ext; dsimp; omega
    rw [ha_eq]
    let a : Fin 48 := ⟨i.val, by omega⟩
    let b : Fin 48 := ⟨j.val - 4, by omega⟩
    have hneg_a : f4_neg48 a = ⟨24 + i.val, by omega⟩ := by
      dsimp [f4_neg48, a]; rw [dif_pos i.isLt]; ext; dsimp; omega
    change (if b ≠ f4_neg48 a ∧ f4_sum_idx a b > 0 ∧ l.val = f4_sum_idx a b + 3 then f4_N0 a b
      else if b = f4_neg48 a then
        if hl : l.val < 4 then f4_rt48 a ⟨l.val, hl⟩ * f4_len ⟨l.val, hl⟩ / f4_Bf (f4_rt48 a) (f4_rt48 a)
        else 0
      else 0) = 0
    by_cases hbn : b = f4_neg48 a
    · have hc1 : ¬ (b ≠ f4_neg48 a ∧ f4_sum_idx a b > 0 ∧ l.val = f4_sum_idx a b + 3) := fun h => h.1 hbn
      rw [if_neg hc1, if_pos hbn]
      by_cases hl4 : l.val < 4
      · exfalso; apply hnot
        have hj28 : j.val = 28 + i.val := by
          have := congr_arg Fin.val (hbn.trans hneg_a); dsimp [b] at this; omega
        dsimp [f4_D_col_rows]; rw [if_neg hj4, if_pos hj28]
        rcases l with ⟨lv, _⟩; interval_cases lv <;> simp
      · exact dif_neg hl4
    · rw [if_neg hbn]
      by_cases hcond : b ≠ f4_neg48 a ∧ f4_sum_idx a b > 0 ∧ l.val = f4_sum_idx a b + 3
      · exfalso; apply hnot
        have hj28 : j.val ≠ 28 + i.val := fun heq => hbn (by rw [hneg_a]; ext; dsimp [b]; omega)
        dsimp [f4_D_col_rows]; rw [if_neg hj4, if_neg hj28, dif_pos hcond.2.1, List.mem_singleton]
        ext; dsimp; have := hcond.2.2; dsimp [a, b] at this; omega
      · exact if_neg hcond

def f4_vec_D {A : Type*} [CommRing A] (i : Fin 24) (v : Fin 52 → A) (j : Fin 52) : A :=
  ((f4_D_col_pos i j).map (fun p => v p.1 * (p.2 : A))).sum

theorem f4_vec_D_eq_sum {A : Type*} [CommRing A] (i : Fin 24) (v : Fin 52 → A) (j : Fin 52) :
    f4_vec_D i v j = ∑ l : Fin 52, v l * f4_D52 A ⟨i.val, by omega⟩ l j := by
  have hsub : f4_vec_D i v j =
      ((f4_D_col_rows i j).map (fun l => v l * f4_D52 A ⟨i.val, by omega⟩ l j)).sum := by
    dsimp only [f4_vec_D, f4_D_col_pos, f4_D52, Matrix.of_apply]
    induction (f4_D_col_rows i j) with
    | nil => rfl
    | cons l ls ih =>
        dsimp only [List.filterMap_cons]
        split_ifs with hv
        · rw [List.map_cons, List.sum_cons, ih, hv]; simp
        · simp only [List.map_cons, List.sum_cons, ih]
  rw [hsub]
  symm
  apply f4_sum_eq_nodup_list (f4_D_col_rows i j) (f4_D_col_rows_nodup i j)
  intro l hl_not
  dsimp [f4_D52]; rw [f4_D_col_rows_complete i j l hl_not]; simp

def f4_vec_step {A : Type*} [CommRing A] (i : Fin 24) (t : A) (v : Fin 52 → A) (j : Fin 52) : A :=
  v j + t * f4_vec_D i v j - (t ^ 2) * f4_vec_D i (f4_vec_D i v) j

theorem f4_vec_step_eq_sum {A : Type*} [CommRing A] (i : Fin 24) (t : A) (v : Fin 52 → A) (j : Fin 52) :
    f4_vec_step i t v j = ∑ l : Fin 52, v l * f4_step_pos A i t l j := by
  dsimp only [f4_vec_step, f4_step_pos]
  rw [f4_vec_D_eq_sum, f4_vec_D_eq_sum]
  simp_rw [f4_vec_D_eq_sum]
  have hd2 : (∑ l1 : Fin 52, (∑ l : Fin 52, v l * f4_D52 A ⟨i.val, by omega⟩ l l1) *
      f4_D52 A ⟨i.val, by omega⟩ l1 j) =
      ∑ l : Fin 52, v l * (f4_D52 A ⟨i.val, by omega⟩ * f4_D52 A ⟨i.val, by omega⟩) l j := by
    simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hd2]
  have hpt : ∀ l : Fin 52,
      v l * f4_step52 A ⟨i.val, by omega⟩ t l j =
      (if l = j then v l else 0) + t * (v l * f4_D52 A ⟨i.val, by omega⟩ l j) -
      (t ^ 2) * (v l * (f4_D52 A ⟨i.val, by omega⟩ * f4_D52 A ⟨i.val, by omega⟩) l j) := by
    intro l; dsimp only [f4_step52]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

def f4_vec_M_rem {A : Type*} [CommRing A] :
    ℕ → (Fin 24 → A) → (Fin 52 → A) → (Fin 52 → A)
  | 0, _, v => v
  | rem + 1, u, v =>
      if h : rem < 24 then
        let im : Fin 24 := ⟨23 - rem, by omega⟩
        f4_vec_M_rem rem u (f4_vec_step im (u im) v)
      else v

def f4_vec_M0 {A : Type*} [CommRing A] (u : Fin 24 → A) (v : Fin 52 → A) : Fin 52 → A :=
  f4_vec_M_rem 24 u v

theorem f4_vec_M_rem_eq_sum {A : Type*} [CommRing A] :
    ∀ (rem : ℕ) (u : Fin 24 → A) (v : Fin 52 → A) (j : Fin 52),
      f4_vec_M_rem rem u v j = ∑ l : Fin 52, v l * f4_M_rem A rem u l j
  | 0, _, v, j => by simp [f4_vec_M_rem, f4_M_rem, Matrix.one_apply]
  | rem + 1, u, v, j => by
      dsimp only [f4_vec_M_rem, f4_M_rem]
      split_ifs with hlt
      · rw [f4_vec_M_rem_eq_sum rem u]
        simp_rw [f4_vec_step_eq_sum, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      · simp [Matrix.one_apply]

theorem f4_vec_M0_eq_sum {A : Type*} [CommRing A] (u : Fin 24 → A) (v : Fin 52 → A) (j : Fin 52) :
    f4_vec_M0 u v j = ∑ l : Fin 52, v l * f4_M0 A u l j :=
  f4_vec_M_rem_eq_sum 24 u v j

theorem f4_vec_D_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (i : Fin 24) (v : Fin 52 → A) (j : Fin 52) :
    φ (f4_vec_D i v j) = f4_vec_D i (fun l => φ (v l)) j := by
  dsimp [f4_vec_D]
  induction (f4_D_col_pos i j) with
  | nil => exact map_zero φ
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast, ih]

theorem f4_vec_step_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (i : Fin 24) (t : A) (v : Fin 52 → A) (j : Fin 52) :
    φ (f4_vec_step i t v j) = f4_vec_step i (φ t) (fun l => φ (v l)) j := by
  dsimp [f4_vec_step]
  simp only [map_sub, map_add, map_mul, map_pow, f4_vec_D_map φ]

theorem f4_vec_M_rem_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    ∀ (rem : ℕ) (u : Fin 24 → A) (v : Fin 52 → A) (j : Fin 52),
      φ (f4_vec_M_rem rem u v j) = f4_vec_M_rem rem (fun i => φ (u i)) (fun l => φ (v l)) j
  | 0, _, _, _ => rfl
  | rem + 1, u, v, j => by
      dsimp only [f4_vec_M_rem]
      split_ifs with hlt
      · rw [f4_vec_M_rem_map φ rem u]
        congr 1; ext l; exact f4_vec_step_map φ _ _ _ l
      · rfl

def f4_xi0 {A : Type*} [CommRing A] (l : Fin 52) : A :=
  if 4 ≤ l.val ∧ l.val < 8 then 1 else 0

def f4_L0 {A : Type*} [CommRing A] (z : A) (l : Fin 52) : A :=
  if l.val = 51 then z else 0

def f4_phi0_fun {A : Type*} [CommRing A] (u : Fin 24 → A) : Fin 52 → A :=
  f4_vec_M0 u f4_xi0

theorem f4_phi0_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (u : Fin 24 → A) (j : Fin 52) :
    φ (f4_phi0_fun u j) = f4_phi0_fun (fun i => φ (u i)) j := by
  dsimp [f4_phi0_fun, f4_vec_M0]
  rw [f4_vec_M_rem_map φ 24 u]
  congr 1; ext l; dsimp [f4_xi0]; split_ifs
  · exact map_one φ
  · exact map_zero φ

 

theorem f4_D_row51_nil : ∀ i : Fin 24, f4_D_pos_fast i (51 : Fin 52) = [] := by decide

theorem f4_D52_pos_row51_zero (A : Type*) [CommRing A] (i : Fin 24) (j : Fin 52) :
    f4_D52 A ⟨i.val, by omega⟩ (51 : Fin 52) j = 0 := by
  have hsum := f4_D52_mul_row_sum ⟨i.val, by omega⟩ (51 : Fin 52) (fun r => if r = j then (1 : A) else 0)
  rw [← f4_D_pos_fast_eq i (51 : Fin 52), f4_D_row51_nil i] at hsum
  simp only [List.map_nil, List.sum_nil] at hsum
  have hlhs : (∑ r : Fin 52, f4_D52 A ⟨i.val, by omega⟩ (51 : Fin 52) r * (if r = j then (1 : A) else 0)) =
      f4_D52 A ⟨i.val, by omega⟩ (51 : Fin 52) j := by
    have h1 : ∀ r : Fin 52, f4_D52 A ⟨i.val, by omega⟩ (51 : Fin 52) r * (if r = j then (1 : A) else 0) =
        if r = j then f4_D52 A ⟨i.val, by omega⟩ (51 : Fin 52) r else 0 := fun r => by split_ifs <;> ring
    simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ j]; exact if_pos (Finset.mem_univ j)
  exact hlhs.symm.trans hsum

theorem f4_M0_row51 {A : Type*} [CommRing A] (u : Fin 24 → A) (j : Fin 52) :
    f4_M0 A u (51 : Fin 52) j = if (51 : Fin 52) = j then 1 else 0 := by
  have hstep51 : ∀ (i : Fin 24) (t : A) (r : Fin 52),
      f4_step_pos A i t (51 : Fin 52) r = if (51 : Fin 52) = r then 1 else 0 := by
    intro i t r
    change (1 : Matrix (Fin 52) (Fin 52) A) (51 : Fin 52) r +
      t * f4_D52 A ⟨i.val, by omega⟩ (51 : Fin 52) r -
      t ^ 2 * (∑ m : Fin 52, f4_D52 A ⟨i.val, by omega⟩ (51 : Fin 52) m * f4_D52 A ⟨i.val, by omega⟩ m r) = _
    simp_rw [f4_D52_pos_row51_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, sub_zero]
    rfl
  have hrem : ∀ rem : ℕ, f4_M_rem A rem u (51 : Fin 52) j =
      if (51 : Fin 52) = j then 1 else 0 := by
    intro rem; induction rem with
    | zero => rfl
    | succ rem ih =>
        dsimp only [f4_M_rem]
        by_cases hlt : rem < 24
        · rw [dif_pos hlt, Matrix.mul_apply]
          have hterm : ∀ m : Fin 52,
              f4_step_pos A ⟨23 - rem, by omega⟩ (u ⟨23 - rem, by omega⟩) (51 : Fin 52) m * f4_M_rem A rem u m j =
              if (51 : Fin 52) = m then f4_M_rem A rem u m j else 0 := by
            intro m; rw [hstep51]; split_ifs <;> ring
          simp_rw [hterm]
          rw [Finset.sum_ite_eq Finset.univ (51 : Fin 52), if_pos (Finset.mem_univ _), ih]
        · rw [dif_neg hlt]; rfl
  exact hrem 24

theorem f4_L0_act_M0 {A : Type*} [CommRing A] (z : A) (u : Fin 24 → A) (j : Fin 52) :
    (∑ l : Fin 52, f4_L0 z l * f4_M0 A u l j) = f4_L0 z j := by
  have h1 : ∀ l : Fin 52, f4_L0 z l * f4_M0 A u l j =
      if l = (51 : Fin 52) then z * f4_M0 A u (51 : Fin 52) j else 0 := by
    intro l; dsimp only [f4_L0]
    by_cases hl : l.val = 51
    · have hlf : l = (51 : Fin 52) := Fin.ext hl
      rw [if_pos hl, if_pos hlf, hlf]
    · have hlf : l ≠ (51 : Fin 52) := fun h => hl (congr_arg Fin.val h)
      rw [if_neg hl, if_neg hlf, zero_mul]
  simp_rw [h1]
  have hsum : (∑ l : Fin 52, if l = (51 : Fin 52) then z * f4_M0 A u (51 : Fin 52) j else 0) =
      z * f4_M0 A u (51 : Fin 52) j := by
    let g : Fin 52 → A := fun _ => z * f4_M0 A u (51 : Fin 52) j
    change (∑ l : Fin 52, if l = (51 : Fin 52) then g l else 0) = g (51 : Fin 52)
    rw [Finset.sum_ite_eq' Finset.univ (51 : Fin 52), if_pos (Finset.mem_univ _)]
  rw [hsum, f4_M0_row51]
  dsimp [f4_L0]
  by_cases hj : j.val = 51
  · have hjf : (51 : Fin 52) = j := Fin.ext hj.symm
    rw [if_pos hjf, if_pos hj, mul_one]
  · have hjf : (51 : Fin 52) ≠ j := fun h => hj (congr_arg Fin.val h).symm
    rw [if_neg hjf, if_neg hj, mul_zero]

 

def f4_piv (i : Fin 24) : Fin 52 :=
  (ite (i.val<12) (ite (i.val<6) (ite (i.val<3) (ite (i.val<1) ⟨0, by decide⟩ (ite (i.val<2) ⟨1, by decide⟩ ⟨2, by decide⟩)) (ite (i.val<4) ⟨3, by decide⟩ (ite (i.val<5) ⟨28, by decide⟩ ⟨29, by decide⟩))) (ite (i.val<9) (ite (i.val<7) ⟨31, by decide⟩ (ite (i.val<8) ⟨32, by decide⟩ ⟨33, by decide⟩)) (ite (i.val<10) ⟨34, by decide⟩ (ite (i.val<11) ⟨35, by decide⟩ ⟨37, by decide⟩)))) (ite (i.val<18) (ite (i.val<15) (ite (i.val<13) ⟨0, by decide⟩ (ite (i.val<14) ⟨38, by decide⟩ ⟨39, by decide⟩)) (ite (i.val<16) ⟨40, by decide⟩ (ite (i.val<17) ⟨41, by decide⟩ ⟨43, by decide⟩))) (ite (i.val<21) (ite (i.val<19) ⟨44, by decide⟩ (ite (i.val<20) ⟨45, by decide⟩ ⟨46, by decide⟩)) (ite (i.val<22) ⟨48, by decide⟩ (ite (i.val<23) ⟨49, by decide⟩ ⟨50, by decide⟩)))))

def f4_C0_fun {A : Type*} [CommRing A] (u : Fin 24 → A) (i : Fin 24) : A :=
  if i = (12 : Fin 24) then u (12 : Fin 24) else f4_phi0_fun u (f4_piv i)

def f4_A_mul {A : Type*} [CommRing A] (u : Fin 24 → A) (i : Fin 24) : A :=
  (ite (i.val<12) (ite (i.val<6) (ite (i.val<3) (ite (i.val<1) (u ⟨2, by decide⟩ + u ⟨3, by decide⟩) (ite (i.val<2) (u ⟨1, by decide⟩ + u ⟨2, by decide⟩ + u ⟨3, by decide⟩) (u ⟨0, by decide⟩ + u ⟨1, by decide⟩ + (-u ⟨2, by decide⟩)))) (ite (i.val<4) (u ⟨0, by decide⟩ + u ⟨1, by decide⟩) (ite (i.val<5) ((-u ⟨4, by decide⟩)) (u ⟨4, by decide⟩ + u ⟨5, by decide⟩)))) (ite (i.val<9) (ite (i.val<7) (u ⟨6, by decide⟩) (ite (i.val<8) (u ⟨7, by decide⟩) (u ⟨7, by decide⟩ + u ⟨8, by decide⟩ + u ⟨9, by decide⟩))) (ite (i.val<10) (u ⟨9, by decide⟩) (ite (i.val<11) (u ⟨10, by decide⟩ + u ⟨11, by decide⟩) (u ⟨11, by decide⟩ + u ⟨12, by decide⟩))))) (ite (i.val<18) (ite (i.val<15) (ite (i.val<13) (u ⟨12, by decide⟩) (ite (i.val<14) (u ⟨13, by decide⟩ + u ⟨14, by decide⟩) (u ⟨14, by decide⟩))) (ite (i.val<16) (u ⟨14, by decide⟩ + u ⟨15, by decide⟩) (ite (i.val<17) ((-u ⟨16, by decide⟩)) (u ⟨17, by decide⟩)))) (ite (i.val<21) (ite (i.val<19) (u ⟨18, by decide⟩) (ite (i.val<20) (u ⟨18, by decide⟩ + u ⟨19, by decide⟩) (u ⟨20, by decide⟩))) (ite (i.val<22) (u ⟨21, by decide⟩) (ite (i.val<23) (u ⟨22, by decide⟩) (u ⟨23, by decide⟩))))))

def f4_Ainv_mul {A : Type*} [CommRing A] (d : Fin 24 → A) (i : Fin 24) : A :=
  (ite (i.val<12) (ite (i.val<6) (ite (i.val<3) (ite (i.val<1) (d ⟨0, by decide⟩ + (-d ⟨1, by decide⟩) + d ⟨3, by decide⟩) (ite (i.val<2) ((-d ⟨0, by decide⟩) + d ⟨1, by decide⟩) ((-d ⟨2, by decide⟩) + d ⟨3, by decide⟩))) (ite (i.val<4) (d ⟨0, by decide⟩ + d ⟨2, by decide⟩ + (-d ⟨3, by decide⟩)) (ite (i.val<5) ((-d ⟨4, by decide⟩)) (d ⟨4, by decide⟩ + d ⟨5, by decide⟩)))) (ite (i.val<9) (ite (i.val<7) (d ⟨6, by decide⟩) (ite (i.val<8) (d ⟨7, by decide⟩) ((-d ⟨7, by decide⟩) + d ⟨8, by decide⟩ + (-d ⟨9, by decide⟩)))) (ite (i.val<10) (d ⟨9, by decide⟩) (ite (i.val<11) (d ⟨10, by decide⟩ + (-d ⟨11, by decide⟩) + d ⟨12, by decide⟩) (d ⟨11, by decide⟩ + (-d ⟨12, by decide⟩)))))) (ite (i.val<18) (ite (i.val<15) (ite (i.val<13) (d ⟨12, by decide⟩) (ite (i.val<14) (d ⟨13, by decide⟩ + (-d ⟨14, by decide⟩)) (d ⟨14, by decide⟩))) (ite (i.val<16) ((-d ⟨14, by decide⟩) + d ⟨15, by decide⟩) (ite (i.val<17) ((-d ⟨16, by decide⟩)) (d ⟨17, by decide⟩)))) (ite (i.val<21) (ite (i.val<19) (d ⟨18, by decide⟩) (ite (i.val<20) ((-d ⟨18, by decide⟩) + d ⟨19, by decide⟩) (d ⟨20, by decide⟩))) (ite (i.val<22) (d ⟨21, by decide⟩) (ite (i.val<23) (d ⟨22, by decide⟩) (d ⟨23, by decide⟩))))))

theorem f4_A_Ainv {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (d : Fin 24 → A) (i : Fin 24) :
    f4_A_mul (f4_Ainv_mul d) i = d i := by
  fin_cases i
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring

theorem f4_Ainv_A {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (u : Fin 24 → A) (i : Fin 24) :
    f4_Ainv_mul (f4_A_mul u) i = u i := by
  fin_cases i
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring
  · dsimp [f4_A_mul, f4_Ainv_mul]; try ring


 

def f4_w52 (j : Fin 52) : ℤ := 1 - f4_ht (f4_rt52 j)

def f4_dxi0 (i : Fin 24) (j : Fin 52) : ℤ := f4_vec_D i f4_xi0 j

theorem f4_wt_mono : ∀ a b : Fin 24, a.val ≤ b.val → f4_wt a ≤ f4_wt b := by decide

theorem f4_w52_props : ∀ j : Fin 52,
    (f4_w52 j = 0 ↔ 4 ≤ j.val ∧ j.val < 8) ∧
    (f4_w52 j = 12 ↔ j.val = 51) := by decide

theorem f4_D_col_wt : ∀ (i : Fin 24) (j : Fin 52),
    ∀ p ∈ f4_D_col_pos i j, f4_w52 p.1 = f4_w52 j - (f4_wt i : ℤ) := by decide

theorem f4_piv_props : ∀ i : Fin 24, i ≠ (12 : Fin 24) →
    f4_w52 (f4_piv i) = (f4_wt i : ℤ) ∧ (f4_piv i).val ≠ 51 ∧
    ¬ (4 ≤ (f4_piv i).val ∧ (f4_piv i).val < 8) := by decide

theorem f4_A_mul_matches_phi : ∀ (H : ℕ), 1 ≤ H → H ≤ 11 →
    ∀ (i : Fin 24), f4_wt i = H → i ≠ (12 : Fin 24) →
      ∀ (k : Fin 24),
        ((if f4_wt k = H then f4_dxi0 k (f4_piv i) else 0) -
          f4_A_mul (fun r => if r = k then (1 : ℤ) else 0) i) % 3 = 0 := by decide

theorem f4_A_mul_wt_local {A : Type*} [CommRing A] (u1 u2 : Fin 24 → A) (i : Fin 24)
    (h : ∀ k : Fin 24, f4_wt k = f4_wt i → u1 k = u2 k) :
    f4_A_mul u1 i = f4_A_mul u2 i := by
  fin_cases i <;> dsimp [f4_A_mul]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]

theorem f4_Ainv_mul_wt_local {A : Type*} [CommRing A] (d1 d2 : Fin 24 → A) (i : Fin 24)
    (h : ∀ k : Fin 24, f4_wt k = f4_wt i → d1 k = d2 k) :
    f4_Ainv_mul d1 i = f4_Ainv_mul d2 i := by
  fin_cases i <;> dsimp [f4_Ainv_mul]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]
  · repeat rw [h _ (by decide)]

theorem f4_A_mul_linear_sum {A : Type*} [CommRing A] (u : Fin 24 → A) (i : Fin 24) :
    f4_A_mul u i = ∑ k : Fin 24, ((f4_A_mul (fun r => if r = k then (1 : ℤ) else 0) i : ℤ) : A) * u k := by
  have hsum : (∑ k : Fin 24, ((f4_A_mul (fun r => if r = k then (1 : ℤ) else 0) i : ℤ) : A) * u k) =
      (((List.finRange 24).map (fun k => ((f4_A_mul (fun r => if r = k then (1 : ℤ) else 0) i : ℤ) : A) * u k)).sum) := by
    apply f4_sum_eq_nodup_list (List.finRange 24) (List.nodup_finRange 24)
    intro k hk; exact absurd (List.mem_finRange k) hk
  rw [hsum]
  fin_cases i <;> (simp [f4_A_mul, List.finRange]; try ring)

def f4_is_xi_like {A : Type*} [CommRing A] (v : Fin 52 → A) : Prop :=
  (∀ j : Fin 52, f4_w52 j < 0 → v j = 0) ∧
  (∀ j : Fin 52, f4_w52 j = 0 → v j = f4_xi0 j)

theorem f4_xi0_is_xi_like {A : Type*} [CommRing A] : f4_is_xi_like (f4_xi0 : Fin 52 → A) := by
  refine ⟨fun j hj => ?_, fun _ _ => rfl⟩
  dsimp [f4_xi0]
  have hnot : ¬ (4 ≤ j.val ∧ j.val < 8) := fun h => by
    have := (f4_w52_props j).1.mpr h; omega
  exact if_neg hnot

theorem f4_vec_D_zero_below {A : Type*} [CommRing A] (i : Fin 24) (v : Fin 52 → A)
    (B : ℤ) (hv : ∀ l : Fin 52, f4_w52 l < B → v l = 0)
    (j : Fin 52) (hj : f4_w52 j < B + (f4_wt i : ℤ)) : f4_vec_D i v j = 0 := by
  dsimp [f4_vec_D]
  have h0 : ∀ p ∈ f4_D_col_pos i j, v p.1 * (p.2 : A) = 0 := by
    intro p hp
    have hw := f4_D_col_wt i j p hp
    rw [hv p.1 (by omega), zero_mul]
  rw [List.sum_eq_zero]; intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact h0 p hp

theorem f4_vec_step_xi_like {A : Type*} [CommRing A] (i : Fin 24) (t : A)
    (v : Fin 52 → A) (hv : f4_is_xi_like v) : f4_is_xi_like (f4_vec_step i t v) := by
  have hi_pos : 1 ≤ (f4_wt i : ℤ) := by exact_mod_cast (f4_wt_props i).1
  have hd0 : ∀ j : Fin 52, f4_w52 j ≤ 0 → f4_vec_D i v j = 0 := fun j hj =>
    f4_vec_D_zero_below i v 0 hv.1 j (by omega)
  have hd20 : ∀ j : Fin 52, f4_w52 j ≤ 0 → f4_vec_D i (f4_vec_D i v) j = 0 := fun j hj =>
    f4_vec_D_zero_below i (f4_vec_D i v) 0 (fun l hl => hd0 l (by omega)) j (by omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · dsimp [f4_vec_step]; rw [hv.1 j hj, hd0 j (by omega), hd20 j (by omega)]; ring
  · dsimp [f4_vec_step]; rw [hv.2 j hj, hd0 j (by omega), hd20 j (by omega)]; ring

theorem f4_vec_M_rem_xi_like {A : Type*} [CommRing A] :
    ∀ (rem : ℕ) (u : Fin 24 → A) (v : Fin 52 → A), f4_is_xi_like v →
      f4_is_xi_like (f4_vec_M_rem rem u v)
  | 0, _, _, hv => hv
  | rem + 1, u, v, hv => by
      dsimp only [f4_vec_M_rem]; split_ifs with hlt
      · exact f4_vec_M_rem_xi_like rem u _ (f4_vec_step_xi_like _ _ v hv)
      · exact hv

theorem f4_vec_step_ge_H {A : Type*} [CommRing A] (H : ℕ) (hH : 1 ≤ H)
    (i : Fin 24) (hiH : H ≤ f4_wt i) (t : A) (v : Fin 52 → A) (hv : f4_is_xi_like v) :
    (∀ j : Fin 52, f4_w52 j < (H : ℤ) → f4_vec_step i t v j = v j) ∧
    (∀ j : Fin 52, f4_w52 j = (H : ℤ) →
      f4_vec_step i t v j = v j +
        (if f4_wt i = H then (f4_dxi0 i j : A) * t else 0)) := by
  have hd_lt : ∀ j : Fin 52, f4_w52 j < (H : ℤ) → f4_vec_D i v j = 0 := fun j hj =>
    f4_vec_D_zero_below i v 0 hv.1 j (by omega)
  have hd2_le : ∀ j : Fin 52, f4_w52 j ≤ (H : ℤ) → f4_vec_D i (f4_vec_D i v) j = 0 := fun j hj =>
    f4_vec_D_zero_below i (f4_vec_D i v) (H : ℤ) hd_lt j (by omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · dsimp [f4_vec_step]; rw [hd_lt j hj, hd2_le j (by omega)]; ring
  · dsimp [f4_vec_step]; rw [hd2_le j (by omega)]
    by_cases heq : f4_wt i = H
    · rw [if_pos heq]
      have hd_xi : f4_vec_D i v j = (f4_dxi0 i j : A) := by
        dsimp only [f4_vec_D, f4_dxi0]
        have hcw := f4_D_col_wt i j
        generalize f4_D_col_pos i j = L at hcw ⊢
        induction L with
        | nil => simp
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
            have hp0 : f4_w52 p.1 = 0 := by have := hcw p List.mem_cons_self; omega
            have hcast_xi : v p.1 = ((f4_xi0 p.1 : ℤ) : A) := by
              rw [hv.2 p.1 hp0]; dsimp only [f4_xi0]; split_ifs <;> norm_num
            rw [hcast_xi, ih (fun q hq => hcw q (List.mem_cons_of_mem _ hq))]; simp
      rw [hd_xi]; ring
    · rw [if_neg heq]
      have hd0 : f4_vec_D i v j = 0 := f4_vec_D_zero_below i v 0 hv.1 j (by omega)
      rw [hd0]; ring

theorem f4_vec_step_zero {A : Type*} [CommRing A] (i : Fin 24) (v : Fin 52 → A) :
    f4_vec_step i 0 v = v := by
  ext j; dsimp [f4_vec_step]; ring

theorem f4_vec_M_rem_zero_on {A : Type*} [CommRing A] :
    ∀ (rem : ℕ) (u : Fin 24 → A) (v : Fin 52 → A),
      (∀ i : Fin 24, 24 - rem ≤ i.val → u i = 0) → f4_vec_M_rem rem u v = v := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ rem ih =>
      intro u v hu; dsimp only [f4_vec_M_rem]
      split_ifs with hlt
      · rw [hu ⟨23 - rem, by omega⟩ (by dsimp; omega), f4_vec_step_zero]
        exact ih u v (fun i hi => hu i (by omega))
      · rfl

theorem f4_vec_M_rem_ge_H {A : Type*} [CommRing A] (H : ℕ) (hH1 : 1 ≤ H) :
    ∀ (rem : ℕ), rem ≤ 24 →
      (∀ i : Fin 24, 24 - rem ≤ i.val → H ≤ f4_wt i) →
      ∀ (u : Fin 24 → A) (v : Fin 52 → A), f4_is_xi_like v →
        (∀ j : Fin 52, f4_w52 j < (H : ℤ) → f4_vec_M_rem rem u v j = v j) ∧
        (∀ j : Fin 52, f4_w52 j = (H : ℤ) →
          f4_vec_M_rem rem u v j = v j +
            ∑ i : Fin 24, if 24 - rem ≤ i.val ∧ f4_wt i = H then
              (f4_dxi0 i j : A) * u i else 0) := by
  intro rem; induction rem with
  | zero =>
      intro _ _ u v _
      refine ⟨fun _ _ => rfl, fun j _ => ?_⟩
      dsimp [f4_vec_M_rem]
      have hs0 : (∑ i : Fin 24, if 24 ≤ i.val ∧ f4_wt i = H then
          (f4_dxi0 i j : A) * u i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; exact if_neg (fun h => absurd i.isLt (by omega))
      rw [hs0, add_zero]
  | succ rem ih =>
      intro hrem hsuf u v hv
      have hlt : rem < 24 := by omega
      let im : Fin 24 := ⟨23 - rem, by omega⟩
      dsimp only [f4_vec_M_rem]; rw [dif_pos hlt]
      have himH : H ≤ f4_wt im := hsuf im (by dsimp [im]; omega)
      have hstep := f4_vec_step_ge_H H hH1 im himH (u im) v hv
      have hv' : f4_is_xi_like (f4_vec_step im (u im) v) := f4_vec_step_xi_like im (u im) v hv
      have ⟨ih1, ih2⟩ := ih (by omega) (fun i hi => hsuf i (by omega)) u _ hv'
      refine ⟨fun j hj => (ih1 j hj).trans (hstep.1 j hj), fun j hj => ?_⟩
      rw [ih2 j hj, hstep.2 j hj, add_assoc]; congr 1
      have hsplit : ∀ i : Fin 24,
          (if 24 - (rem + 1) ≤ i.val ∧ f4_wt i = H then (f4_dxi0 i j : A) * u i else 0) =
          (if i = im then (if f4_wt im = H then (f4_dxi0 im j : A) * u im else 0) else 0) +
          (if 24 - rem ≤ i.val ∧ f4_wt i = H then (f4_dxi0 i j : A) * u i else 0) := by
        intro i
        by_cases hi : i = im
        · subst hi
          have h1 : 24 - (rem + 1) ≤ im.val := by dsimp [im]; omega
          have h2 : ¬ (24 - rem ≤ im.val) := by dsimp [im]; omega
          simp only [↓reduceIte, h1, true_and, h2, false_and, add_zero]
        · have hne_val : i.val ≠ 23 - rem := fun h => hi (Fin.ext (by dsimp [im]; omega))
          have heqv : (24 - (rem + 1) ≤ i.val) ↔ (24 - rem ≤ i.val) := by omega
          simp only [hi, ↓reduceIte, zero_add, heqv]
      simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ im, if_pos (Finset.mem_univ im)]

theorem f4_vec_M0_decomp {A : Type*} [CommRing A] (H : ℕ) (hH1 : 1 ≤ H)
    (u : Fin 24 → A) (v0 : Fin 52 → A) (hv0 : f4_is_xi_like v0) :
    let u_lt : Fin 24 → A := fun i => if f4_wt i < H then u i else 0
    (∀ j : Fin 52, f4_w52 j < (H : ℤ) → f4_vec_M0 u v0 j = f4_vec_M0 u_lt v0 j) ∧
    (∀ j : Fin 52, f4_w52 j = (H : ℤ) →
      f4_vec_M0 u v0 j = f4_vec_M0 u_lt v0 j +
        ∑ i : Fin 24, if f4_wt i = H then (f4_dxi0 i j : A) * u i else 0) := by
  intro u_lt
  have hgen : ∀ (rem : ℕ), rem ≤ 24 → ∀ (v : Fin 52 → A), f4_is_xi_like v →
      (∀ j : Fin 52, f4_w52 j < (H : ℤ) → f4_vec_M_rem rem u v j = f4_vec_M_rem rem u_lt v j) ∧
      (∀ j : Fin 52, f4_w52 j = (H : ℤ) →
        f4_vec_M_rem rem u v j = f4_vec_M_rem rem u_lt v j +
          ∑ i : Fin 24, if 24 - rem ≤ i.val ∧ f4_wt i = H then
            (f4_dxi0 i j : A) * u i else 0) := by
    intro rem; induction rem with
    | zero =>
        intro _ v _
        refine ⟨fun _ _ => rfl, fun j _ => ?_⟩
        dsimp [f4_vec_M_rem]
        have hs0 : (∑ i : Fin 24, if 24 ≤ i.val ∧ f4_wt i = H then
            (f4_dxi0 i j : A) * u i else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _; exact if_neg (fun h => absurd i.isLt (by omega))
        rw [hs0, add_zero]
    | succ rem ih =>
        intro hrem v hv
        have hlt : rem < 24 := by omega
        let im : Fin 24 := ⟨23 - rem, by omega⟩
        by_cases him : f4_wt im < H
        · dsimp only [f4_vec_M_rem]; rw [dif_pos hlt, dif_pos hlt]
          have hu_im : u_lt im = u im := if_pos him
          rw [hu_im]
          have ⟨ih1, ih2⟩ := ih (by omega) _ (f4_vec_step_xi_like im (u im) v hv)
          refine ⟨ih1, fun j hj => (ih2 j hj).trans ?_⟩
          congr 1; apply Finset.sum_congr rfl; intro i _
          have heqv : (24 - rem ≤ i.val ∧ f4_wt i = H) ↔ (24 - (rem + 1) ≤ i.val ∧ f4_wt i = H) := by
            constructor
            · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · intro ⟨h1, h2⟩
              have hne : i.val ≠ 23 - rem := fun h => by
                have : i = im := Fin.ext (by dsimp [im]; omega)
                rw [this] at h2; omega
              exact ⟨by omega, h2⟩
          simp only [heqv]
        · have hsuf : ∀ i : Fin 24, 24 - (rem + 1) ≤ i.val → H ≤ f4_wt i := by
            intro i hi
            have hle : im.val ≤ i.val := by dsimp [im]; omega
            have := f4_wt_mono im i hle; omega
          have hult0 : f4_vec_M_rem (rem + 1) u_lt v = v :=
            f4_vec_M_rem_zero_on (rem + 1) u_lt v (fun i hi => if_neg (by have := hsuf i hi; omega))
          rw [hult0]
          exact f4_vec_M_rem_ge_H H hH1 (rem + 1) hrem hsuf u v hv
  have ⟨h1, h2⟩ := hgen 24 (le_refl 24) v0 hv0
  refine ⟨h1, fun j hj => (h2 j hj).trans ?_⟩
  congr 1; apply Finset.sum_congr rfl; intro i _; simp

theorem f4_phi0_decomp {A : Type*} [CommRing A] (H : ℕ) (hH1 : 1 ≤ H)
    (u : Fin 24 → A) :
    let u_lt : Fin 24 → A := fun i => if f4_wt i < H then u i else 0
    (∀ j : Fin 52, f4_w52 j < (H : ℤ) → f4_phi0_fun u j = f4_phi0_fun u_lt j) ∧
    (∀ j : Fin 52, f4_w52 j = (H : ℤ) →
      f4_phi0_fun u j = f4_phi0_fun u_lt j +
        ∑ i : Fin 24, if f4_wt i = H then (f4_dxi0 i j : A) * u i else 0) :=
  f4_vec_M0_decomp H hH1 u f4_xi0 f4_xi0_is_xi_like

theorem f4_vec_D_scale {A : Type*} [CommRing A] (c : A) (i : Fin 24)
    (v vs : Fin 52 → A) (hv : ∀ j : Fin 52, f4_w52 j < 0 → v j = 0)
    (hvs0 : ∀ j : Fin 52, f4_w52 j < 0 → vs j = 0)
    (hvs : ∀ j : Fin 52, 0 ≤ f4_w52 j → vs j = c ^ (f4_w52 j).toNat * v j) :
    (∀ j : Fin 52, f4_w52 j < 0 → c ^ f4_wt i * f4_vec_D i vs j = 0) ∧
    (∀ j : Fin 52, 0 ≤ f4_w52 j →
      c ^ f4_wt i * f4_vec_D i vs j = c ^ (f4_w52 j).toNat * f4_vec_D i v j) := by
  have hi_pos : 1 ≤ (f4_wt i : ℤ) := by exact_mod_cast (f4_wt_props i).1
  refine ⟨fun j hj => by rw [f4_vec_D_zero_below i vs 0 hvs0 j (by omega), mul_zero], fun j hj => ?_⟩
  dsimp only [f4_vec_D]
  have hcw := f4_D_col_wt i j
  generalize f4_D_col_pos i j = L at hcw ⊢
  induction L with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih (fun q hq => hcw q (List.mem_cons_of_mem _ hq))]
      congr 1
      have hpw := hcw p List.mem_cons_self
      by_cases hp0 : f4_w52 p.1 < 0
      · rw [hvs0 p.1 hp0, hv p.1 hp0]; ring
      · have hge0 : 0 ≤ f4_w52 p.1 := by omega
        rw [hvs p.1 hge0]
        have hnat : f4_wt i + (f4_w52 p.1).toNat = (f4_w52 j).toNat := by omega
        calc c ^ f4_wt i * (c ^ (f4_w52 p.1).toNat * v p.1 * (p.2 : A))
            = c ^ (f4_wt i + (f4_w52 p.1).toNat) * (v p.1 * (p.2 : A)) := by rw [pow_add]; ring
          _ = c ^ (f4_w52 j).toNat * (v p.1 * (p.2 : A)) := by rw [hnat]

theorem f4_phi0_scale {A : Type*} [CommRing A] (c : A) (u : Fin 24 → A) :
    (∀ j : Fin 52, f4_w52 j < 0 → f4_phi0_fun u j = 0) ∧
    (∀ j : Fin 52, 0 ≤ f4_w52 j →
      f4_phi0_fun (fun i => c ^ f4_wt i * u i) j = c ^ (f4_w52 j).toNat * f4_phi0_fun u j) := by
  have hgen : ∀ (rem : ℕ) (v vs : Fin 52 → A), f4_is_xi_like v → f4_is_xi_like vs →
      (∀ j : Fin 52, 0 ≤ f4_w52 j → vs j = c ^ (f4_w52 j).toNat * v j) →
      f4_is_xi_like (f4_vec_M_rem rem u v) ∧
      (∀ j : Fin 52, 0 ≤ f4_w52 j →
        f4_vec_M_rem rem (fun i => c ^ f4_wt i * u i) vs j =
          c ^ (f4_w52 j).toNat * f4_vec_M_rem rem u v j) := by
    intro rem; induction rem with
    | zero => intro v vs hv _ hvs; exact ⟨hv, hvs⟩
    | succ rem ih =>
        intro v vs hv hvs_xi hvs
        dsimp only [f4_vec_M_rem]
        split_ifs with hlt
        · let im : Fin 24 := ⟨23 - rem, by omega⟩
          apply ih _ _ (f4_vec_step_xi_like im (u im) v hv)
            (f4_vec_step_xi_like im (c ^ f4_wt im * u im) vs hvs_xi)
          intro j hj
          have hd1 := f4_vec_D_scale c im v vs hv.1 hvs_xi.1 hvs
          have hd2 := f4_vec_D_scale c im (f4_vec_D im v) (fun l => c ^ f4_wt im * f4_vec_D im vs l)
            (fun l hl => f4_vec_D_zero_below im v 0 hv.1 l (by have := (f4_wt_props im).1; omega))
            hd1.1 hd1.2
          have hd2_lin : f4_vec_D im (fun l => c ^ f4_wt im * f4_vec_D im vs l) j =
              c ^ f4_wt im * f4_vec_D im (f4_vec_D im vs) j := by
            dsimp [f4_vec_D]
            generalize f4_D_col_pos im j = L
            induction L with
            | nil => simp
            | cons p ps ihp => simp only [List.map_cons, List.sum_cons, ihp]; ring
          dsimp only [f4_vec_step]
          have h1 := hd1.2 j hj
          have h2 := hd2.2 j hj; rw [hd2_lin] at h2
          rw [hvs j hj]
          calc c ^ (f4_w52 j).toNat * v j + (c ^ f4_wt im * u im) * f4_vec_D im vs j -
                (c ^ f4_wt im * u im) ^ 2 * f4_vec_D im (f4_vec_D im vs) j
              = c ^ (f4_w52 j).toNat * v j + u im * (c ^ f4_wt im * f4_vec_D im vs j) -
                (u im ^ 2) * (c ^ f4_wt im * (c ^ f4_wt im * f4_vec_D im (f4_vec_D im vs) j)) := by ring
            _ = c ^ (f4_w52 j).toNat * (v j + u im * f4_vec_D im v j - u im ^ 2 * f4_vec_D im (f4_vec_D im v) j) := by
                rw [h2, h1]; ring
        · exact ⟨hv, hvs⟩
  have hbase : ∀ j : Fin 52, 0 ≤ f4_w52 j → (f4_xi0 : Fin 52 → A) j = c ^ (f4_w52 j).toNat * f4_xi0 j := by
    intro j hj
    by_cases h0 : f4_w52 j = 0
    · rw [h0]; simp
    · have hnot : ¬ (4 ≤ j.val ∧ j.val < 8) := fun h => h0 ((f4_w52_props j).1.mpr h)
      dsimp [f4_xi0]; rw [if_neg hnot, mul_zero]
  have ⟨hxi, hsc⟩ := hgen 24 f4_xi0 f4_xi0 f4_xi0_is_xi_like f4_xi0_is_xi_like hbase
  exact ⟨hxi.1, hsc⟩

theorem f4_C0_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (u : Fin 24 → A) (i : Fin 24) :
    φ (f4_C0_fun u i) = f4_C0_fun (fun r => φ (u r)) i := by
  dsimp [f4_C0_fun]; split_ifs
  · rfl
  · exact f4_phi0_fun_map φ u (f4_piv i)

theorem f4_C0_scale {A : Type*} [CommRing A] (c : A) (u : Fin 24 → A) (i : Fin 24) :
    f4_C0_fun (fun r => c ^ f4_wt r * u r) i = c ^ f4_wt i * f4_C0_fun u i := by
  dsimp [f4_C0_fun]
  by_cases hi : i = (12 : Fin 24)
  · subst hi; simp
  · rw [if_neg hi, if_neg hi]
    have hw := (f4_piv_props i hi).1
    have hge0 : 0 ≤ f4_w52 (f4_piv i) := by omega
    rw [(f4_phi0_scale c u).2 (f4_piv i) hge0]
    have htn : (f4_w52 (f4_piv i)).toNat = f4_wt i := by omega
    rw [htn]

theorem f4_C0_zero {A : Type*} [CommRing A] (i : Fin 24) :
    f4_C0_fun (fun _ : Fin 24 => (0 : A)) i = 0 := by
  dsimp [f4_C0_fun]
  by_cases hi : i = (12 : Fin 24)
  · exact if_pos hi
  · rw [if_neg hi]; dsimp [f4_phi0_fun, f4_vec_M0]
    rw [f4_vec_M_rem_zero_on 24 _ _ (fun _ _ => rfl)]
    dsimp [f4_xi0]; exact if_neg (f4_piv_props i hi).2.2

theorem f4_C0_decomp {A : Type*} [CommRing A] (h3 : (3 : A) = 0)
    (H : ℕ) (hH1 : 1 ≤ H) (hH11 : H ≤ 11) (u : Fin 24 → A) :
    let u_lt : Fin 24 → A := fun r => if f4_wt r < H then u r else 0
    (∀ i : Fin 24, f4_wt i < H → f4_C0_fun u i = f4_C0_fun u_lt i) ∧
    (∀ i : Fin 24, f4_wt i = H → f4_C0_fun u i = f4_C0_fun u_lt i + f4_A_mul u i) := by
  intro u_lt
  have hphi := f4_phi0_decomp H hH1 u
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h12 : i = (12 : Fin 24)
    · subst h12; dsimp [f4_C0_fun, u_lt]; rw [if_pos hi]
    · dsimp [f4_C0_fun]; rw [if_neg h12, if_neg h12]
      have hw := (f4_piv_props i h12).1
      exact hphi.1 (f4_piv i) (by omega)
  · by_cases h12 : i = (12 : Fin 24)
    · subst h12
      have h4 : ¬ (f4_wt (12 : Fin 24) < H) := by omega
      dsimp [f4_C0_fun, u_lt, f4_A_mul]
      rw [if_neg h4]; ring
    · dsimp [f4_C0_fun]; rw [if_neg h12, if_neg h12]
      have hw := (f4_piv_props i h12).1
      rw [hphi.2 (f4_piv i) (by omega), f4_A_mul_linear_sum u i]
      congr 1; apply Finset.sum_congr rfl; intro k _
      have hmod : (if f4_wt k = H then f4_dxi0 k (f4_piv i) else 0) % 3 =
          (f4_A_mul (fun r => if r = k then (1 : ℤ) else 0) i) % 3 := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact f4_A_mul_matches_phi H hH1 hH11 i hi h12 k
      have hm : ((if f4_wt k = H then f4_dxi0 k (f4_piv i) else 0 : ℤ) : A) =
          ((f4_A_mul (fun r => if r = k then (1 : ℤ) else 0) i : ℤ) : A) :=
        f4_int_mod3_eq h3 _ _ hmod
      rw [← hm]; split_ifs <;> simp

def f4_kappa0 {A : Type*} [CommRing A] (z : A) (i : Fin 24) : A :=
  if i.val = 10 then z
  else if i.val = 11 then -z
  else if i.val = 12 then z
  else if i.val = 20 then z ^ 2
  else 0

theorem f4_kappa0_M0 {S : Type*} [CommRing S] (z : S) :
    f4_M0 S (f4_kappa0 z) =
      f4_step_pos S (10 : Fin 24) z *
      (f4_step_pos S (11 : Fin 24) (-z) *
        (f4_step_pos S (12 : Fin 24) z * f4_step_pos S (20 : Fin 24) (z ^ 2))) := by
  dsimp [f4_M0, f4_M_rem, f4_kappa0, f4_step_pos]
  simp only [f4_step52_zero, Matrix.one_mul, Matrix.mul_one]

def f4_xi0_row : f4_RowST :=
  [((4 : Fin 52), (0, 0), 1), ((5 : Fin 52), (0, 0), 1),
   ((6 : Fin 52), (0, 0), 1), ((7 : Fin 52), (0, 0), 1)]

def f4_kap_cs_z : List (Fin 24 × ℕ × ℕ × ℤ) :=
  [((10 : Fin 24), 1, 0, 1), ((11 : Fin 24), 1, 0, -1),
   ((12 : Fin 24), 1, 0, 1), ((20 : Fin 24), 2, 0, 1)]

theorem f4_kappa0_row_ok :
    f4_row_mul_comm_pos f4_kap_cs_z f4_xi0_row =
    [((4 : Fin 52), (0, 0), 1), ((5 : Fin 52), (0, 0), 1),
     ((6 : Fin 52), (0, 0), 1), ((7 : Fin 52), (0, 0), 1),
     ((51 : Fin 52), (3, 0), 1)] := by decide

theorem f4_phi0_kappa0 {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (z : A) (j : Fin 52) :
    f4_phi0_fun (f4_kappa0 z) j = f4_xi0 j + f4_L0 (z ^ 3) j := by
  dsimp only [f4_phi0_fun]
  rw [f4_vec_M0_eq_sum]
  have hrow0 : ∀ m : Fin 52, f4_row_eval A z (1 : A) f4_xi0_row m = f4_xi0 m := by
    intro m; fin_cases m <;> (dsimp [f4_xi0_row, f4_row_eval, f4_xi0]; ring)
  have hprod : f4_comm_prod A z (1 : A) f4_kap_cs_z = f4_M0 A (f4_kappa0 z) := by
    rw [f4_kappa0_M0]; dsimp [f4_kap_cs_z, f4_comm_prod]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hz1 : ((1 : ℤ) : A) * z ^ 1 * (1 : A) ^ 0 = z := by push_cast; ring
    have hz1n : ((-1 : ℤ) : A) * z ^ 1 * (1 : A) ^ 0 = -z := by push_cast; ring
    have hz2 : ((1 : ℤ) : A) * z ^ 2 * (1 : A) ^ 0 = z ^ 2 := by push_cast; ring
    rw [hz1, hz1n, hz2]
  have hev := congr_arg (fun r => f4_row_eval A z (1 : A) r j) f4_kappa0_row_ok
  rw [f4_row_mul_comm_pos_eq, f4_row_mul_comm_list_eval h3 z (1 : A), hprod] at hev
  simp_rw [hrow0] at hev
  rw [hev]
  fin_cases j <;> (dsimp [f4_row_eval, f4_xi0, f4_L0]; ring)

theorem f4_C0_kappa0 {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (z : A) (i : Fin 24) :
    f4_C0_fun (f4_kappa0 z) i = if i = (12 : Fin 24) then z else 0 := by
  dsimp [f4_C0_fun]
  by_cases hi : i = (12 : Fin 24)
  · subst hi; simp [f4_kappa0]
  · rw [if_neg hi, if_neg hi, f4_phi0_kappa0 h3 z (f4_piv i)]
    have ⟨_, hne51, hnot_xi⟩ := f4_piv_props i hi
    dsimp [f4_xi0, f4_L0]; rw [if_neg hnot_xi, if_neg hne51, add_zero]

def f4_kappa0_mul_vec {A : Type*} [CommRing A] (z : A) (u : Fin 24 → A) : Fin 24 → A :=
  f4_left_mul (10 : Fin 24) z
    (f4_left_mul (11 : Fin 24) (-z)
      (f4_left_mul (12 : Fin 24) z
        (f4_left_mul (20 : Fin 24) (z ^ 2) u)))

theorem f4_kappa0_mul_M0 {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (z : S) (u : Fin 24 → S) :
    f4_M0 S (f4_kappa0 z) * f4_M0 S u = f4_M0 S (f4_kappa0_mul_vec z u) := by
  rw [f4_kappa0_M0]
  dsimp only [f4_kappa0_mul_vec]
  simp only [Matrix.mul_assoc, f4_left_mul_matrix h3]

def f4_row_mod_cube : f4_RowST → f4_RowST
  | [] => []
  | (col, (es, et), c) :: rest =>
      if es < 3 ∧ et < 3 then (col, (es, et), c) :: f4_row_mod_cube rest
      else f4_row_mod_cube rest

theorem f4_row_mod_cube_eval {S : Type*} [CommRing S] (z t : S)
    (hz3 : z ^ 3 = 0) (ht3 : t ^ 3 = 0) :
    ∀ (row : f4_RowST) (r : Fin 52),
      f4_row_eval S z t (f4_row_mod_cube row) r = f4_row_eval S z t row r
  | [], _ => rfl
  | (col, (es, et), c) :: rest, r => by
      dsimp only [f4_row_mod_cube]
      by_cases hlt : es < 3 ∧ et < 3
      · rw [if_pos hlt]; dsimp only [f4_row_eval]; rw [f4_row_mod_cube_eval z t hz3 ht3 rest r]
      · rw [if_neg hlt, f4_row_mod_cube_eval z t hz3 ht3 rest r]
        dsimp only [f4_row_eval]
        have hmon0 : (c : S) * z ^ es * t ^ et = 0 := by
          by_cases hes : 3 ≤ es
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hes
            rw [pow_add, hz3, zero_mul, mul_zero, zero_mul]
          · have het : 3 ≤ et := by omega
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le het
            rw [pow_add, ht3, zero_mul, mul_zero]
        by_cases hcr : col = r
        · rw [if_pos hcr, hmon0, zero_add]
        · rw [if_neg hcr, zero_add]

def f4_kap_cs_add : List (Fin 24 × ℕ × ℕ × ℤ) :=
  [((10 : Fin 24), 1, 0, 1), ((10 : Fin 24), 0, 1, 1),
   ((11 : Fin 24), 1, 0, -1), ((11 : Fin 24), 0, 1, -1),
   ((12 : Fin 24), 1, 0, 1), ((12 : Fin 24), 0, 1, 1),
   ((20 : Fin 24), 2, 0, 1), ((20 : Fin 24), 1, 1, -1), ((20 : Fin 24), 0, 2, 1)]

def f4_kap_cs_mul : List (Fin 24 × ℕ × ℕ × ℤ) :=
  [((10 : Fin 24), 1, 0, 1), ((11 : Fin 24), 1, 0, -1),
   ((12 : Fin 24), 1, 0, 1), ((20 : Fin 24), 2, 0, 1),
   ((10 : Fin 24), 0, 1, 1), ((11 : Fin 24), 0, 1, -1),
   ((12 : Fin 24), 0, 1, 1), ((20 : Fin 24), 0, 2, 1)]

theorem f4_kap_add_row_ok :
    (List.finRange 52).all (fun l =>
      let lhs := f4_row_mul_comm_pos f4_kap_cs_add [(l, (0, 0), 1)]
      let rhs := f4_row_mul_comm_pos f4_kap_cs_mul [(l, (0, 0), 1)]
      (f4_row_mod_cube (f4_row_add_scaled (-1) rhs lhs)).isEmpty) = true := by decide

theorem f4_M0_kappa0_add {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (z t : S) (hz3 : z ^ 3 = 0) (ht3 : t ^ 3 = 0) :
    f4_M0 S (f4_kappa0 (z + t)) = f4_M0 S (f4_kappa0 z) * f4_M0 S (f4_kappa0 t) := by
  have hprod_eval : ∀ (cs : List (Fin 24 × ℕ × ℕ × ℤ)) (l r : Fin 52),
      f4_row_eval S z t (f4_row_mul_comm_pos cs [(l, (0, 0), 1)]) r = f4_comm_prod S z t cs l r := by
    intro cs l r
    rw [f4_row_mul_comm_pos_eq, f4_row_mul_comm_list_eval h3 z t]
    have hbase : ∀ m : Fin 52,
        f4_row_eval S z t [(l, (0, 0), 1)] m * f4_comm_prod S z t cs m r =
        if l = m then f4_comm_prod S z t cs m r else 0 := by
      intro m; dsimp [f4_row_eval]; split_ifs <;> ring
    simp_rw [hbase]; rw [Finset.sum_ite_eq Finset.univ l, if_pos (Finset.mem_univ l)]
  have hcs_add : f4_comm_prod S z t f4_kap_cs_add = f4_M0 S (f4_kappa0 (z + t)) := by
    rw [f4_kappa0_M0]
    dsimp [f4_kap_cs_add, f4_comm_prod, f4_step_pos]
    simp only [Matrix.mul_one, ← Matrix.mul_assoc, f4_step52_add h3]
    have h10 : ((1 : ℤ) : S) * z ^ 1 * t ^ 0 + ((1 : ℤ) : S) * z ^ 0 * t ^ 1 = z + t := by push_cast; ring
    have h11 : ((-1 : ℤ) : S) * z ^ 1 * t ^ 0 + ((-1 : ℤ) : S) * z ^ 0 * t ^ 1 = -(z + t) := by push_cast; ring
    have h20 : ((1 : ℤ) : S) * z ^ 2 * t ^ 0 + (((-1 : ℤ) : S) * z ^ 1 * t ^ 1 + ((1 : ℤ) : S) * z ^ 0 * t ^ 2) = (z + t) ^ 2 := by
      calc ((1 : ℤ) : S) * z ^ 2 * t ^ 0 + (((-1 : ℤ) : S) * z ^ 1 * t ^ 1 + ((1 : ℤ) : S) * z ^ 0 * t ^ 2)
          = (z + t) ^ 2 - (3 : S) * (z * t) := by push_cast; ring
        _ = (z + t) ^ 2 := by rw [h3]; ring
    rw [h10, h11, h20]
  have hcs_mul : f4_comm_prod S z t f4_kap_cs_mul = f4_M0 S (f4_kappa0 z) * f4_M0 S (f4_kappa0 t) := by
    rw [f4_kappa0_M0 z, f4_kappa0_M0 t]
    dsimp [f4_kap_cs_mul, f4_comm_prod, f4_step_pos]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hz1 : ((1 : ℤ) : S) * z ^ 1 * t ^ 0 = z := by push_cast; ring
    have hz1n : ((-1 : ℤ) : S) * z ^ 1 * t ^ 0 = -z := by push_cast; ring
    have hz2 : ((1 : ℤ) : S) * z ^ 2 * t ^ 0 = z ^ 2 := by push_cast; ring
    have ht1 : ((1 : ℤ) : S) * z ^ 0 * t ^ 1 = t := by push_cast; ring
    have ht1n : ((-1 : ℤ) : S) * z ^ 0 * t ^ 1 = -t := by push_cast; ring
    have ht2 : ((1 : ℤ) : S) * z ^ 0 * t ^ 2 = t ^ 2 := by push_cast; ring
    rw [hz1, hz1n, hz2, ht1, ht1n, ht2]
  rw [← hcs_add, ← hcs_mul]
  have hok := f4_kap_add_row_ok
  rw [List.all_eq_true] at hok
  ext l r
  have hl := hok l (List.mem_finRange l)
  dsimp only at hl
  rw [List.isEmpty_iff] at hl
  have hev0 : f4_row_eval S z t (f4_row_mod_cube (f4_row_add_scaled (-1)
      (f4_row_mul_comm_pos f4_kap_cs_mul [(l, (0, 0), 1)])
      (f4_row_mul_comm_pos f4_kap_cs_add [(l, (0, 0), 1)]))) r = 0 := by
    rw [hl]; rfl
  rw [f4_row_mod_cube_eval z t hz3 ht3, f4_row_add_scaled_eval h3 z t,
      hprod_eval f4_kap_cs_mul l r, hprod_eval f4_kap_cs_add l r] at hev0
  push_cast at hev0
  linear_combination hev0

theorem f4_C0_at12 {A : Type*} [CommRing A] (u : Fin 24 → A) :
    f4_C0_fun u (12 : Fin 24) = u (12 : Fin 24) := if_pos rfl

theorem f4_C0_at_piv {A : Type*} [CommRing A] (u : Fin 24 → A) (i : Fin 24)
    (hi : i ≠ (12 : Fin 24)) : f4_C0_fun u i = f4_phi0_fun u (f4_piv i) := if_neg hi


def f4_D0_step {A : Type*} [CommRing A] : ℕ → (Fin 24 → A) → (Fin 24 → A)
  | 0, _ => fun _ => 0
  | H + 1, v =>
      let prev := f4_D0_step H v
      fun i =>
        if f4_wt i < H + 1 then prev i
        else if f4_wt i = H + 1 then f4_Ainv_mul (fun k => v k - f4_C0_fun prev k) i
        else 0

def f4_D0_fun {A : Type*} [CommRing A] (v : Fin 24 → A) : Fin 24 → A :=
  f4_D0_step 11 v

theorem f4_D0_step_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    ∀ (H : ℕ) (v : Fin 24 → A) (i : Fin 24),
      φ (f4_D0_step H v i) = f4_D0_step H (fun r => φ (v r)) i := by
  intro H; induction H with
  | zero => intros; exact map_zero φ
  | succ H ih =>
      intro v i; dsimp only [f4_D0_step]
      split_ifs
      · exact ih v i
      · have hAinv_map : ∀ (g : Fin 24 → A) (r : Fin 24),
            φ (f4_Ainv_mul g r) = f4_Ainv_mul (fun k => φ (g k)) r := by
          intro g r; fin_cases r <;> (dsimp [f4_Ainv_mul]; try simp only [map_add, map_neg])
        rw [hAinv_map]; congr 1; ext k
        rw [map_sub, f4_C0_fun_map φ]
        congr 2; ext r; exact ih v r
      · exact map_zero φ

theorem f4_D0_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (v : Fin 24 → A) (i : Fin 24) :
    φ (f4_D0_fun v i) = f4_D0_fun (fun r => φ (v r)) i :=
  f4_D0_step_map φ 11 v i

theorem f4_D0_step_support {A : Type*} [CommRing A] :
    ∀ (H : ℕ) (v : Fin 24 → A) (i : Fin 24), H < f4_wt i → f4_D0_step H v i = 0 := by
  intro H; induction H with
  | zero => intros; rfl
  | succ H _ => intro v i hgt; dsimp only [f4_D0_step]; rw [if_neg (by omega), if_neg (by omega)]

theorem f4_C0_D0_step_inv {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (v : Fin 24 → A) :
    ∀ (H : ℕ), H ≤ 11 → ∀ (i : Fin 24), f4_wt i ≤ H → f4_C0_fun (f4_D0_step H v) i = v i := by
  intro H; induction H with
  | zero => intro _ i hi; exact absurd hi (by have := (f4_wt_props i).1; omega)
  | succ H ih =>
      intro hH11 i hi
      set dH := f4_D0_step H v
      set dH1 := f4_D0_step (H + 1) v
      have htrunc : (fun r : Fin 24 => if f4_wt r < H + 1 then dH1 r else 0) = dH := by
        ext r; by_cases hlt : f4_wt r < H + 1
        · rw [if_pos hlt]; dsimp [dH1, f4_D0_step]; exact if_pos hlt
        · rw [if_neg hlt]; exact (f4_D0_step_support H v r (by omega)).symm
      have ⟨hdec_lt, hdec_eq⟩ := f4_C0_decomp h3 (H + 1) (by omega) hH11 dH1
      rw [htrunc] at hdec_lt hdec_eq
      by_cases hlt : f4_wt i < H + 1
      · rw [hdec_lt i hlt]; exact ih (by omega) i (by omega)
      · have heqH : f4_wt i = H + 1 := by omega
        rw [hdec_eq i heqH]
        have hloc : f4_A_mul dH1 i = f4_A_mul (f4_Ainv_mul (fun k => v k - f4_C0_fun dH k)) i := by
          apply f4_A_mul_wt_local; intro k hk; rw [heqH] at hk
          dsimp [dH1, f4_D0_step]; rw [if_neg (by omega), if_pos hk]
        rw [hloc, f4_A_Ainv h3]; ring

theorem f4_C0_D0_inv {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (v : Fin 24 → A) :
    f4_C0_fun (f4_D0_fun v) = v := by
  ext i; exact f4_C0_D0_step_inv h3 v 11 (le_refl 11) i (f4_wt_props i).2.1

theorem f4_D0_C0_step_inv {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (u : Fin 24 → A) :
    ∀ (H : ℕ), H ≤ 11 → ∀ (i : Fin 24), f4_wt i ≤ H → f4_D0_step H (f4_C0_fun u) i = u i := by
  intro H; induction H with
  | zero => intro _ i hi; exact absurd hi (by have := (f4_wt_props i).1; omega)
  | succ H ih =>
      intro hH11 i hi
      dsimp only [f4_D0_step]
      by_cases hlt : f4_wt i < H + 1
      · rw [if_pos hlt]; exact ih (by omega) i (by omega)
      · have heqH : f4_wt i = H + 1 := by omega
        rw [if_neg hlt, if_pos heqH]
        set dH := f4_D0_step H (f4_C0_fun u)
        have hdH_eq : dH = (fun r : Fin 24 => if f4_wt r < H + 1 then u r else 0) := by
          ext r; by_cases hr : f4_wt r < H + 1
          · rw [if_pos hr]; exact ih (by omega) r (by omega)
          · rw [if_neg hr]; exact f4_D0_step_support H _ r (by omega)
        have hdec := (f4_C0_decomp h3 (H + 1) (by omega) hH11 u).2
        rw [← hdH_eq] at hdec
        have hloc : f4_Ainv_mul (fun k => f4_C0_fun u k - f4_C0_fun dH k) i =
            f4_Ainv_mul (f4_A_mul u) i := by
          apply f4_Ainv_mul_wt_local; intro k hk; rw [heqH] at hk
          rw [hdec k hk]; ring
        rw [hloc, f4_Ainv_A h3]

theorem f4_D0_C0_inv {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (u : Fin 24 → A) :
    f4_D0_fun (f4_C0_fun u) = u := by
  ext i; exact f4_D0_C0_step_inv h3 u 11 (le_refl 11) i (f4_wt_props i).2.1


theorem f4_D0_ze12_eq_kappa0 {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (z : A) :
    f4_D0_fun (fun r : Fin 24 => if r = (12 : Fin 24) then z else 0) = f4_kappa0 z := by
  have hc : (fun r : Fin 24 => if r = (12 : Fin 24) then z else 0) = f4_C0_fun (f4_kappa0 z) := by
    ext r; exact (f4_C0_kappa0 h3 z r).symm
  rw [hc, f4_D0_C0_inv h3]


 

theorem f4_D0_factor_phi0 {A : Type*} [CommRing A] (h3 : (3 : A) = 0)
    (v : Fin 24 → A) (j : Fin 52) :
    f4_phi0_fun (f4_D0_fun v) j =
      f4_phi0_fun (f4_D0_fun (fun r => if r = (12 : Fin 24) then 0 else v r)) j +
        f4_L0 (v (12 : Fin 24) ^ 3) j := by
  let v0 : Fin 24 → A := fun r => if r = (12 : Fin 24) then 0 else v r
  let z : A := v (12 : Fin 24)
  let u0 : Fin 24 → A := f4_D0_fun v0
  let u_prod : Fin 24 → A := f4_kappa0_mul_vec z u0
  have hu0_C : f4_C0_fun u0 = v0 := f4_C0_D0_inv h3 v0
  have hu0_12 : u0 (12 : Fin 24) = 0 := by
    have h12 := congr_fun hu0_C (12 : Fin 24)
    rw [f4_C0_at12] at h12; simpa [v0] using h12
  have hphi_prod : ∀ m : Fin 52, f4_phi0_fun u_prod m = f4_phi0_fun u0 m + f4_L0 (z ^ 3) m := by
    intro m
    dsimp only [f4_phi0_fun]
    rw [f4_vec_M0_eq_sum, ← f4_kappa0_mul_M0 h3 z u0]
    simp_rw [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hkap : ∀ l : Fin 52,
        (∑ y : Fin 52, f4_xi0 y * f4_M0 A (f4_kappa0 z) y l) * f4_M0 A u0 l m =
        (f4_xi0 l + f4_L0 (z ^ 3) l) * f4_M0 A u0 l m := fun l => by
      rw [← f4_vec_M0_eq_sum]; change f4_phi0_fun (f4_kappa0 z) l * _ = _; rw [f4_phi0_kappa0 h3 z l]
    simp_rw [hkap, add_mul]
    rw [Finset.sum_add_distrib, ← f4_vec_M0_eq_sum, f4_L0_act_M0]
  have hC_prod : f4_C0_fun u_prod = v := by
    ext i
    by_cases hi : i = (12 : Fin 24)
    · subst hi
      rw [f4_C0_at12]
      dsimp only [u_prod, f4_kappa0_mul_vec]
      rw [(f4_left_mul_ge_wt 4 (10 : Fin 24) (by decide) z _).2 (12 : Fin 24) (by decide),
          (f4_left_mul_ge_wt 4 (11 : Fin 24) (by decide) (-z) _).2 (12 : Fin 24) (by decide),
          (f4_left_mul_ge_wt 4 (12 : Fin 24) (by decide) z _).2 (12 : Fin 24) (by decide),
          (f4_left_mul_ge_wt 4 (20 : Fin 24) (by decide) (z ^ 2) u0).2 (12 : Fin 24) (by decide)]
      rw [hu0_12]
      dsimp [z]; ring
    · rw [f4_C0_at_piv u_prod i hi, hphi_prod (f4_piv i)]
      have hne51 := (f4_piv_props i hi).2.1
      have hL0 : f4_L0 (z ^ 3) (f4_piv i) = 0 := if_neg hne51
      rw [hL0, add_zero, ← f4_C0_at_piv u0 i hi, hu0_C]
      dsimp [v0]; exact if_neg hi
  have hD_eq : f4_D0_fun v = u_prod := by
    rw [← hC_prod, f4_D0_C0_inv h3]
  rw [hD_eq]
  exact hphi_prod j

theorem f4_D0_scale {A : Type*} [CommRing A] (h3 : (3 : A) = 0)
    (c : A) (v : Fin 24 → A) :
    f4_D0_fun (fun r => c ^ f4_wt r * v r) = fun r => c ^ f4_wt r * f4_D0_fun v r := by
  have hv : v = f4_C0_fun (f4_D0_fun v) := (f4_C0_D0_inv h3 v).symm
  have hsc : (fun r => c ^ f4_wt r * v r) = f4_C0_fun (fun r => c ^ f4_wt r * f4_D0_fun v r) := by
    ext r; have hvr := congr_fun hv r; rw [hvr, ← f4_C0_scale c (f4_D0_fun v) r]
  rw [hsc, f4_D0_C0_inv h3]

def f4_E0_fun {A : Type*} [CommRing A] (v : Fin 24 → A) (j : Fin 52) : A :=
  f4_phi0_fun (f4_D0_fun (fun r => if r = (12 : Fin 24) then 0 else v r)) j +
    f4_L0 (v (12 : Fin 24)) j

theorem f4_E0_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (v : Fin 24 → A) (j : Fin 52) :
    φ (f4_E0_fun v j) = f4_E0_fun (fun r => φ (v r)) j := by
  dsimp only [f4_E0_fun, f4_L0]
  rw [map_add, f4_phi0_fun_map φ]
  apply congr_arg₂ (· + ·)
  · apply congr_arg (fun u => f4_phi0_fun u j); ext i; rw [f4_D0_fun_map φ]
    apply congr_arg (fun w => f4_D0_fun w i); ext r; split_ifs
    · exact map_zero φ
    · rfl
  · split_ifs
    · rfl
    · exact map_zero φ

def f4_R0_fun {A : Type*} [CommRing A] (Y : Fin 52 → A) (i : Fin 24) : A :=
  if i = (12 : Fin 24) then
    Y (51 : Fin 52) -
      f4_phi0_fun (f4_D0_fun (fun r => if r = (12 : Fin 24) then 0 else Y (f4_piv r))) (51 : Fin 52)
  else Y (f4_piv i)

theorem f4_R0_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (Y : Fin 52 → A) (i : Fin 24) :
    φ (f4_R0_fun Y i) = f4_R0_fun (fun m => φ (Y m)) i := by
  dsimp only [f4_R0_fun]
  split_ifs
  · rw [map_sub, f4_phi0_fun_map φ]
    apply congr_arg₂ (· - ·) rfl
    apply congr_arg (fun u => f4_phi0_fun u (51 : Fin 52)); ext k; rw [f4_D0_fun_map φ]
    apply congr_arg (fun w => f4_D0_fun w k); ext r; split_ifs
    · exact map_zero φ
    · rfl
  · rfl

theorem f4_R0_E0_inv {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (v : Fin 24 → A) :
    f4_R0_fun (f4_E0_fun v) = v := by
  let v0 : Fin 24 → A := fun r => if r = (12 : Fin 24) then 0 else v r
  have hpiv : ∀ r : Fin 24, r ≠ (12 : Fin 24) → f4_E0_fun v (f4_piv r) = v r := by
    intro r hr
    dsimp [f4_E0_fun, f4_L0]
    rw [if_neg (f4_piv_props r hr).2.1, add_zero, ← f4_C0_at_piv _ r hr,
        f4_C0_D0_inv h3 v0]
    dsimp [v0]; exact if_neg hr
  ext i; dsimp [f4_R0_fun]
  by_cases hi : i = (12 : Fin 24)
  · subst hi; rw [if_pos rfl]
    have htr : (fun r : Fin 24 => if r = (12 : Fin 24) then 0 else f4_E0_fun v (f4_piv r)) = v0 := by
      ext r; by_cases hr : r = (12 : Fin 24)
      · subst hr; simp [v0]
      · rw [if_neg hr, hpiv r hr]; dsimp [v0]; rw [if_neg hr]
    rw [htr]
    dsimp [f4_E0_fun, f4_L0, v0]
    simp
  · rw [if_neg hi]; exact hpiv i hi

theorem f4_phi0_eq_E0_cubic {A : Type*} [CommRing A] (h3 : (3 : A) = 0)
    (u : Fin 24 → A) (j : Fin 52) :
    f4_phi0_fun u j =
      f4_E0_fun (fun r => if r = (12 : Fin 24) then f4_C0_fun u r ^ 3 else f4_C0_fun u r) j := by
  conv_lhs => rw [← f4_D0_C0_inv h3 u]
  rw [f4_D0_factor_phi0 h3 (f4_C0_fun u) j]
  dsimp [f4_E0_fun]
  have htr : (fun r : Fin 24 => if r = (12 : Fin 24) then 0
      else (if r = (12 : Fin 24) then f4_C0_fun u r ^ 3 else f4_C0_fun u r)) =
      (fun r : Fin 24 => if r = (12 : Fin 24) then 0 else f4_C0_fun u r) := by
    ext r; by_cases hr : r = (12 : Fin 24) <;> simp [hr]
  rw [htr]

theorem f4_E0_shift {A : Type*} [CommRing A] (v : Fin 24 → A) (z : A) (j : Fin 52) :
    f4_E0_fun (fun r => if r = (12 : Fin 24) then v r + z else v r) j =
      f4_E0_fun v j + f4_L0 z j := by
  dsimp [f4_E0_fun, f4_L0]
  have htr : (fun r : Fin 24 => if r = (12 : Fin 24) then 0
      else (if r = (12 : Fin 24) then v r + z else v r)) =
      (fun r : Fin 24 => if r = (12 : Fin 24) then 0 else v r) := by
    ext r; by_cases hr : r = (12 : Fin 24) <;> simp [hr]
  rw [htr]; split_ifs <;> ring

theorem f4_E0_scale {A : Type*} [CommRing A] (h3 : (3 : A) = 0)
    (c : A) (v : Fin 24 → A) :
    (∀ j : Fin 52, f4_w52 j < 0 → f4_E0_fun v j = 0) ∧
    (∀ j : Fin 52, 0 ≤ f4_w52 j →
      f4_E0_fun (fun r => c ^ (if r = (12 : Fin 24) then 12 else f4_wt r) * v r) j =
        c ^ (f4_w52 j).toNat * f4_E0_fun v j) := by
  let v0 : Fin 24 → A := fun r => if r = (12 : Fin 24) then 0 else v r
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · dsimp [f4_E0_fun, f4_L0]
    rw [(f4_phi0_scale (1 : A) _).1 j hj]
    have hne51 : j.val ≠ 51 := fun h => by have := (f4_w52_props j).2.mpr h; omega
    rw [if_neg hne51, add_zero]
  · dsimp [f4_E0_fun]
    have htr : (fun r : Fin 24 => if r = (12 : Fin 24) then 0
        else c ^ (if r = (12 : Fin 24) then 12 else f4_wt r) * v r) =
        (fun r : Fin 24 => c ^ f4_wt r * v0 r) := by
      ext r; by_cases hr : r = (12 : Fin 24) <;> simp [hr, v0]
    rw [htr, f4_D0_scale h3 c v0, (f4_phi0_scale c (f4_D0_fun v0)).2 j hj]
    simp only [↓reduceIte, f4_L0]
    by_cases hj51 : j.val = 51
    · simp only [hj51, ↓reduceIte]
      have hw12 : (f4_w52 j).toNat = 12 := by have := (f4_w52_props j).2.mpr hj51; omega
      rw [hw12]; ring
    · simp only [hj51, ↓reduceIte]; ring

theorem f4_stab0_iff {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (u : Fin 24 → S) :
    (∀ j : Fin 52, f4_phi0_fun u j = f4_xi0 j) ↔
      ∃! z : S, z ^ 3 = 0 ∧ f4_kappa0 z = u := by
  constructor
  · intro hphi
    let z := u (12 : Fin 24)
    have hCu : f4_C0_fun u = fun r => if r = (12 : Fin 24) then z else 0 := by
      ext r; by_cases hr : r = (12 : Fin 24)
      · subst hr; exact f4_C0_at12 u
      · rw [f4_C0_at_piv u r hr, if_neg hr, hphi (f4_piv r)]
        dsimp [f4_xi0]; exact if_neg (f4_piv_props r hr).2.2
    have hu_kap : f4_kappa0 z = u := by
      rw [← f4_D0_ze12_eq_kappa0 h3 z, ← hCu, f4_D0_C0_inv h3 u]
    have hz3 : z ^ 3 = 0 := by
      have h51 := hphi (51 : Fin 52)
      rw [← hu_kap, f4_phi0_kappa0 h3 z (51 : Fin 52)] at h51
      dsimp [f4_xi0, f4_L0] at h51
      linear_combination h51
    refine ⟨z, ⟨hz3, hu_kap⟩, fun z' ⟨_, hkap'⟩ => ?_⟩
    have h12 := congr_fun hkap' (12 : Fin 24)
    dsimp [f4_kappa0] at h12
    exact h12
  · rintro ⟨z, ⟨hz3, rfl⟩, _⟩ j
    rw [f4_phi0_kappa0 h3 z j, hz3]
    dsimp [f4_L0]; split_ifs <;> ring


 

def f4_tw (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (i : Fin 24) : ℤ :=
  if i = σ.symm (12 : Fin 24) then eps (23 : Fin 24) else 1

theorem f4_tw_sq {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (heps : ∀ r, eps r = 1 ∨ eps r = -1) (i : Fin 24) :
    (f4_tw σ eps i : A) * (f4_tw σ eps i : A) = 1 := by
  dsimp [f4_tw]
  split_ifs
  · rcases heps (23 : Fin 24) with h1 | h1 <;> rw [h1] <;> norm_num
  · norm_num

def f4_C_fun {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (x : Fin 24 → A) (i : Fin 24) : A :=
  (f4_tw σ eps i : A) * f4_C0_fun (f4_P_fun σ eps x) (σ i)

def f4_D_fun {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (w : Fin 24 → A) : Fin 24 → A :=
  f4_Q_fun σ eps (f4_D0_fun (fun r => (f4_tw σ eps (σ.symm r) : A) * w (σ.symm r)))

def f4_E_fun {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (w : Fin 24 → A) (j : Fin 4 ⊕ (Bool × Fin 24)) : A :=
  (f4_sgnJ σ eps j : A) *
    f4_E0_fun (fun r => (f4_tw σ eps (σ.symm r) : A) * w (σ.symm r)) (f4_to52 σ j)

def f4_R_fun {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (Y : (Fin 4 ⊕ (Bool × Fin 24)) → A) (i : Fin 24) : A :=
  (f4_tw σ eps i : A) *
    f4_R0_fun (fun m => (f4_sgnJ σ eps ((f4_to52 σ).symm m) : A) * Y ((f4_to52 σ).symm m)) (σ i)

theorem f4_C_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → A) (i : Fin 24) :
    φ (f4_C_fun σ eps x i) = f4_C_fun σ eps (fun r => φ (x r)) i := by
  dsimp [f4_C_fun]
  rw [map_mul, map_intCast, f4_C0_fun_map φ]
  congr 2; ext r; exact f4_P_fun_map φ σ eps x r

theorem f4_D_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (w : Fin 24 → A) (i : Fin 24) :
    φ (f4_D_fun σ eps w i) = f4_D_fun σ eps (fun r => φ (w r)) i := by
  dsimp [f4_D_fun]
  rw [f4_Q_fun_map φ]
  congr 1; ext k; rw [f4_D0_fun_map φ]
  congr 1; ext r; rw [map_mul, map_intCast]

theorem f4_E_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (w : Fin 24 → A) (j : Fin 4 ⊕ (Bool × Fin 24)) :
    φ (f4_E_fun σ eps w j) = f4_E_fun σ eps (fun r => φ (w r)) j := by
  dsimp [f4_E_fun]
  rw [map_mul, map_intCast, f4_E0_fun_map φ]
  congr 2; ext r; rw [map_mul, map_intCast]

theorem f4_R_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (Y : (Fin 4 ⊕ (Bool × Fin 24)) → A) (i : Fin 24) :
    φ (f4_R_fun σ eps Y i) = f4_R_fun σ eps (fun j => φ (Y j)) i := by
  dsimp [f4_R_fun]
  rw [map_mul, map_intCast, f4_R0_fun_map φ]
  congr 2; ext m; rw [map_mul, map_intCast]

noncomputable def f4_C_poly (k : Type*) [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) : Fin 24 → MvPolynomial (Fin 24) k :=
  f4_C_fun σ eps MvPolynomial.X

noncomputable def f4_D_poly (k : Type*) [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) : Fin 24 → MvPolynomial (Fin 24) k :=
  f4_D_fun σ eps MvPolynomial.X

noncomputable def f4_E_poly (k : Type*) [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) :
    (Fin 4 ⊕ (Bool × Fin 24)) → MvPolynomial (Fin 24) k :=
  f4_E_fun σ eps MvPolynomial.X

noncomputable def f4_R_poly (k : Type*) [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) :
    Fin 24 → MvPolynomial (Fin 4 ⊕ (Bool × Fin 24)) k :=
  f4_R_fun σ eps MvPolynomial.X

theorem f4_eval_eq_evHom {ι k : Type*} [CommRing k] (x : ι → k) (p : MvPolynomial ι k) :
    MvPolynomial.eval x p = f4_evHom (k := k) x p := rfl

theorem f4_C_poly_eval {k : Type*} [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → k) :
    (fun i => MvPolynomial.eval x (f4_C_poly k σ eps i)) = f4_C_fun σ eps x := by
  ext i; rw [f4_eval_eq_evHom]; unfold f4_C_poly; rw [f4_C_fun_map (f4_evHom (k := k) x), f4_evHom_X]

theorem f4_D_poly_eval₂ {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (w : Fin 24 → S) (i : Fin 24) :
    MvPolynomial.eval₂Hom (algebraMap k S) w (f4_D_poly k σ eps i) = f4_D_fun σ eps w i := by
  rw [← f4_evHom_eq (k := k)]; unfold f4_D_poly; rw [f4_D_fun_map (f4_evHom (k := k) w), f4_evHom_X]

theorem f4_D_poly_eval {k : Type*} [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (w : Fin 24 → k) :
    (fun i => MvPolynomial.eval w (f4_D_poly k σ eps i)) = f4_D_fun σ eps w := by
  ext i; exact f4_D_poly_eval₂ σ eps w i

theorem f4_E_poly_eval {k : Type*} [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (w : Fin 24 → k) :
    (fun j => MvPolynomial.eval w (f4_E_poly k σ eps j)) = f4_E_fun σ eps w := by
  ext j; rw [f4_eval_eq_evHom]; unfold f4_E_poly; rw [f4_E_fun_map (f4_evHom (k := k) w), f4_evHom_X]

theorem f4_R_poly_eval {k : Type*} [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (Y : (Fin 4 ⊕ (Bool × Fin 24)) → k) :
    (fun i => MvPolynomial.eval Y (f4_R_poly k σ eps i)) = f4_R_fun σ eps Y := by
  ext i; rw [f4_eval_eq_evHom]; unfold f4_R_poly; rw [f4_R_fun_map (f4_evHom (k := k) Y), f4_evHom_X]

theorem f4_C_poly_eval_pt {k : Type*} [Field k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → k) (i : Fin 24) :
    MvPolynomial.eval x (f4_C_poly k σ eps i) = f4_C_fun σ eps x i :=
  congr_fun (f4_C_poly_eval σ eps x) i

theorem f4_D_poly_eval_pt {k : Type*} [Field k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (w : Fin 24 → k) (i : Fin 24) :
    MvPolynomial.eval w (f4_D_poly k σ eps i) = f4_D_fun σ eps w i :=
  f4_D_poly_eval₂ σ eps w i

theorem f4_E_poly_eval_pt {k : Type*} [Field k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (w : Fin 24 → k) (j : Fin 4 ⊕ (Bool × Fin 24)) :
    MvPolynomial.eval w (f4_E_poly k σ eps j) = f4_E_fun σ eps w j :=
  congr_fun (f4_E_poly_eval σ eps w) j

theorem f4_R_poly_eval_pt {k : Type*} [Field k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (Y : (Fin 4 ⊕ (Bool × Fin 24)) → k) (i : Fin 24) :
    MvPolynomial.eval Y (f4_R_poly k σ eps i) = f4_R_fun σ eps Y i :=
  congr_fun (f4_R_poly_eval σ eps Y) i

theorem f4_rt52_to52_eq (a : Fin 24 → (Fin 4 → ℤ)) (σ : Equiv.Perm (Fin 24))
    (ha : ∀ i, a i = f4_pos (σ i)) (j : Fin 4 ⊕ (Bool × Fin 24)) :
    (Sum.elim (fun _ : Fin 4 => (0 : Fin 4 → ℤ))
      (fun t : Bool × Fin 24 => if t.1 then a t.2 else -(a t.2)) j) =
    f4_rt52 (f4_to52 σ j) := by
  rcases j with q | ⟨b, i⟩
  · dsimp [f4_to52, f4_rt52]; rw [dif_pos q.isLt]
  · cases b
    · dsimp [f4_to52, f4_rt52, f4_rt48]
      have hlt1 : ¬ (28 + (σ i).val < 4) := by omega
      have hlt2 : ¬ (28 + (σ i).val - 4 < 24) := by omega
      rw [ha i, dif_neg hlt1, dif_neg hlt2]
      congr 2; ext; dsimp; omega
    · dsimp [f4_to52, f4_rt52, f4_rt48]
      have hlt1 : ¬ (4 + (σ i).val < 4) := by omega
      have hlt2 : 4 + (σ i).val - 4 < 24 := by omega
      rw [ha i, dif_neg hlt1, dif_pos hlt2]
      congr 1; ext; dsimp; omega

theorem f4_ht_rt52_cases : ∀ m : Fin 52,
    (f4_ht (f4_rt52 m) = 1 ↔ 4 ≤ m.val ∧ m.val < 8) ∧
    (f4_ht (f4_rt52 m) = -11 ↔ m.val = 51) := by decide

theorem f4_sgn52_on_xi0 (eps : Fin 24 → ℤ) (heps_simp : ∀ r : Fin 24, r.val < 4 → eps r = 1)
    {A : Type*} [CommRing A] (m : Fin 52) :
    (f4_sgn52 eps m : A) * (f4_xi0 m : A) = f4_xi0 m := by
  dsimp [f4_xi0]
  by_cases hm : 4 ≤ m.val ∧ m.val < 8
  · rw [if_pos hm]
    have hsgn : f4_sgn52 eps m = 1 := by
      dsimp [f4_sgn52, f4_sgn48]
      rw [dif_neg (by omega)]
      have hmod : (m.val - 4) % 24 < 4 := by omega
      exact heps_simp ⟨(m.val - 4) % 24, Nat.mod_lt _ (by decide)⟩ hmod
    rw [hsgn]; norm_num
  · rw [if_neg hm, mul_zero]

theorem f4_sgn52_at51 (eps : Fin 24 → ℤ) :
    f4_sgn52 eps (51 : Fin 52) = eps (23 : Fin 24) := by
  dsimp [f4_sgn52, f4_sgn48]

open Classical in
theorem f4_second_conjunct (k : Type) [Field k] [CharP k 3]
    (a : Fin 24 → (Fin 4 → ℤ))
    (br : (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → ℤ)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (ha_σ : ∀ i : Fin 24, a i = f4_pos (σ i))
    (heps : ∀ r : Fin 24, eps r = 1 ∨ eps r = -1)
    (heps_simp : ∀ r : Fin 24, r.val < 4 → eps r = 1)
    (hbr : ∀ x y l, br x y l = f4_sgnJ σ eps x * f4_sgnJ σ eps y * f4_sgnJ σ eps l *
      f4_br52 (f4_to52 σ x) (f4_to52 σ y) (f4_to52 σ l)) :
    let I := Fin 24
    let J := Fin 4 ⊕ (Bool × I)
    let V := Fin 4 → ℤ
    let ht := fun x : V => ∑ i, x i
    let root : J → V := Sum.elim (fun _ => 0) (fun t => if t.1 then a t.2 else -(a t.2))
    let step := fun {S : Type} [CommRing S] (d : Bool × I × S) =>
      let D := Matrix.of fun i j : J => (br (Sum.inr (d.1, d.2.1)) j i : S)
      1 + d.2.2 • D - (d.2.2 ^ 2) • (D * D)
    let act := fun {S : Type} [CommRing S] (y : J → S) (g : List (Bool × I × S)) =>
      fun j : J => ∑ l : J, y l * ((g.map step).prod l j)
    let ξ := fun j : J => if ht (root j) = 1 then (1 : k) else 0
    let word := fun {S : Type} (x : I → S) => List.ofFn (fun i : I => (true, i, x i))
    let M := fun {S : Type} [CommRing S] (x : I → S) => ((word x).map step).prod
    let w := fun i : I => (ht (a i)).toNat
    let φ := fun x : I → k => act ξ (word x)
    let ev := fun {U W : Type} (f : W → MvPolynomial U k) (x : U → k) =>
      fun i => MvPolynomial.eval x (f i)
    ∃ (q : I) (C D : I → MvPolynomial I k)
      (E : J → MvPolynomial I k) (R : I → MvPolynomial J k),
      w q = 4 ∧
      (∀ x : I → k,
        ev C (ev D x) = x ∧ ev D (ev C x) = x ∧ ev R (ev E x) = x ∧
        φ x = ev E (fun i => if i = q then (ev C x i) ^ 3 else ev C x i)) ∧
      (∀ (s : kˣ) (x : I → k),
        ev C (fun i => (s : k) ^ w i * x i) =
          (fun i => (s : k) ^ w i * ev C x i) ∧
        ev E (fun i => (s : k) ^ (if i = q then 12 else w i) * x i) =
          (fun j => (s : k) ^ (1 - ht (root j)) * ev E x j)) ∧
      (∀ (y : I → k) (z : k),
        let L := fun j : J => if ht (root j) = -11 then z else 0
        ev E (fun i => if i = q then y i + z else y i) = ev E y + L ∧
        act L (word y) = L) ∧
      ∀ (S : Type) [CommRing S] [Algebra k S],
        let κ := fun z : S => fun i : I =>
          MvPolynomial.eval₂Hom (algebraMap k S)
            (fun j => if j = q then z else 0) (D i)
        let b := fun i : J => algebraMap k S (ξ i)
        (∀ x : I → S, (act b (word x) = b ↔
          ∃! z : S, z ^ 3 = 0 ∧ κ z = x)) ∧
        (∀ z t : S, z ^ 3 = 0 → t ^ 3 = 0 → M (κ (z + t)) = M (κ z) * M (κ t)) := by
  intro I J V ht root step act ξ word M w φ ev
  have hk3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hw_eq : ∀ i : Fin 24, w i = f4_wt (σ i) := by
    intro i; dsimp [w, ht, f4_wt]; rw [f4_ht_eq_sum, ha_σ i]
  have hht_root : ∀ j : J, ht (root j) = f4_ht (f4_rt52 (f4_to52 σ j)) := by
    intro j; dsimp [ht, root]; rw [f4_ht_eq_sum, f4_rt52_to52_eq a σ ha_σ j]
  have hact_word : ∀ {S : Type} [CommRing S] [Algebra k S] (y : J → S) (x : Fin 24 → S) (j : J),
      act y (word x) j =
        (f4_sgnJ σ eps j : S) *
          ∑ m : Fin 52, ((f4_sgn52 eps m : S) * y ((f4_to52 σ).symm m)) *
            f4_M0 S (f4_P_fun σ eps x) m (f4_to52 σ j) := by
    intro S _ _ y x j
    have hS3 : (3 : S) = 0 := f4_char3_zero k S
    dsimp only [act, word, step]
    rw [f4_M_eq_Phi_M0 hS3 br σ eps heps hbr x]
    dsimp only [f4_Phi, Matrix.of_apply]
    have hpull : ∀ l : J,
        y l * ((f4_sgnJ σ eps l : S) * (f4_sgnJ σ eps j : S) *
          f4_M0 S (f4_P_fun σ eps x) (f4_to52 σ l) (f4_to52 σ j)) =
        (f4_sgnJ σ eps j : S) *
          (((f4_sgn52 eps (f4_to52 σ l) : S) * y l) *
            f4_M0 S (f4_P_fun σ eps x) (f4_to52 σ l) (f4_to52 σ j)) := by
      intro l; rw [← f4_sgnJ_eq_sgn52 σ eps l]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp (f4_to52 σ).symm]
    simp only [Equiv.apply_symm_apply]
  have hxi_to52 : ∀ {S : Type} [CommRing S] [Algebra k S] (m : Fin 52),
      (f4_sgn52 eps m : S) * algebraMap k S (ξ ((f4_to52 σ).symm m)) = (f4_xi0 m : S) := by
    intro S _ _ m
    dsimp only [ξ]
    simp only [hht_root ((f4_to52 σ).symm m), Equiv.apply_symm_apply, (f4_ht_rt52_cases m).1]
    have hval : algebraMap k S (if 4 ≤ m.val ∧ m.val < 8 then (1 : k) else 0) = (f4_xi0 m : S) := by
      dsimp [f4_xi0]; split_ifs <;> simp
    rw [hval]; exact f4_sgn52_on_xi0 eps heps_simp m
  let q : Fin 24 := σ.symm (12 : Fin 24)
  refine ⟨q, f4_C_poly k σ eps, f4_D_poly k σ eps, f4_E_poly k σ eps, f4_R_poly k σ eps,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw_eq q]; dsimp [q]; rw [Equiv.apply_symm_apply]; rfl
  · intro x
    have hCD : ∀ w0 : Fin 24 → k, f4_C_fun σ eps (f4_D_fun σ eps w0) = w0 := by
      intro w0; ext i; dsimp [f4_C_fun, f4_D_fun]
      rw [f4_P_Q_inv σ eps heps, f4_C0_D0_inv hk3]
      rw [Equiv.symm_apply_apply, ← mul_assoc, f4_tw_sq σ eps heps i, one_mul]
    have hDC : f4_D_fun σ eps (f4_C_fun σ eps x) = x := by
      ext i; dsimp [f4_D_fun, f4_C_fun]
      have h1 : (fun r : Fin 24 => (f4_tw σ eps (σ.symm r) : k) *
          ((f4_tw σ eps (σ.symm r) : k) * f4_C0_fun (f4_P_fun σ eps x) (σ (σ.symm r)))) =
          f4_C0_fun (f4_P_fun σ eps x) := by
        ext r; rw [Equiv.apply_symm_apply, ← mul_assoc, f4_tw_sq σ eps heps, one_mul]
      rw [h1, f4_D0_C0_inv hk3, f4_Q_P_inv σ eps heps]
    have hRE : f4_R_fun σ eps (f4_E_fun σ eps x) = x := by
      ext i; dsimp [f4_R_fun, f4_E_fun]
      have h1 : (fun m : Fin 52 => (f4_sgnJ σ eps ((f4_to52 σ).symm m) : k) *
          ((f4_sgnJ σ eps ((f4_to52 σ).symm m) : k) *
            f4_E0_fun (fun r => (f4_tw σ eps (σ.symm r) : k) * x (σ.symm r))
              (f4_to52 σ ((f4_to52 σ).symm m)))) =
          f4_E0_fun (fun r => (f4_tw σ eps (σ.symm r) : k) * x (σ.symm r)) := by
        ext m; rw [Equiv.apply_symm_apply]
        have hsq := congr_arg (Int.cast : ℤ → k) (f4_sgnJ_sq σ eps heps ((f4_to52 σ).symm m))
        push_cast at hsq; rw [← mul_assoc, hsq, one_mul]
      rw [h1, f4_R0_E0_inv hk3]
      rw [Equiv.symm_apply_apply, ← mul_assoc, f4_tw_sq σ eps heps i, one_mul]
    have hphi_eq : φ x = f4_E_fun σ eps
        (fun i => if i = q then (f4_C_fun σ eps x i) ^ 3 else f4_C_fun σ eps x i) := by
      ext j
      have hact_k := @hact_word k _ (Algebra.id k) ξ x j
      have hxi_k : ∀ m : Fin 52, (f4_sgn52 eps m : k) * ξ ((f4_to52 σ).symm m) = f4_xi0 m :=
        @hxi_to52 k _ (Algebra.id k)
      dsimp only [φ]; rw [hact_k]; simp_rw [hxi_k]
      rw [← f4_vec_M0_eq_sum]
      change (f4_sgnJ σ eps j : k) * f4_phi0_fun (f4_P_fun σ eps x) (f4_to52 σ j) = _
      rw [f4_phi0_eq_E0_cubic hk3 (f4_P_fun σ eps x) (f4_to52 σ j)]
      dsimp only [f4_E_fun]; congr 2; ext r
      by_cases hr : r = (12 : Fin 24)
      · subst hr; rw [if_pos rfl, if_pos (rfl : σ.symm (12 : Fin 24) = q)]
        dsimp [f4_C_fun]; rw [Equiv.apply_symm_apply]
        have htw2 : (f4_tw σ eps q : k) * (f4_tw σ eps q : k) = 1 := f4_tw_sq σ eps heps q
        calc f4_C0_fun (f4_P_fun σ eps x) (12 : Fin 24) ^ 3
            = ((f4_tw σ eps q : k) * (f4_tw σ eps q : k)) *
              ((f4_tw σ eps q : k) * (f4_tw σ eps q : k)) *
              f4_C0_fun (f4_P_fun σ eps x) (12 : Fin 24) ^ 3 := by rw [htw2]; ring
          _ = (f4_tw σ eps q : k) *
              ((f4_tw σ eps q : k) * f4_C0_fun (f4_P_fun σ eps x) (12 : Fin 24)) ^ 3 := by ring
      · have hneq : σ.symm r ≠ q := fun h => hr (by rw [← Equiv.apply_symm_apply σ r, h]; dsimp [q]; rw [Equiv.apply_symm_apply])
        rw [if_neg hr, if_neg hneq]
        dsimp [f4_C_fun]; rw [Equiv.apply_symm_apply, ← mul_assoc, f4_tw_sq σ eps heps, one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; dsimp only [ev]; rw [f4_D_poly_eval, f4_C_poly_eval_pt]; exact congr_fun (hCD x) i
    · ext i; dsimp only [ev]; rw [f4_C_poly_eval, f4_D_poly_eval_pt]; exact congr_fun hDC i
    · ext i; dsimp only [ev]; rw [f4_E_poly_eval, f4_R_poly_eval_pt]; exact congr_fun hRE i
    · ext j; dsimp only [ev]
      have hC_arg : (fun i => if i = q then MvPolynomial.eval x (f4_C_poly k σ eps i) ^ 3 else MvPolynomial.eval x (f4_C_poly k σ eps i)) =
          (fun i => if i = q then f4_C_fun σ eps x i ^ 3 else f4_C_fun σ eps x i) := by
        ext i; rw [f4_C_poly_eval_pt]
      rw [hC_arg, f4_E_poly_eval_pt]; exact congr_fun hphi_eq j
  · intro s x
    constructor
    · ext i; dsimp only [ev]; rw [f4_C_poly_eval_pt, f4_C_poly_eval_pt]
      simp_rw [hw_eq]; dsimp [f4_C_fun]
      rw [f4_P_fun_scale (s : k) σ eps x, f4_C0_scale (s : k) _ (σ i)]; ring
    · ext j; dsimp only [ev]; rw [f4_E_poly_eval_pt, f4_E_poly_eval_pt]
      simp_rw [hw_eq]; dsimp [f4_E_fun]
      have harg : (fun r : Fin 24 => (f4_tw σ eps (σ.symm r) : k) *
          ((s : k) ^ (if σ.symm r = q then 12 else f4_wt (σ (σ.symm r))) * x (σ.symm r))) =
          (fun r : Fin 24 => (s : k) ^ (if r = (12 : Fin 24) then 12 else f4_wt r) *
            ((f4_tw σ eps (σ.symm r) : k) * x (σ.symm r))) := by
        ext r; rw [Equiv.apply_symm_apply]
        have heq_r : (σ.symm r = q) ↔ (r = (12 : Fin 24)) := by
          dsimp [q]; rw [Equiv.symm_apply_eq, Equiv.apply_symm_apply]
        simp only [heq_r]; ring
      rw [harg, hht_root j]
      set m := f4_to52 σ j
      change (f4_sgnJ σ eps j : k) * f4_E0_fun _ m =
        (s : k) ^ (f4_w52 m) * ((f4_sgnJ σ eps j : k) * f4_E0_fun _ m)
      by_cases hm0 : f4_w52 m < 0
      · rw [(f4_E0_scale hk3 (1 : k) _).1 m hm0, (f4_E0_scale hk3 (1 : k) _).1 m hm0]
        simp
      · have hge : 0 ≤ f4_w52 m := by omega
        rw [(f4_E0_scale hk3 (s : k) _).2 m hge]
        have hzpow : (s : k) ^ (f4_w52 m) = (s : k) ^ (f4_w52 m).toNat := by
          conv_lhs => rw [← Int.toNat_of_nonneg hge]
          exact zpow_natCast (s : k) (f4_w52 m).toNat
        rw [hzpow]; ring
  · intro y z L
    have hL_eq : ∀ j : J, L j =
        (f4_sgnJ σ eps j : k) * f4_L0 ((eps (23 : Fin 24) : k) * z) (f4_to52 σ j) := by
      intro j; dsimp [L, f4_L0]
      rw [hht_root j, f4_sgnJ_eq_sgn52]; simp only [(f4_ht_rt52_cases (f4_to52 σ j)).2]
      by_cases hm51 : (f4_to52 σ j).val = 51
      · rw [if_pos hm51, if_pos hm51]
        have hmf : f4_to52 σ j = (51 : Fin 52) := Fin.ext hm51
        rw [hmf, f4_sgn52_at51, ← mul_assoc]
        have he23 : (eps (23 : Fin 24) : k) * (eps (23 : Fin 24) : k) = 1 := by
          rcases heps (23 : Fin 24) with h1 | h1 <;> rw [h1] <;> norm_num
        rw [he23, one_mul]
      · rw [if_neg hm51, if_neg hm51, mul_zero]
    constructor
    · ext j; dsimp only [ev, Pi.add_apply]; rw [f4_E_poly_eval_pt, f4_E_poly_eval_pt]; dsimp only [f4_E_fun]
      have harg : (fun r : Fin 24 => (f4_tw σ eps (σ.symm r) : k) *
          (if σ.symm r = q then y (σ.symm r) + z else y (σ.symm r))) =
          (fun r : Fin 24 => if r = (12 : Fin 24) then
            (f4_tw σ eps (σ.symm r) : k) * y (σ.symm r) + (eps (23 : Fin 24) : k) * z
          else (f4_tw σ eps (σ.symm r) : k) * y (σ.symm r)) := by
        ext r
        have heq_r : (σ.symm r = q) ↔ (r = (12 : Fin 24)) := by dsimp [q]; rw [Equiv.symm_apply_eq, Equiv.apply_symm_apply]
        by_cases hr : r = (12 : Fin 24)
        · rw [if_pos (heq_r.mpr hr), if_pos hr]
          have htw_q : f4_tw σ eps (σ.symm r) = eps (23 : Fin 24) := by
            dsimp [f4_tw]; exact if_pos (heq_r.mpr hr)
          rw [htw_q]; ring
        · rw [if_neg (mt heq_r.mp hr), if_neg hr]
      rw [harg, f4_E0_shift, mul_add, hL_eq j]
    · ext j
      have hact_L := @hact_word k _ (Algebra.id k) L y j
      rw [hact_L]
      have hL_m : ∀ m : Fin 52, (f4_sgn52 eps m : k) * L ((f4_to52 σ).symm m) =
          f4_L0 ((eps (23 : Fin 24) : k) * z) m := by
        intro m; rw [hL_eq ((f4_to52 σ).symm m), Equiv.apply_symm_apply, f4_sgnJ_eq_sgn52,
            Equiv.apply_symm_apply, ← mul_assoc]
        have hsq := congr_arg (Int.cast : ℤ → k) (f4_sgn52_sq eps heps m)
        push_cast at hsq; rw [hsq, one_mul]
      simp_rw [hL_m]; rw [f4_L0_act_M0, ← hL_eq j]
  · intro S _ _ κ b
    have hS3 : (3 : S) = 0 := f4_char3_zero k S
    have he23_sq : (eps (23 : Fin 24) : S) * (eps (23 : Fin 24) : S) = 1 := by
      rcases heps (23 : Fin 24) with h1 | h1 <;> rw [h1] <;> norm_num
    have hkap_eq : ∀ z : S, κ z = f4_Q_fun σ eps (f4_kappa0 ((eps (23 : Fin 24) : S) * z)) := by
      intro z; ext i; dsimp only [κ]
      rw [f4_D_poly_eval₂]
      dsimp [f4_D_fun]
      have h1 : (fun r : Fin 24 => (f4_tw σ eps (σ.symm r) : S) * (if σ.symm r = q then z else 0)) =
          (fun r : Fin 24 => if r = (12 : Fin 24) then (eps (23 : Fin 24) : S) * z else 0) := by
        ext r
        have heq_r : (σ.symm r = q) ↔ (r = (12 : Fin 24)) := by dsimp [q]; rw [Equiv.symm_apply_eq, Equiv.apply_symm_apply]
        by_cases hr : r = (12 : Fin 24)
        · rw [if_pos (heq_r.mpr hr), if_pos hr]
          have htw_q : f4_tw σ eps (σ.symm r) = eps (23 : Fin 24) := by dsimp [f4_tw]; exact if_pos (heq_r.mpr hr)
          rw [htw_q]
        · rw [if_neg (mt heq_r.mp hr), if_neg hr, mul_zero]
      rw [h1, f4_D0_ze12_eq_kappa0 hS3]
    constructor
    · intro x
      have hact_eq : (act b (word x) = b) ↔
          (∀ m : Fin 52, f4_phi0_fun (f4_P_fun σ eps x) m = f4_xi0 m) := by
        constructor
        · intro hab m
          have hj := congr_fun hab ((f4_to52 σ).symm m)
          rw [hact_word b x ((f4_to52 σ).symm m), Equiv.apply_symm_apply] at hj
          dsimp only [b] at hj; simp_rw [hxi_to52] at hj
          rw [← f4_vec_M0_eq_sum] at hj
          have hm1 := congr_arg ((f4_sgn52 eps m : S) * ·) hj
          rw [hxi_to52 m, f4_sgnJ_eq_sgn52, Equiv.apply_symm_apply, ← mul_assoc] at hm1
          have hsq := congr_arg (Int.cast : ℤ → S) (f4_sgn52_sq eps heps m)
          push_cast at hsq; rw [hsq, one_mul] at hm1
          exact hm1
        · intro hphi; ext j
          rw [hact_word b x j]; dsimp only [b]; simp_rw [hxi_to52]
          rw [← f4_vec_M0_eq_sum]
          change (f4_sgnJ σ eps j : S) * f4_phi0_fun (f4_P_fun σ eps x) (f4_to52 σ j) = b j
          rw [hphi (f4_to52 σ j)]
          have hxi_j := hxi_to52 (S := S) (f4_to52 σ j)
          rw [Equiv.symm_apply_apply] at hxi_j
          rw [← hxi_j, f4_sgnJ_eq_sgn52, ← mul_assoc]
          have hsq := congr_arg (Int.cast : ℤ → S) (f4_sgn52_sq eps heps (f4_to52 σ j))
          push_cast at hsq; rw [hsq, one_mul]
      rw [hact_eq, f4_stab0_iff hS3 (f4_P_fun σ eps x)]
      constructor
      · rintro ⟨w0, ⟨hw3, hw_eq⟩, hw_uniq⟩
        let z0 : S := (eps (23 : Fin 24) : S) * w0
        have hez : (eps (23 : Fin 24) : S) * z0 = w0 := by
          dsimp [z0]; rw [← mul_assoc, he23_sq, one_mul]
        have hz3 : z0 ^ 3 = 0 := by
          dsimp [z0]; rw [mul_pow, hw3, mul_zero]
        have hkz : κ z0 = x := by
          rw [hkap_eq z0, hez, hw_eq, f4_Q_P_inv σ eps heps]
        refine ⟨z0, ⟨hz3, hkz⟩, fun z' ⟨hz'3, hkz'⟩ => ?_⟩
        have hw' : (eps (23 : Fin 24) : S) * z' = w0 := by
          apply hw_uniq
          refine ⟨by rw [mul_pow, hz'3, mul_zero], ?_⟩
          have hp := congr_arg (f4_P_fun σ eps) hkz'
          rw [hkap_eq z', f4_P_Q_inv σ eps heps] at hp
          exact hp
        calc z' = ((eps (23 : Fin 24) : S) * (eps (23 : Fin 24) : S)) * z' := by rw [he23_sq, one_mul]
          _ = (eps (23 : Fin 24) : S) * ((eps (23 : Fin 24) : S) * z') := by ring
          _ = z0 := by rw [hw']
      · rintro ⟨z0, ⟨hz3, hkz⟩, hz_uniq⟩
        let w0 : S := (eps (23 : Fin 24) : S) * z0
        have hw3 : w0 ^ 3 = 0 := by dsimp [w0]; rw [mul_pow, hz3, mul_zero]
        have hwk : f4_kappa0 w0 = f4_P_fun σ eps x := by
          have hp := congr_arg (f4_P_fun σ eps) hkz
          rw [hkap_eq z0, f4_P_Q_inv σ eps heps] at hp
          exact hp
        refine ⟨w0, ⟨hw3, hwk⟩, fun w' ⟨hw'3, hwk'⟩ => ?_⟩
        let z' : S := (eps (23 : Fin 24) : S) * w'
        have hz'_eq : z' = z0 := by
          apply hz_uniq
          refine ⟨by dsimp [z']; rw [mul_pow, hw'3, mul_zero], ?_⟩
          rw [hkap_eq z']
          have hew' : (eps (23 : Fin 24) : S) * z' = w' := by
            dsimp [z']; rw [← mul_assoc, he23_sq, one_mul]
          rw [hew', hwk', f4_Q_P_inv σ eps heps]
        calc w' = ((eps (23 : Fin 24) : S) * (eps (23 : Fin 24) : S)) * w' := by rw [he23_sq, one_mul]
          _ = (eps (23 : Fin 24) : S) * z' := by dsimp [z']; ring
          _ = w0 := by rw [hz'_eq]
    · intro z t hz3 ht3
      dsimp only [M, word, step]
      rw [f4_M_eq_Phi_M0 hS3 br σ eps heps hbr (κ (z + t)),
          f4_M_eq_Phi_M0 hS3 br σ eps heps hbr (κ z),
          f4_M_eq_Phi_M0 hS3 br σ eps heps hbr (κ t)]
      rw [hkap_eq (z + t), hkap_eq z, hkap_eq t,
          f4_P_Q_inv σ eps heps, f4_P_Q_inv σ eps heps, f4_P_Q_inv σ eps heps]
      rw [mul_add, f4_M0_kappa0_add hS3 ((eps (23 : Fin 24) : S) * z) ((eps (23 : Fin 24) : S) * t)
            (by rw [mul_pow, hz3, mul_zero]) (by rw [mul_pow, ht3, mul_zero]),
          f4_Phi_mul S σ eps heps]

end F4CubicOrbit
