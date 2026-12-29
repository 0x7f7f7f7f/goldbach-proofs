import Conjectures.LanglandsBridges.FFourRegularCubicOrbit.Part3

open scoped BigOperators

namespace F4CubicOrbit

def f4_br_col_rows (m j : Fin 52) : List (Fin 52) :=
  if m.val < 4 then (if j.val < 4 then [] else [j])
  else if j.val < 4 then [m]
  else
    let a : Fin 48 := ⟨m.val - 4, by omega⟩
    let b : Fin 48 := ⟨j.val - 4, by omega⟩
    if b = f4_neg48 a then [(0 : Fin 52), (1 : Fin 52), (2 : Fin 52), (3 : Fin 52)]
    else
      let s := f4_sum_idx a b
      if h : 0 < s then
        [⟨3 + s, by have := f4_sum_idx_le48 a b; omega⟩]
      else []

def f4_br_col (m j : Fin 52) : List (Fin 52 × ℤ) :=
  (f4_br_col_rows m j).filterMap (fun l =>
    let v := f4_br52 m j l
    if v = 0 then none else some (l, v))

theorem f4_br_col_rows_nodup (m j : Fin 52) : (f4_br_col_rows m j).Nodup := by
  dsimp [f4_br_col_rows]
  split_ifs
  · exact List.nodup_nil
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · decide
  · exact List.nodup_singleton _
  · exact List.nodup_nil

theorem f4_br_col_rows_complete (m j l : Fin 52)
    (hnot : l ∉ f4_br_col_rows m j) : f4_br52 m j l = 0 := by
  dsimp only [f4_br52, f4_mk_br, f4_br_base]
  by_cases hm4 : m.val < 4
  · have nh : ¬ (4 ≤ m.val ∧ 4 ≤ j.val) := by omega
    rw [dif_neg nh, dif_pos hm4]
    by_cases hj4 : j.val < 4
    · exact if_pos hj4
    · rw [if_neg hj4]
      by_cases hlj : l = j
      · exfalso; apply hnot; dsimp [f4_br_col_rows]; rw [if_pos hm4, if_neg hj4, List.mem_singleton]; exact hlj
      · exact if_neg hlj
  · by_cases hj4 : j.val < 4
    · have nh : ¬ (4 ≤ m.val ∧ 4 ≤ j.val) := by omega
      rw [dif_neg nh, dif_neg hm4, dif_pos hj4]
      by_cases hlm : l = m
      · exfalso; apply hnot; dsimp [f4_br_col_rows]; rw [if_neg hm4, if_pos hj4, List.mem_singleton]; exact hlm
      · exact if_neg hlm
    · have hge : 4 ≤ m.val ∧ 4 ≤ j.val := by omega
      rw [dif_pos hge]
      simp only [hm4, hj4, ↓reduceDIte]
      let a : Fin 48 := ⟨m.val - 4, by omega⟩
      let b : Fin 48 := ⟨j.val - 4, by omega⟩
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
          dsimp [f4_br_col_rows]; rw [if_neg hm4, if_neg hj4, if_pos hbn]
          rcases l with ⟨lv, _⟩; interval_cases lv <;> simp
        · exact dif_neg hl4
      · rw [if_neg hbn]
        by_cases hcond : b ≠ f4_neg48 a ∧ f4_sum_idx a b > 0 ∧ l.val = f4_sum_idx a b + 3
        · exfalso; apply hnot
          dsimp [f4_br_col_rows]; rw [if_neg hm4, if_neg hj4, if_neg hbn, dif_pos hcond.2.1, List.mem_singleton]
          ext; dsimp; have := hcond.2.2; dsimp [a, b] at this; omega
        · exact if_neg hcond

theorem f4_br52_col_sum {S : Type*} [CommRing S] (m j : Fin 52) (f : Fin 52 → S) :
    (∑ l : Fin 52, (f4_br52 m j l : S) * f l) =
      ((f4_br_col m j).map (fun p => (p.2 : S) * f p.1)).sum := by
  have hsub : ((f4_br_col m j).map (fun p => (p.2 : S) * f p.1)).sum =
      ((f4_br_col_rows m j).map (fun l => (f4_br52 m j l : S) * f l)).sum := by
    dsimp only [f4_br_col]
    induction (f4_br_col_rows m j) with
    | nil => rfl
    | cons l ls ih =>
        dsimp only [List.filterMap_cons]
        split_ifs with hv
        · rw [List.map_cons, List.sum_cons, ih, hv]; simp
        · simp only [List.map_cons, List.sum_cons, ih]
  rw [hsub]
  apply f4_sum_eq_nodup_list (f4_br_col_rows m j) (f4_br_col_rows_nodup m j)
  intro l hl_not; rw [f4_br_col_rows_complete m j l hl_not]; simp

theorem f4_br_col_ht : ∀ (m j : Fin 52),
    ∀ p ∈ f4_br_col m j, f4_ht (f4_rt52 p.1) = f4_ht (f4_rt52 m) + f4_ht (f4_rt52 j) := by decide

theorem f4_ht_bounds : ∀ m : Fin 52,
    -11 ≤ f4_ht (f4_rt52 m) ∧ f4_ht (f4_rt52 m) ≤ 11 := by decide

theorem f4_br52_ht_zero (m j l : Fin 52)
    (hne : f4_ht (f4_rt52 l) ≠ f4_ht (f4_rt52 m) + f4_ht (f4_rt52 j)) : f4_br52 m j l = 0 := by
  by_cases hmem : l ∈ f4_br_col_rows m j
  · by_contra hnz
    have hp : (l, f4_br52 m j l) ∈ f4_br_col m j := by
      dsimp [f4_br_col]; rw [List.mem_filterMap]
      exact ⟨l, hmem, by simp [hnz]⟩
    exact hne (f4_br_col_ht m j _ hp)
  · exact f4_br_col_rows_complete m j l hmem

 

def f4_Kinv_row (i : Fin 52) : List (Fin 52 × ℤ) :=
  if i.val = 0 then [((0 : Fin 52), -1), ((2 : Fin 52), -1), ((3 : Fin 52), 1)]
  else if i.val = 1 then [((2 : Fin 52), 1), ((3 : Fin 52), -1)]
  else if i.val = 2 then [((0 : Fin 52), -1), ((1 : Fin 52), 1)]
  else if i.val = 3 then [((0 : Fin 52), 1), ((1 : Fin 52), -1), ((3 : Fin 52), 1)]
  else
    let d : Fin 48 := ⟨i.val - 4, by omega⟩
    [(⟨4 + (f4_neg48 d).val, by omega⟩, - f4_Bf (f4_rt48 d) (f4_rt48 d))]

theorem f4_Kinv_row_nodup : ∀ i : Fin 52, (f4_Kinv_row i).Nodup := by decide

def f4_Kinv_mat (S : Type*) [CommRing S] : Matrix (Fin 52) (Fin 52) S :=
  Matrix.of fun i j =>
    (((f4_Kinv_row i).map (fun p => if p.1 = j then (p.2 : S) else 0)).sum)

def f4_X_of_cov {S : Type*} [CommRing S] (v : Fin 52 → S) (i : Fin 52) : S :=
  (((f4_Kinv_row i).map (fun p => (p.2 : S) * v p.1)).sum)

theorem f4_Kinv_row_sum {S : Type*} [CommRing S] (i : Fin 52) (f : Fin 52 → S) :
    (∑ j : Fin 52, f4_Kinv_mat S i j * f j) =
      (((f4_Kinv_row i).map (fun p => (p.2 : S) * f p.1)).sum) := by
  dsimp only [f4_Kinv_mat, Matrix.of_apply]
  generalize f4_Kinv_row i = L
  induction L with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      congr 1
      have h1 : ∀ j : Fin 52, (if p.1 = j then (p.2 : S) else 0) * f j =
          if p.1 = j then (p.2 : S) * f j else 0 := fun j => by split_ifs <;> ring
      simp_rw [h1]; rw [Finset.sum_ite_eq Finset.univ p.1, if_pos (Finset.mem_univ p.1)]

theorem f4_X_of_cov_eq {S : Type*} [CommRing S] (v : Fin 52 → S) (i : Fin 52) :
    f4_X_of_cov v i = ∑ j : Fin 52, f4_Kinv_mat S i j * v j :=
  (f4_Kinv_row_sum i v).symm

theorem f4_Kinv_ht : ∀ (i : Fin 52), ∀ p ∈ f4_Kinv_row i,
    f4_ht (f4_rt52 p.1) = - f4_ht (f4_rt52 i) := by decide

def f4_ad52 {S : Type*} [CommRing S] (X : Fin 52 → S) : Matrix (Fin 52) (Fin 52) S :=
  Matrix.of fun l j => ∑ m : Fin 52, X m * (f4_br52 m j l : S)

theorem f4_ad52_pow23_zero {S : Type*} [CommRing S] (z0 : Fin 52 → S)
    (hz0 : ∀ m : Fin 52, f4_ht (f4_rt52 m) ≤ 0 → z0 m = 0) :
    (f4_ad52 (f4_X_of_cov z0)) ^ 23 = 0 := by
  set X := f4_X_of_cov z0
  have hX0 : ∀ m : Fin 52, 0 ≤ f4_ht (f4_rt52 m) → X m = 0 := by
    intro m hm; dsimp [X, f4_X_of_cov]
    rw [List.sum_eq_zero]; intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hht := f4_Kinv_ht m p hp
    rw [hz0 p.1 (by omega), mul_zero]
  have had_step : ∀ l j : Fin 52, f4_ht (f4_rt52 j) ≤ f4_ht (f4_rt52 l) → f4_ad52 X l j = 0 := by
    intro l j hle; dsimp [f4_ad52]
    apply Finset.sum_eq_zero; intro m _
    by_cases hht : f4_ht (f4_rt52 l) = f4_ht (f4_rt52 m) + f4_ht (f4_rt52 j)
    · rw [hX0 m (by omega), zero_mul]
    · rw [f4_br52_ht_zero m j l hht, Int.cast_zero, mul_zero]
  have hpow : ∀ (n : ℕ) (l j : Fin 52),
      f4_ht (f4_rt52 j) - (n : ℤ) < f4_ht (f4_rt52 l) → ((f4_ad52 X) ^ n) l j = 0 := by
    intro n; induction n with
    | zero =>
        intro l j hlt
        rw [pow_zero]; dsimp [Matrix.one_apply]
        have hne : l ≠ j := fun h => by subst h; omega
        exact if_neg hne
    | succ n ih =>
        intro l j hlt
        rw [pow_succ, Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro r _
        by_cases hrj : f4_ht (f4_rt52 j) ≤ f4_ht (f4_rt52 r)
        · rw [had_step r j hrj, mul_zero]
        · rw [ih l r (by push_cast at hlt; omega), zero_mul]
  ext l j
  have hl := (f4_ht_bounds l).1
  have hj := (f4_ht_bounds j).2
  exact hpow 23 l j (by omega)

 

theorem f4_br52_skew_ok :
    ((List.finRange 52).all (fun x =>
      (List.finRange 52).all (fun y =>
        (f4_br_col x y).all (fun p => decide (f4_br52 y x p.1 = - p.2))))) = true := by decide

theorem f4_br52_skew (x y l : Fin 52) : f4_br52 x y l = - f4_br52 y x l := by
  have hhalf : ∀ a b : Fin 52, f4_br52 a b l ≠ 0 → f4_br52 b a l = - f4_br52 a b l := by
    intro a b hnz
    have hmem_rows : l ∈ f4_br_col_rows a b := by
      by_contra hnot; exact hnz (f4_br_col_rows_complete a b l hnot)
    have hp : (l, f4_br52 a b l) ∈ f4_br_col a b := by
      dsimp [f4_br_col]; rw [List.mem_filterMap]; exact ⟨l, hmem_rows, by simp [hnz]⟩
    have hok := f4_br52_skew_ok
    rw [List.all_eq_true] at hok
    have hx := hok a (List.mem_finRange a); rw [List.all_eq_true] at hx
    have hy := hx b (List.mem_finRange b); rw [List.all_eq_true] at hy
    exact of_decide_eq_true (hy _ hp)
  by_cases hxy : f4_br52 x y l = 0
  · by_cases hyx : f4_br52 y x l = 0
    · omega
    · have := hhalf y x hyx; omega
  · have := hhalf x y hxy; omega

 

def f4_ins_pairs_00 (sc : ℤ) : List (Fin 52 × ℤ) → f4_RowST → f4_RowST
  | [], acc => acc
  | (col, w) :: cs, acc => f4_row_ins col (0, 0) (sc * w) (f4_ins_pairs_00 sc cs acc)

theorem f4_ins_pairs_00_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (sc : ℤ) (cs : List (Fin 52 × ℤ)) (acc : f4_RowST) (r : Fin 52) :
    f4_row_eval S (1 : S) (1 : S) (f4_ins_pairs_00 sc cs acc) r =
      (sc : S) * ((cs.map (fun p => (p.2 : S) * (if p.1 = r then (1 : S) else 0))).sum) +
        f4_row_eval S (1 : S) (1 : S) acc r := by
  induction cs with
  | nil => simp [f4_ins_pairs_00]
  | cons p ps ih =>
      rcases p with ⟨col, w⟩
      dsimp only [f4_ins_pairs_00]
      rw [List.map_cons, List.sum_cons, f4_row_ins_eval h3 (1 : S) (1 : S), ih]
      split_ifs <;> (push_cast; ring)

def f4_Kinv_DT_plus_DKinv_row (d : Fin 48) (i : Fin 52) : f4_RowST :=
  let u : Fin 52 := ⟨4 + d.val, by omega⟩
  let r1 := (f4_Kinv_row i).foldr (fun p acc => f4_ins_pairs_00 p.2 (f4_br_col u p.1) acc) []
  (f4_D_row d i).foldr (fun q acc => f4_ins_pairs_00 q.2 (f4_Kinv_row q.1) acc) r1

def f4_Kinv_D_chunk (lo hi : ℕ) : Bool :=
  (List.finRange 48).all (fun d =>
    if lo ≤ d.val ∧ d.val < hi then
      (List.finRange 52).all (fun i => (f4_Kinv_DT_plus_DKinv_row d i).isEmpty)
    else true)

theorem f4_Kinv_D_c0 : f4_Kinv_D_chunk 0 8 = true := by decide
theorem f4_Kinv_D_c1 : f4_Kinv_D_chunk 8 16 = true := by decide
theorem f4_Kinv_D_c2 : f4_Kinv_D_chunk 16 24 = true := by decide
theorem f4_Kinv_D_c3 : f4_Kinv_D_chunk 24 32 = true := by decide
theorem f4_Kinv_D_c4 : f4_Kinv_D_chunk 32 40 = true := by decide
theorem f4_Kinv_D_c5 : f4_Kinv_D_chunk 40 48 = true := by decide

theorem f4_Kinv_D_ok :
    ((List.finRange 48).all (fun d =>
      (List.finRange 52).all (fun i =>
        (f4_Kinv_DT_plus_DKinv_row d i).isEmpty))) = true := by
  rw [List.all_eq_true]; intro d _
  have h0 := f4_Kinv_D_c0; have h1 := f4_Kinv_D_c1; have h2 := f4_Kinv_D_c2
  have h3 := f4_Kinv_D_c3; have h4 := f4_Kinv_D_c4; have h5 := f4_Kinv_D_c5
  dsimp only [f4_Kinv_D_chunk] at h0 h1 h2 h3 h4 h5
  rw [List.all_eq_true] at h0 h1 h2 h3 h4 h5
  have q0 := h0 d (List.mem_finRange d); have q1 := h1 d (List.mem_finRange d)
  have q2 := h2 d (List.mem_finRange d); have q3 := h3 d (List.mem_finRange d)
  have q4 := h4 d (List.mem_finRange d); have q5 := h5 d (List.mem_finRange d)
  by_cases c0 : 0 ≤ d.val ∧ d.val < 8; · rwa [if_pos c0] at q0
  by_cases c1 : 8 ≤ d.val ∧ d.val < 16; · rwa [if_pos c1] at q1
  by_cases c2 : 16 ≤ d.val ∧ d.val < 24; · rwa [if_pos c2] at q2
  by_cases c3 : 24 ≤ d.val ∧ d.val < 32; · rwa [if_pos c3] at q3
  by_cases c4 : 32 ≤ d.val ∧ d.val < 40; · rwa [if_pos c4] at q4
  have c5 : 40 ≤ d.val ∧ d.val < 48 := ⟨by omega, d.isLt⟩
  rwa [if_pos c5] at q5

theorem f4_Kinv_mul_DT {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (d : Fin 48) :
    f4_Kinv_mat S * (f4_D52 S d).transpose = - (f4_D52 S d * f4_Kinv_mat S) := by
  let u : Fin 52 := ⟨4 + d.val, by omega⟩
  have h1_eval : ∀ (L : List (Fin 52 × ℤ)) (acc : f4_RowST) (r : Fin 52),
      f4_row_eval S (1 : S) (1 : S)
        (L.foldr (fun p a => f4_ins_pairs_00 p.2 (f4_br_col u p.1) a) acc) r =
      ((L.map (fun p => (p.2 : S) * f4_D52 S d r p.1)).sum) + f4_row_eval S (1 : S) (1 : S) acc r := by
    intro L acc r; induction L with
    | nil => simp
    | cons p ps ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, f4_ins_pairs_00_eval h3, ih]
        have hcol := f4_br52_col_sum u p.1 (fun l => if l = r then (1 : S) else 0)
        have hlhs : (∑ l : Fin 52, (f4_br52 u p.1 l : S) * (if l = r then (1 : S) else 0)) =
            f4_D52 S d r p.1 := by
          have hpt : ∀ l : Fin 52, (f4_br52 u p.1 l : S) * (if l = r then (1 : S) else 0) =
              if l = r then (f4_br52 u p.1 l : S) else 0 := fun l => by split_ifs <;> ring
          simp_rw [hpt]; rw [Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]; rfl
        rw [← hcol, hlhs]; ring
  have h2_eval : ∀ (L : List (Fin 52 × ℤ)) (acc : f4_RowST) (r : Fin 52),
      f4_row_eval S (1 : S) (1 : S)
        (L.foldr (fun q a => f4_ins_pairs_00 q.2 (f4_Kinv_row q.1) a) acc) r =
      ((L.map (fun q => (q.2 : S) * f4_Kinv_mat S q.1 r)).sum) + f4_row_eval S (1 : S) (1 : S) acc r := by
    intro L acc r; induction L with
    | nil => simp
    | cons q qs ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, f4_ins_pairs_00_eval h3, ih]
        have hrow := f4_Kinv_row_sum q.1 (fun l => if l = r then (1 : S) else 0)
        have hK : (∑ l : Fin 52, f4_Kinv_mat S q.1 l * (if l = r then (1 : S) else 0)) =
            f4_Kinv_mat S q.1 r := by
          have hpt : ∀ l : Fin 52, f4_Kinv_mat S q.1 l * (if l = r then (1 : S) else 0) =
              if l = r then f4_Kinv_mat S q.1 l else 0 := fun l => by split_ifs <;> ring
          simp_rw [hpt]; rw [Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]
        rw [← hrow, hK]; ring
  have hok := f4_Kinv_D_ok; rw [List.all_eq_true] at hok
  ext i r
  have hd := hok d (List.mem_finRange d); rw [List.all_eq_true] at hd
  have hi := hd i (List.mem_finRange i); rw [List.isEmpty_iff] at hi
  have hev0 : f4_row_eval S (1 : S) (1 : S) (f4_Kinv_DT_plus_DKinv_row d i) r = 0 := by
    rw [hi]; rfl
  dsimp only [f4_Kinv_DT_plus_DKinv_row] at hev0
  rw [h2_eval, h1_eval] at hev0
  dsimp only [f4_row_eval] at hev0
  rw [← f4_D52_mul_row_sum d i (fun q => f4_Kinv_mat S q r),
      ← f4_Kinv_row_sum i (fun p => f4_D52 S d r p)] at hev0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply]
  linear_combination hev0

theorem f4_Kinv_mul_step52T {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d : Fin 48) (t : S) :
    f4_Kinv_mat S * (f4_step52 S d t).transpose = f4_step52 S d (-t) * f4_Kinv_mat S := by
  dsimp only [f4_step52]
  set K := f4_Kinv_mat S
  set D := f4_D52 S d
  have hKD : K * D.transpose = - (D * K) := f4_Kinv_mul_DT h3 d
  have hKD2 : K * (D * D).transpose = (D * D) * K := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hKD, Matrix.neg_mul,
        Matrix.mul_assoc, hKD, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
  rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_smul, hKD, hKD2]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.neg_mul,
    smul_neg, neg_smul, neg_sq]
  try (ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; try ring)

theorem f4_X_of_cov_step52 {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d : Fin 48) (t : S) (v : Fin 52 → S) (i : Fin 52) :
    f4_X_of_cov (fun j => ∑ l : Fin 52, v l * f4_step52 S d t l j) i =
      ∑ r : Fin 52, f4_step52 S d (-t) i r * f4_X_of_cov v r := by
  have hlhs : f4_X_of_cov (fun j => ∑ l : Fin 52, v l * f4_step52 S d t l j) i =
      ∑ l : Fin 52, (f4_Kinv_mat S * (f4_step52 S d t).transpose) i l * v l := by
    rw [f4_X_of_cov_eq]
    simp_rw [Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro x _; ring
  have hrhs : (∑ r : Fin 52, f4_step52 S d (-t) i r * f4_X_of_cov v r) =
      ∑ l : Fin 52, (f4_step52 S d (-t) * f4_Kinv_mat S) i l * v l := by
    simp_rw [f4_X_of_cov_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [hlhs, hrhs, f4_Kinv_mul_step52T h3 d t]

 

def f4_Dcol1_row (d : Fin 48) (a : Fin 52) : f4_RowST :=
  f4_ins_pairs_00 1 (f4_br_col ⟨4 + d.val, by omega⟩ a) []

def f4_Dcol2_row (d : Fin 48) (a : Fin 52) : f4_RowST :=
  let u : Fin 52 := ⟨4 + d.val, by omega⟩
  (f4_br_col u a).foldr (fun p acc => f4_ins_pairs_00 p.2 (f4_br_col u p.1) acc) []

def f4_bk_rows (sc : ℤ) (X Y : f4_RowST) (acc : f4_RowST) : f4_RowST :=
  X.foldr (fun px acc1 =>
    Y.foldr (fun py acc2 =>
      f4_ins_pairs_00 (sc * px.2.2 * py.2.2) (f4_br_col px.1 py.1) acc2) acc1) acc

theorem f4_bk_rows_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (sc : ℤ) (X Y acc : f4_RowST) (l : Fin 52) :
    f4_row_eval S (1 : S) (1 : S) (f4_bk_rows sc X Y acc) l =
      (sc : S) * (∑ i : Fin 52, ∑ j : Fin 52,
        f4_row_eval S (1 : S) (1 : S) X i * f4_row_eval S (1 : S) (1 : S) Y j * (f4_br52 i j l : S)) +
      f4_row_eval S (1 : S) (1 : S) acc l := by
  have hinner : ∀ (px : Fin 52 × (ℕ × ℕ) × ℤ) (Ys a0 : f4_RowST),
      f4_row_eval S (1 : S) (1 : S)
        (Ys.foldr (fun py acc2 => f4_ins_pairs_00 (sc * px.2.2 * py.2.2) (f4_br_col px.1 py.1) acc2) a0) l =
      (sc : S) * (px.2.2 : S) * (∑ j : Fin 52,
        f4_row_eval S (1 : S) (1 : S) Ys j * (f4_br52 px.1 j l : S)) +
      f4_row_eval S (1 : S) (1 : S) a0 l := by
    intro px Ys; induction Ys with
    | nil => intro a0; simp [f4_row_eval]
    | cons py pys ihy =>
        intro a0
        rcases py with ⟨cj, ⟨es, et⟩, cy⟩
        simp only [List.foldr_cons, f4_ins_pairs_00_eval h3, ihy]
        have hcol := f4_br52_col_sum px.1 cj (fun r => if r = l then (1 : S) else 0)
        have hlhs : (∑ r : Fin 52, (f4_br52 px.1 cj r : S) * (if r = l then (1 : S) else 0)) =
            (f4_br52 px.1 cj l : S) := by
          have hpt : ∀ r : Fin 52, (f4_br52 px.1 cj r : S) * (if r = l then (1 : S) else 0) =
              if r = l then (f4_br52 px.1 cj r : S) else 0 := fun r => by split_ifs <;> ring
          simp_rw [hpt]; rw [Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ l)]
        rw [← hcol, hlhs]
        have hsplit : (∑ j : Fin 52, f4_row_eval S (1 : S) (1 : S) ((cj, (es, et), cy) :: pys) j *
            (f4_br52 px.1 j l : S)) =
            (cy : S) * (f4_br52 px.1 cj l : S) +
            ∑ j : Fin 52, f4_row_eval S (1 : S) (1 : S) pys j * (f4_br52 px.1 j l : S) := by
          dsimp only [f4_row_eval]; simp only [one_pow, mul_one]
          have hadd : ∀ j : Fin 52,
              ((if cj = j then (cy : S) else 0) + f4_row_eval S (1 : S) (1 : S) pys j) * (f4_br52 px.1 j l : S) =
              (if cj = j then (cy : S) * (f4_br52 px.1 j l : S) else 0) +
              f4_row_eval S (1 : S) (1 : S) pys j * (f4_br52 px.1 j l : S) := fun j => by split_ifs <;> ring
          simp_rw [hadd]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ cj, if_pos (Finset.mem_univ cj)]
        rw [hsplit]; push_cast; ring
  dsimp only [f4_bk_rows]
  induction X generalizing acc with
  | nil => simp [f4_row_eval]
  | cons px pxs ihx =>
      rcases px with ⟨ci, ⟨es, et⟩, cx⟩
      dsimp only [List.foldr_cons]; rw [hinner (ci, (es, et), cx), ihx]
      have hsplit : (∑ i : Fin 52, ∑ j : Fin 52,
          f4_row_eval S (1 : S) (1 : S) ((ci, (es, et), cx) :: pxs) i *
            f4_row_eval S (1 : S) (1 : S) Y j * (f4_br52 i j l : S)) =
          (cx : S) * (∑ j : Fin 52, f4_row_eval S (1 : S) (1 : S) Y j * (f4_br52 ci j l : S)) +
          ∑ i : Fin 52, ∑ j : Fin 52,
            f4_row_eval S (1 : S) (1 : S) pxs i * f4_row_eval S (1 : S) (1 : S) Y j * (f4_br52 i j l : S) := by
        dsimp only [f4_row_eval]; simp only [one_pow, mul_one]
        have hadd : ∀ i : Fin 52,
            (∑ j : Fin 52, ((if ci = i then (cx : S) else 0) + f4_row_eval S (1 : S) (1 : S) pxs i) *
              f4_row_eval S (1 : S) (1 : S) Y j * (f4_br52 i j l : S)) =
            (if ci = i then (cx : S) * (∑ j : Fin 52, f4_row_eval S (1 : S) (1 : S) Y j * (f4_br52 i j l : S)) else 0) +
            (∑ j : Fin 52, f4_row_eval S (1 : S) (1 : S) pxs i *
              f4_row_eval S (1 : S) (1 : S) Y j * (f4_br52 i j l : S)) := by
          intro i; by_cases hci : ci = i
          · simp only [hci, ↓reduceIte, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          · simp only [hci, ↓reduceIte, zero_add]
        simp_rw [hadd]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ ci, if_pos (Finset.mem_univ ci)]
      rw [hsplit]; ring

theorem f4_Dcol_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d : Fin 48) (a r : Fin 52) :
    f4_row_eval S (1 : S) (1 : S) (f4_Dcol1_row d a) r = f4_D52 S d r a ∧
    f4_row_eval S (1 : S) (1 : S) (f4_Dcol2_row d a) r = (f4_D52 S d * f4_D52 S d) r a := by
  let u : Fin 52 := ⟨4 + d.val, by omega⟩
  have hcol : ∀ x : Fin 52,
      ((f4_br_col u x).map (fun p => (p.2 : S) * (if p.1 = r then (1 : S) else 0))).sum =
        f4_D52 S d r x := by
    intro x
    rw [← f4_br52_col_sum u x (fun l => if l = r then (1 : S) else 0)]
    have hpt : ∀ l : Fin 52, (f4_br52 u x l : S) * (if l = r then (1 : S) else 0) =
        if l = r then (f4_br52 u x l : S) else 0 := fun l => by split_ifs <;> ring
    simp_rw [hpt]; rw [Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]; rfl
  constructor
  · dsimp only [f4_Dcol1_row]; rw [f4_ins_pairs_00_eval h3, hcol a]; dsimp [f4_row_eval]; ring
  · dsimp only [f4_Dcol2_row]
    have hfold : ∀ L : List (Fin 52 × ℤ),
        f4_row_eval S (1 : S) (1 : S)
          (L.foldr (fun p acc => f4_ins_pairs_00 p.2 (f4_br_col u p.1) acc) []) r =
        ((L.map (fun p => (p.2 : S) * f4_D52 S d r p.1)).sum) := by
      intro L; induction L with
      | nil => rfl
      | cons p ps ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons, f4_ins_pairs_00_eval h3, ih, hcol p.1]
    rw [hfold, ← f4_br52_col_sum u a (fun m => f4_D52 S d r m), Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro m _; dsimp [f4_D52]; ring

def f4_D_deg34_one (d : Fin 48) : Bool :=
  (List.finRange 52).all (fun a =>
    let a2 := f4_Dcol2_row d a
    let a1 := f4_Dcol1_row d a
    (List.finRange 52).all (fun b =>
      let b2 := f4_Dcol2_row d b
      if a2.isEmpty && b2.isEmpty then true
      else
        let b1 := f4_Dcol1_row d b
        (f4_bk_rows 1 a2 b1 (f4_bk_rows 1 a1 b2 [])).isEmpty &&
        (f4_bk_rows 1 a2 b2 []).isEmpty))

def f4_D_deg34_chunk (lo hi : ℕ) : Bool :=
  (List.finRange 48).all (fun d => if lo ≤ d.val ∧ d.val < hi then f4_D_deg34_one d else true)

theorem f4_D_deg34_c0 : f4_D_deg34_chunk 0 8 = true := by decide
theorem f4_D_deg34_c1 : f4_D_deg34_chunk 8 16 = true := by decide
theorem f4_D_deg34_c2 : f4_D_deg34_chunk 16 24 = true := by decide
theorem f4_D_deg34_c3 : f4_D_deg34_chunk 24 32 = true := by decide
theorem f4_D_deg34_c4 : f4_D_deg34_chunk 32 40 = true := by decide
theorem f4_D_deg34_c5 : f4_D_deg34_chunk 40 48 = true := by decide

def f4_D_deg34_ok : Bool := (List.finRange 48).all f4_D_deg34_one

theorem f4_D_deg34_ok_true : f4_D_deg34_ok = true := by
  dsimp only [f4_D_deg34_ok]; rw [List.all_eq_true]; intro d _
  have h0 := f4_D_deg34_c0; have h1 := f4_D_deg34_c1; have h2 := f4_D_deg34_c2
  have h3 := f4_D_deg34_c3; have h4 := f4_D_deg34_c4; have h5 := f4_D_deg34_c5
  dsimp only [f4_D_deg34_chunk] at h0 h1 h2 h3 h4 h5
  rw [List.all_eq_true] at h0 h1 h2 h3 h4 h5
  have q0 := h0 d (List.mem_finRange d); have q1 := h1 d (List.mem_finRange d)
  have q2 := h2 d (List.mem_finRange d); have q3 := h3 d (List.mem_finRange d)
  have q4 := h4 d (List.mem_finRange d); have q5 := h5 d (List.mem_finRange d)
  by_cases c0 : 0 ≤ d.val ∧ d.val < 8; · rwa [if_pos c0] at q0
  by_cases c1 : 8 ≤ d.val ∧ d.val < 16; · rwa [if_pos c1] at q1
  by_cases c2 : 16 ≤ d.val ∧ d.val < 24; · rwa [if_pos c2] at q2
  by_cases c3 : 24 ≤ d.val ∧ d.val < 32; · rwa [if_pos c3] at q3
  by_cases c4 : 32 ≤ d.val ∧ d.val < 40; · rwa [if_pos c4] at q4
  have c5 : 40 ≤ d.val ∧ d.val < 48 := ⟨by omega, d.isLt⟩
  rwa [if_pos c5] at q5

theorem f4_D52_leibniz {S : Type*} [CommRing S]
    (hJac52 : ∀ x y z w : Fin 52, ∑ m : Fin 52,
      (f4_br52 x y m * f4_br52 m z w + f4_br52 y z m * f4_br52 m x w + f4_br52 z x m * f4_br52 m y w) = 0)
    (d : Fin 48) (X Y : Fin 52 → S) (l : Fin 52) :
    (∑ m : Fin 52, f4_D52 S d l m * (∑ i : Fin 52, ∑ j : Fin 52, X i * Y j * (f4_br52 i j m : S))) =
      (∑ i : Fin 52, ∑ j : Fin 52, (∑ r : Fin 52, f4_D52 S d i r * X r) * Y j * (f4_br52 i j l : S)) +
      (∑ i : Fin 52, ∑ j : Fin 52, X i * (∑ r : Fin 52, f4_D52 S d j r * Y r) * (f4_br52 i j l : S)) := by
  let u : Fin 52 := ⟨4 + d.val, by omega⟩
  have hpt : ∀ a b : Fin 52,
      (∑ m : Fin 52, (f4_br52 u m l : S) * (f4_br52 a b m : S)) =
      (∑ m : Fin 52, (f4_br52 u a m : S) * (f4_br52 m b l : S)) +
      (∑ m : Fin 52, (f4_br52 u b m : S) * (f4_br52 a m l : S)) := by
    intro a b
    have hj := congr_arg (Int.cast : ℤ → S) (hJac52 u a b l)
    push_cast at hj
    have hsk : ∀ m : Fin 52,
        (f4_br52 u a m : S) * (f4_br52 m b l : S) +
        (f4_br52 a b m : S) * (f4_br52 m u l : S) +
        (f4_br52 b u m : S) * (f4_br52 m a l : S) =
        (f4_br52 u a m : S) * (f4_br52 m b l : S) -
        (f4_br52 u m l : S) * (f4_br52 a b m : S) +
        (f4_br52 u b m : S) * (f4_br52 a m l : S) := by
      intro m
      have s1 := congr_arg (Int.cast : ℤ → S) (f4_br52_skew m u l)
      have s2 := congr_arg (Int.cast : ℤ → S) (f4_br52_skew b u m)
      have s3 := congr_arg (Int.cast : ℤ → S) (f4_br52_skew m a l)
      push_cast at s1 s2 s3; rw [s1, s2, s3]; ring
    simp_rw [hsk, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hj
    linear_combination -hj
  dsimp only [f4_D52, Matrix.of_apply]
  have hlhs : (∑ m : Fin 52, (f4_br52 u m l : S) * (∑ i : Fin 52, ∑ j : Fin 52, X i * Y j * (f4_br52 i j m : S))) =
      ∑ a : Fin 52, ∑ b : Fin 52, X a * Y b * (∑ m : Fin 52, (f4_br52 u m l : S) * (f4_br52 a b m : S)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro m _; ring
  have hr1' : (∑ i : Fin 52, ∑ b : Fin 52, (∑ a : Fin 52, (f4_br52 u a i : S) * X a) * Y b * (f4_br52 i b l : S)) =
      ∑ a : Fin 52, ∑ b : Fin 52, X a * Y b * (∑ i : Fin 52, (f4_br52 u a i : S) * (f4_br52 i b l : S)) := by
    trans (∑ i : Fin 52, ∑ a : Fin 52, ∑ b : Fin 52, X a * Y b * ((f4_br52 u a i : S) * (f4_br52 i b l : S)))
    · apply Finset.sum_congr rfl; intro i _
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _; ring
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
      rw [← Finset.mul_sum]
  have hr2' : (∑ a : Fin 52, ∑ j : Fin 52, X a * (∑ b : Fin 52, (f4_br52 u b j : S) * Y b) * (f4_br52 a j l : S)) =
      ∑ a : Fin 52, ∑ b : Fin 52, X a * Y b * (∑ j : Fin 52, (f4_br52 u b j : S) * (f4_br52 a j l : S)) := by
    apply Finset.sum_congr rfl; intro a _
    trans (∑ j : Fin 52, ∑ b : Fin 52, X a * Y b * ((f4_br52 u b j : S) * (f4_br52 a j l : S)))
    · apply Finset.sum_congr rfl; intro j _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _; ring
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
      rw [← Finset.mul_sum]
  rw [hlhs, hr1', hr2', ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [hpt a b]; ring

 

def f4_bk {S : Type*} [CommRing S] (X Y : Fin 52 → S) (l : Fin 52) : S :=
  ∑ i : Fin 52, ∑ j : Fin 52, X i * Y j * (f4_br52 i j l : S)

def f4_opD {S : Type*} [CommRing S] (d : Fin 48) (X : Fin 52 → S) (i : Fin 52) : S :=
  ∑ r : Fin 52, f4_D52 S d i r * X r

theorem f4_bk_lin_left {S : Type*} [CommRing S] (c1 c2 : S) (X1 X2 Y : Fin 52 → S) (l : Fin 52) :
    f4_bk (fun i => c1 * X1 i + c2 * X2 i) Y l = c1 * f4_bk X1 Y l + c2 * f4_bk X2 Y l := by
  dsimp only [f4_bk]
  have h1 : ∀ i : Fin 52,
      (∑ j : Fin 52, (c1 * X1 i + c2 * X2 i) * Y j * (f4_br52 i j l : S)) =
      c1 * (∑ j : Fin 52, X1 i * Y j * (f4_br52 i j l : S)) +
      c2 * (∑ j : Fin 52, X2 i * Y j * (f4_br52 i j l : S)) := by
    intro i; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [h1]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem f4_bk_lin_right {S : Type*} [CommRing S] (c1 c2 : S) (X Y1 Y2 : Fin 52 → S) (l : Fin 52) :
    f4_bk X (fun j => c1 * Y1 j + c2 * Y2 j) l = c1 * f4_bk X Y1 l + c2 * f4_bk X Y2 l := by
  dsimp only [f4_bk]
  have h1 : ∀ i : Fin 52,
      (∑ j : Fin 52, X i * (c1 * Y1 j + c2 * Y2 j) * (f4_br52 i j l : S)) =
      c1 * (∑ j : Fin 52, X i * Y1 j * (f4_br52 i j l : S)) +
      c2 * (∑ j : Fin 52, X i * Y2 j * (f4_br52 i j l : S)) := by
    intro i; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [h1]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem f4_D_deg34_zero {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d : Fin 48) (a b l : Fin 52) :
    let A1 : Fin 52 → S := fun r => f4_D52 S d r a
    let A2 : Fin 52 → S := fun r => (f4_D52 S d * f4_D52 S d) r a
    let B1 : Fin 52 → S := fun r => f4_D52 S d r b
    let B2 : Fin 52 → S := fun r => (f4_D52 S d * f4_D52 S d) r b
    f4_bk A2 B1 l + f4_bk A1 B2 l = 0 ∧ f4_bk A2 B2 l = 0 := by
  intro A1 A2 B1 B2
  have ha := fun r => f4_Dcol_eval (S := S) h3 d a r
  have hb := fun r => f4_Dcol_eval (S := S) h3 d b r
  have hA1 : A1 = f4_row_eval S (1 : S) (1 : S) (f4_Dcol1_row d a) := by ext r; exact (ha r).1.symm
  have hA2 : A2 = f4_row_eval S (1 : S) (1 : S) (f4_Dcol2_row d a) := by ext r; exact (ha r).2.symm
  have hB1 : B1 = f4_row_eval S (1 : S) (1 : S) (f4_Dcol1_row d b) := by ext r; exact (hb r).1.symm
  have hB2 : B2 = f4_row_eval S (1 : S) (1 : S) (f4_Dcol2_row d b) := by ext r; exact (hb r).2.symm
  by_cases hemp : (f4_Dcol2_row d a).isEmpty = true ∧ (f4_Dcol2_row d b).isEmpty = true
  · rcases hemp with ⟨hea, heb⟩
    rw [List.isEmpty_iff] at hea heb
    have hA20 : ∀ r, A2 r = 0 := fun r => by rw [hA2, hea]; rfl
    have hB20 : ∀ r, B2 r = 0 := fun r => by rw [hB2, heb]; rfl
    dsimp [f4_bk]; simp [hA20, hB20]
  · have hok := f4_D_deg34_ok_true
    dsimp only [f4_D_deg34_ok] at hok; rw [List.all_eq_true] at hok
    have hd := hok d (List.mem_finRange d)
    dsimp only [f4_D_deg34_one] at hd; rw [List.all_eq_true] at hd
    have ha_ok := hd a (List.mem_finRange a); rw [List.all_eq_true] at ha_ok
    have hb_ok := ha_ok b (List.mem_finRange b)
    try dsimp only at hb_ok
    have hcond_f : ((f4_Dcol2_row d a).isEmpty && (f4_Dcol2_row d b).isEmpty) = false := by
      rw [Bool.and_eq_false_iff]; by_contra hnot; push_neg at hnot
      exact hemp ⟨Bool.not_eq_false _ ▸ hnot.1, Bool.not_eq_false _ ▸ hnot.2⟩
    rw [hcond_f] at hb_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hb_ok
    rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at hb_ok
    have hev3 : f4_row_eval S (1 : S) (1 : S)
        (f4_bk_rows 1 (f4_Dcol2_row d a) (f4_Dcol1_row d b)
          (f4_bk_rows 1 (f4_Dcol1_row d a) (f4_Dcol2_row d b) [])) l = 0 := by
      rw [hb_ok.1]; rfl
    have hev4 : f4_row_eval S (1 : S) (1 : S)
        (f4_bk_rows 1 (f4_Dcol2_row d a) (f4_Dcol2_row d b) []) l = 0 := by
      rw [hb_ok.2]; rfl
    rw [f4_bk_rows_eval h3, f4_bk_rows_eval h3] at hev3
    rw [f4_bk_rows_eval h3] at hev4
    dsimp only [f4_row_eval] at hev3 hev4
    rw [← hA2, ← hB1, ← hA1, ← hB2] at hev3
    rw [← hA2, ← hB2] at hev4
    change ((1 : ℤ) : S) * f4_bk A2 B1 l + (((1 : ℤ) : S) * f4_bk A1 B2 l + 0) = 0 at hev3
    change ((1 : ℤ) : S) * f4_bk A2 B2 l + 0 = 0 at hev4
    push_cast at hev3 hev4
    exact ⟨by linear_combination hev3, by linear_combination hev4⟩

theorem f4_step52_br_auto {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (hJac52 : ∀ x y z w : Fin 52, ∑ m : Fin 52,
      (f4_br52 x y m * f4_br52 m z w + f4_br52 y z m * f4_br52 m x w + f4_br52 z x m * f4_br52 m y w) = 0)
    (d : Fin 48) (s : S) (a b l : Fin 52) :
    (∑ i : Fin 52, ∑ j : Fin 52, f4_step52 S d s i a * f4_step52 S d s j b * (f4_br52 i j l : S)) =
      ∑ m : Fin 52, f4_step52 S d s l m * (f4_br52 a b m : S) := by
  let A0 : Fin 52 → S := fun r => if r = a then 1 else 0
  let A1 : Fin 52 → S := fun r => f4_D52 S d r a
  let A2 : Fin 52 → S := fun r => (f4_D52 S d * f4_D52 S d) r a
  let B0 : Fin 52 → S := fun r => if r = b then 1 else 0
  let B1 : Fin 52 → S := fun r => f4_D52 S d r b
  let B2 : Fin 52 → S := fun r => (f4_D52 S d * f4_D52 S d) r b
  have hDA0 : f4_opD d A0 = A1 := by
    ext r; dsimp [f4_opD, A0, A1]
    have h1 : ∀ c : Fin 52, f4_D52 S d r c * (if c = a then (1 : S) else 0) =
        if c = a then f4_D52 S d r c else 0 := fun c => by split_ifs <;> ring
    simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
  have hDA1 : f4_opD d A1 = A2 := by ext r; rfl
  have hDB0 : f4_opD d B0 = B1 := by
    ext r; dsimp [f4_opD, B0, B1]
    have h1 : ∀ c : Fin 52, f4_D52 S d r c * (if c = b then (1 : S) else 0) =
        if c = b then f4_D52 S d r c else 0 := fun c => by split_ifs <;> ring
    simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ b)]
  have hDB1 : f4_opD d B1 = B2 := by ext r; rfl
  have hleib : ∀ (X Y : Fin 52 → S) (r : Fin 52),
      f4_opD d (f4_bk X Y) r = f4_bk (f4_opD d X) Y r + f4_bk X (f4_opD d Y) r :=
    fun X Y r => f4_D52_leibniz hJac52 d X Y r
  have hcol_a : (fun i => f4_step52 S d s i a) =
      (fun i => (1 : S) * ((1 : S) * A0 i + s * A1 i) + (-(s ^ 2)) * A2 i) := by
    ext i; dsimp [f4_step52, A0, A1, A2, Matrix.one_apply]; split_ifs <;> ring
  have hcol_b : (fun j => f4_step52 S d s j b) =
      (fun j => (1 : S) * ((1 : S) * B0 j + s * B1 j) + (-(s ^ 2)) * B2 j) := by
    ext j; dsimp [f4_step52, B0, B1, B2, Matrix.one_apply]; split_ifs <;> ring
  change f4_bk (fun i => f4_step52 S d s i a) (fun j => f4_step52 S d s j b) l = _
  rw [hcol_a, hcol_b,
      f4_bk_lin_left, f4_bk_lin_left,
      f4_bk_lin_right, f4_bk_lin_right, f4_bk_lin_right,
      f4_bk_lin_right, f4_bk_lin_right, f4_bk_lin_right]
  have hbk00 : ∀ m : Fin 52, f4_bk A0 B0 m = (f4_br52 a b m : S) := by
    intro m; dsimp [f4_bk, A0, B0]
    have hi : ∀ i : Fin 52, (∑ j : Fin 52, (if i = a then (1 : S) else 0) * (if j = b then 1 else 0) * (f4_br52 i j m : S)) =
        if i = a then (f4_br52 a b m : S) else 0 := by
      intro i; by_cases hia : i = a
      · simp only [hia, ↓reduceIte, one_mul]
        have hj : ∀ j : Fin 52, (if j = b then (1 : S) else 0) * (f4_br52 a j m : S) =
            if j = b then (f4_br52 a j m : S) else 0 := fun j => by split_ifs <;> ring
        simp_rw [hj]; rw [Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ b)]
      · simp only [hia, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hi]; rw [Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
  have hrhs : (∑ m : Fin 52, f4_step52 S d s l m * (f4_br52 a b m : S)) =
      f4_bk A0 B0 l + s * f4_opD d (f4_bk A0 B0) l - s ^ 2 * f4_opD d (f4_opD d (f4_bk A0 B0)) l := by
    simp_rw [← hbk00]
    have hpt : ∀ m : Fin 52, f4_step52 S d s l m * f4_bk A0 B0 m =
        (if l = m then f4_bk A0 B0 m else 0) + s * (f4_D52 S d l m * f4_bk A0 B0 m) -
        s ^ 2 * ((f4_D52 S d * f4_D52 S d) l m * f4_bk A0 B0 m) := by
      intro m; dsimp [f4_step52, Matrix.one_apply]; split_ifs <;> ring
    simp_rw [hpt]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq Finset.univ l, if_pos (Finset.mem_univ l),
        ← Finset.mul_sum, ← Finset.mul_sum]
    apply congr_arg₂ (· - ·) rfl; apply congr_arg₂ (· * ·) rfl
    dsimp [f4_opD]; simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hrhs]
  have hd1 : f4_opD d (f4_bk A0 B0) = fun r => f4_bk A1 B0 r + f4_bk A0 B1 r := by
    ext r; rw [hleib A0 B0 r, hDA0, hDB0]
  have hd2 : f4_opD d (f4_opD d (f4_bk A0 B0)) l =
      f4_bk A2 B0 l + 2 * f4_bk A1 B1 l + f4_bk A0 B2 l := by
    rw [hd1]
    have hlin : f4_opD d (fun r => f4_bk A1 B0 r + f4_bk A0 B1 r) l =
        f4_opD d (f4_bk A1 B0) l + f4_opD d (f4_bk A0 B1) l := by
      dsimp [f4_opD]; simp_rw [mul_add]; exact Finset.sum_add_distrib
    rw [hlin, hleib A1 B0 l, hleib A0 B1 l, hDA1, hDB0, hDA0, hDB1]; ring
  rw [congr_fun hd1 l, hd2]
  have ⟨hdeg3, hdeg4⟩ := f4_D_deg34_zero (S := S) h3 d a b l
  linear_combination (- s ^ 3) * hdeg3 + (s ^ 4) * hdeg4 + (s ^ 2 * f4_bk A1 B1 l) * h3

theorem f4_ad52_step52_conj {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (hJac52 : ∀ x y z w : Fin 52, ∑ m : Fin 52,
      (f4_br52 x y m * f4_br52 m z w + f4_br52 y z m * f4_br52 m x w + f4_br52 z x m * f4_br52 m y w) = 0)
    (d : Fin 48) (t : S) (v : Fin 52 → S) :
    f4_ad52 (f4_X_of_cov (fun j => ∑ l : Fin 52, v l * f4_step52 S d t l j)) =
      f4_step52 S d (-t) * f4_ad52 (f4_X_of_cov v) * f4_step52 S d t := by
  set X := f4_X_of_cov v
  set G := f4_step52 S d (-t)
  have hGX : f4_X_of_cov (fun j => ∑ l : Fin 52, v l * f4_step52 S d t l j) =
      fun i => ∑ a : Fin 52, G i a * X a := by
    ext i; exact f4_X_of_cov_step52 h3 d t v i
  rw [hGX]
  have hinter : f4_ad52 (fun i => ∑ a : Fin 52, G i a * X a) * G = G * f4_ad52 X := by
    ext l b
    dsimp only [f4_ad52, Matrix.mul_apply, Matrix.of_apply]
    have hlhs : (∑ j : Fin 52, (∑ i : Fin 52, (∑ a : Fin 52, G i a * X a) * (f4_br52 i j l : S)) * G j b) =
        ∑ a : Fin 52, X a * (∑ i : Fin 52, ∑ j : Fin 52, G i a * G j b * (f4_br52 i j l : S)) := by
      trans (∑ j : Fin 52, ∑ a : Fin 52, ∑ i : Fin 52, X a * (G i a * G j b * (f4_br52 i j l : S)))
      · apply Finset.sum_congr rfl; intro j _
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro i _; ring
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    have hrhs : (∑ m : Fin 52, G l m * (∑ a : Fin 52, X a * (f4_br52 a b m : S))) =
        ∑ a : Fin 52, X a * (∑ m : Fin 52, G l m * (f4_br52 a b m : S)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      trans (∑ m : Fin 52, X a * (G l m * (f4_br52 a b m : S)))
      · apply Finset.sum_congr rfl; intro m _; ring
      · rw [← Finset.mul_sum]
    rw [hlhs, hrhs]
    apply Finset.sum_congr rfl; intro a _
    rw [f4_step52_br_auto h3 hJac52 d (-t) a b l]
  calc f4_ad52 (fun i => ∑ a : Fin 52, G i a * X a)
      = f4_ad52 (fun i => ∑ a : Fin 52, G i a * X a) * (G * f4_step52 S d t) := by
          have hinv : G * f4_step52 S d t = 1 := by
            dsimp [G]; rw [f4_step52_add h3, neg_add_cancel, f4_step52_zero]
          rw [hinv, Matrix.mul_one]
    _ = (f4_ad52 (fun i => ∑ a : Fin 52, G i a * X a) * G) * f4_step52 S d t := by
          rw [Matrix.mul_assoc]
    _ = G * f4_ad52 X * f4_step52 S d t := by rw [hinter]

theorem f4_conj_pow_eq_zero {S : Type*} [CommRing S]
    (G H A : Matrix (Fin 52) (Fin 52) S) (hGH : G * H = 1) (hHG : H * G = 1) (n : ℕ) :
    (G * A * H) ^ n = 0 ↔ A ^ n = 0 := by
  have hpow : ∀ m : ℕ, (G * A * H) ^ m = G * (A ^ m) * H := by
    intro m; induction m with
    | zero => simp [hGH]
    | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        calc (G * A ^ m * H) * (G * A * H)
            = G * A ^ m * (H * G) * A * H := by simp only [Matrix.mul_assoc]
          _ = G * (A ^ m * A) * H := by rw [hHG, Matrix.mul_one, Matrix.mul_assoc G (A ^ m) A]
  rw [hpow n]
  constructor
  · intro h0
    calc A ^ n = 1 * (A ^ n) * 1 := by simp
      _ = (H * G) * (A ^ n) * (H * G) := by rw [hHG]
      _ = H * (G * (A ^ n) * H) * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  · intro h0; rw [h0]; simp

theorem f4_ad52_step52_pow23_iff {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (hJac52 : ∀ x y z w : Fin 52, ∑ m : Fin 52,
      (f4_br52 x y m * f4_br52 m z w + f4_br52 y z m * f4_br52 m x w + f4_br52 z x m * f4_br52 m y w) = 0)
    (d : Fin 48) (t : S) (v : Fin 52 → S) :
    (f4_ad52 (f4_X_of_cov (fun j => ∑ l : Fin 52, v l * f4_step52 S d t l j))) ^ 23 = 0 ↔
      (f4_ad52 (f4_X_of_cov v)) ^ 23 = 0 := by
  rw [f4_ad52_step52_conj h3 hJac52 d t v]
  apply f4_conj_pow_eq_zero (f4_step52 S d (-t)) (f4_step52 S d t)
  · rw [f4_step52_add h3, neg_add_cancel, f4_step52_zero]
  · rw [f4_step52_add h3, add_neg_cancel, f4_step52_zero]

 

abbrev f4_Mon5 := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev f4_Poly5 := List (f4_Mon5 × ℤ)
abbrev f4_Vec5 := List (Fin 52 × f4_Poly5)

def f4_mon5_eval {S : Type*} [CommRing S] (d2 d4 d6 d8 d12 : S) (m : f4_Mon5) : S :=
  d2 ^ m.1 * d4 ^ m.2.1 * d6 ^ m.2.2.1 * d8 ^ m.2.2.2.1 * d12 ^ m.2.2.2.2

def f4_poly5_eval {S : Type*} [CommRing S] (d2 d4 d6 d8 d12 : S) : f4_Poly5 → S
  | [] => 0
  | (m, c) :: rest => (c : S) * f4_mon5_eval d2 d4 d6 d8 d12 m + f4_poly5_eval d2 d4 d6 d8 d12 rest

def f4_poly5_ins (m : f4_Mon5) (c : ℤ) : f4_Poly5 → f4_Poly5
  | [] => if c % 3 = 0 then [] else [(m, c % 3)]
  | (m', c') :: rest =>
      if m = m' then
        if (c' + c) % 3 = 0 then rest else (m', (c' + c) % 3) :: rest
      else (m', c') :: f4_poly5_ins m c rest

theorem f4_poly5_ins_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) (m : f4_Mon5) (c : ℤ) :
    ∀ p : f4_Poly5,
      f4_poly5_eval d2 d4 d6 d8 d12 (f4_poly5_ins m c p) =
        (c : S) * f4_mon5_eval d2 d4 d6 d8 d12 m + f4_poly5_eval d2 d4 d6 d8 d12 p
  | [] => by
      dsimp only [f4_poly5_ins]
      by_cases hc0 : c % 3 = 0
      · rw [if_pos hc0]; dsimp [f4_poly5_eval]
        have hcS : (c : S) = 0 := by simpa using f4_int_mod3_eq h3 c 0 hc0
        rw [hcS]; try ring
      · rw [if_neg hc0]; dsimp [f4_poly5_eval]
        have hcS : ((c % 3 : ℤ) : S) = (c : S) := f4_int_mod3_eq h3 (c % 3) c (Int.emod_emod _ _)
        rw [hcS]; try ring
  | (m', c') :: rest => by
      dsimp only [f4_poly5_ins]
      by_cases hm : m = m'
      · subst hm; rw [if_pos rfl]
        by_cases hsum0 : (c' + c) % 3 = 0
        · rw [if_pos hsum0]; dsimp only [f4_poly5_eval]
          have hsumS : ((c' + c : ℤ) : S) = 0 := by simpa using f4_int_mod3_eq h3 (c' + c) 0 hsum0
          calc f4_poly5_eval d2 d4 d6 d8 d12 rest
              = ((c' + c : ℤ) : S) * f4_mon5_eval d2 d4 d6 d8 d12 m + f4_poly5_eval d2 d4 d6 d8 d12 rest := by
                  rw [hsumS]; ring
            _ = _ := by push_cast; ring
        · rw [if_neg hsum0]; dsimp only [f4_poly5_eval]
          have hsumS : (((c' + c) % 3 : ℤ) : S) = ((c' + c : ℤ) : S) :=
            f4_int_mod3_eq h3 ((c' + c) % 3) (c' + c) (Int.emod_emod _ _)
          rw [hsumS]; push_cast; ring
      · rw [if_neg hm]; dsimp only [f4_poly5_eval]
        rw [f4_poly5_ins_eval h3 d2 d4 d6 d8 d12 m c rest]; ring

def f4_poly5_add_sc (sc : ℤ) : f4_Poly5 → f4_Poly5 → f4_Poly5
  | [], acc => acc
  | (m, c) :: xs, acc => f4_poly5_ins m (sc * c) (f4_poly5_add_sc sc xs acc)

theorem f4_poly5_add_sc_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) (sc : ℤ) :
    ∀ (xs acc : f4_Poly5),
      f4_poly5_eval d2 d4 d6 d8 d12 (f4_poly5_add_sc sc xs acc) =
        (sc : S) * f4_poly5_eval d2 d4 d6 d8 d12 xs + f4_poly5_eval d2 d4 d6 d8 d12 acc
  | [], acc => by dsimp [f4_poly5_add_sc, f4_poly5_eval]; ring
  | (m, c) :: xs, acc => by
      dsimp only [f4_poly5_add_sc, f4_poly5_eval]
      rw [f4_poly5_ins_eval h3, f4_poly5_add_sc_eval h3 d2 d4 d6 d8 d12 sc xs acc]
      push_cast; ring

def f4_mon5_add (a b : f4_Mon5) : f4_Mon5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

theorem f4_mon5_add_eval {S : Type*} [CommRing S] (d2 d4 d6 d8 d12 : S) (a b : f4_Mon5) :
    f4_mon5_eval d2 d4 d6 d8 d12 (f4_mon5_add a b) =
      f4_mon5_eval d2 d4 d6 d8 d12 a * f4_mon5_eval d2 d4 d6 d8 d12 b := by
  dsimp [f4_mon5_eval, f4_mon5_add]; simp only [pow_add]; ring

def f4_poly5_mul (p q : f4_Poly5) : f4_Poly5 :=
  p.foldr (fun x acc1 =>
    q.foldr (fun y acc2 => f4_poly5_ins (f4_mon5_add x.1 y.1) (x.2 * y.2) acc2) acc1) []

theorem f4_poly5_mul_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) (p q : f4_Poly5) :
    f4_poly5_eval d2 d4 d6 d8 d12 (f4_poly5_mul p q) =
      f4_poly5_eval d2 d4 d6 d8 d12 p * f4_poly5_eval d2 d4 d6 d8 d12 q := by
  have hinner : ∀ (x : f4_Mon5 × ℤ) (qs acc : f4_Poly5),
      f4_poly5_eval d2 d4 d6 d8 d12
        (qs.foldr (fun y acc2 => f4_poly5_ins (f4_mon5_add x.1 y.1) (x.2 * y.2) acc2) acc) =
      ((x.2 : S) * f4_mon5_eval d2 d4 d6 d8 d12 x.1) * f4_poly5_eval d2 d4 d6 d8 d12 qs +
        f4_poly5_eval d2 d4 d6 d8 d12 acc := by
    intro x qs; induction qs with
    | nil => intro acc; dsimp [f4_poly5_eval]; ring
    | cons y ys ih =>
        intro acc; simp only [List.foldr_cons, f4_poly5_ins_eval h3, ih, f4_mon5_add_eval]
        dsimp only [f4_poly5_eval]; push_cast; ring
  dsimp only [f4_poly5_mul]
  induction p with
  | nil => dsimp [f4_poly5_eval]; ring
  | cons x xs ih =>
      simp only [List.foldr_cons, hinner, ih]
      dsimp only [f4_poly5_eval]; ring

def f4_vec5_eval {S : Type*} [CommRing S] (d2 d4 d6 d8 d12 : S) : f4_Vec5 → Fin 52 → S
  | [], _ => 0
  | (i, p) :: rest, r =>
      (if i = r then f4_poly5_eval d2 d4 d6 d8 d12 p else 0) + f4_vec5_eval d2 d4 d6 d8 d12 rest r

def f4_vec5_ins (l : Fin 52) (sc : ℤ) (p : f4_Poly5) : f4_Vec5 → f4_Vec5
  | [] =>
      let q := f4_poly5_add_sc sc p []
      if q.isEmpty then [] else [(l, q)]
  | (l', p') :: rest =>
      if l = l' then
        let q := f4_poly5_add_sc sc p p'
        if q.isEmpty then rest else (l', q) :: rest
      else (l', p') :: f4_vec5_ins l sc p rest

theorem f4_vec5_ins_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) (l : Fin 52) (sc : ℤ) (p : f4_Poly5) :
    ∀ (V : f4_Vec5) (r : Fin 52),
      f4_vec5_eval d2 d4 d6 d8 d12 (f4_vec5_ins l sc p V) r =
        (if l = r then (sc : S) * f4_poly5_eval d2 d4 d6 d8 d12 p else 0) +
          f4_vec5_eval d2 d4 d6 d8 d12 V r
  | [], r => by
      dsimp only [f4_vec5_ins]
      set q := f4_poly5_add_sc sc p []
      have hq : f4_poly5_eval d2 d4 d6 d8 d12 q = (sc : S) * f4_poly5_eval d2 d4 d6 d8 d12 p := by
        dsimp [q]; rw [f4_poly5_add_sc_eval h3]; dsimp [f4_poly5_eval]; ring
      by_cases hemp : q.isEmpty = true
      · rw [if_pos hemp]; dsimp [f4_vec5_eval]
        rw [List.isEmpty_iff] at hemp; rw [hemp] at hq; dsimp [f4_poly5_eval] at hq
        rw [← hq]; split_ifs <;> ring
      · rw [if_neg hemp]; dsimp [f4_vec5_eval]; rw [hq]; try ring
  | (l', p') :: rest, r => by
      dsimp only [f4_vec5_ins]
      by_cases hll : l = l'
      · subst hll; rw [if_pos rfl]
        set q := f4_poly5_add_sc sc p p'
        have hq : f4_poly5_eval d2 d4 d6 d8 d12 q =
            (sc : S) * f4_poly5_eval d2 d4 d6 d8 d12 p + f4_poly5_eval d2 d4 d6 d8 d12 p' :=
          f4_poly5_add_sc_eval h3 d2 d4 d6 d8 d12 sc p p'
        by_cases hemp : q.isEmpty = true
        · rw [if_pos hemp]; dsimp only [f4_vec5_eval]
          rw [List.isEmpty_iff] at hemp; rw [hemp] at hq; dsimp [f4_poly5_eval] at hq
          by_cases hlr : l = r
          · rw [if_pos hlr, if_pos hlr]; linear_combination hq
          · rw [if_neg hlr, if_neg hlr, zero_add, zero_add]
        · rw [if_neg hemp]; dsimp only [f4_vec5_eval]; rw [hq]
          split_ifs <;> ring
      · rw [if_neg hll]; dsimp only [f4_vec5_eval]
        rw [f4_vec5_ins_eval h3 d2 d4 d6 d8 d12 l sc p rest r]; ring

 

def f4_cov5_pol (j : Fin 52) : f4_Poly5 :=
  if 4 ≤ j.val ∧ j.val < 8 then [((0, 0, 0, 0, 0), 1)]
  else if j.val = 30 then [((1, 0, 0, 0, 0), 1)]
  else if j.val = 36 then [((0, 1, 0, 0, 0), 1)]
  else if j.val = 42 then [((0, 0, 1, 0, 0), 1)]
  else if j.val = 47 then [((0, 0, 0, 1, 0), 1)]
  else if j.val = 51 then [((0, 0, 0, 0, 1), 1)]
  else []

def f4_cov5_fun {S : Type*} [CommRing S] (d2 d4 d6 d8 d12 : S) (j : Fin 52) : S :=
  f4_xi0 j +
    (if j.val = 30 then d2 else 0) +
    (if j.val = 36 then d4 else 0) +
    (if j.val = 42 then d6 else 0) +
    (if j.val = 47 then d8 else 0) +
    (if j.val = 51 then d12 else 0)

theorem f4_cov5_pol_eval {S : Type*} [CommRing S] (d2 d4 d6 d8 d12 : S) (j : Fin 52) :
    f4_poly5_eval d2 d4 d6 d8 d12 (f4_cov5_pol j) = f4_cov5_fun d2 d4 d6 d8 d12 j := by
  fin_cases j <;> (dsimp [f4_cov5_pol, f4_cov5_fun, f4_poly5_eval, f4_mon5_eval, f4_xi0]; ring)

def f4_X5_pol (i : Fin 52) : f4_Poly5 :=
  (f4_Kinv_row i).foldr (fun p acc => f4_poly5_add_sc p.2 (f4_cov5_pol p.1) acc) []

theorem f4_X5_pol_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) (i : Fin 52) :
    f4_poly5_eval d2 d4 d6 d8 d12 (f4_X5_pol i) =
      f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12) i := by
  dsimp only [f4_X5_pol, f4_X_of_cov]
  generalize f4_Kinv_row i = L
  induction L with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons,
        f4_poly5_add_sc_eval h3, f4_cov5_pol_eval, ih]

def f4_X5_vec : f4_Vec5 :=
  (List.finRange 52).foldr (fun i acc => f4_vec5_ins i 1 (f4_X5_pol i) acc) []

theorem f4_X5_vec_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) (i : Fin 52) :
    f4_vec5_eval d2 d4 d6 d8 d12 f4_X5_vec i =
      f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12) i := by
  have hfold : ∀ L : List (Fin 52),
      f4_vec5_eval d2 d4 d6 d8 d12
        (L.foldr (fun r acc => f4_vec5_ins r 1 (f4_X5_pol r) acc) []) i =
      ((L.map (fun r => if r = i then f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12) r else 0)).sum) := by
    intro L; induction L with
    | nil => rfl
    | cons r rs ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons,
          f4_vec5_ins_eval h3, ih, f4_X5_pol_eval h3]
        split_ifs <;> (push_cast; ring)
  dsimp only [f4_X5_vec]; rw [hfold]
  rw [← f4_sum_eq_nodup_list (List.finRange 52) (List.nodup_finRange 52) _
        (fun r hr => absurd (List.mem_finRange r) hr)]
  rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

def f4_ad5_step (X V : f4_Vec5) : f4_Vec5 :=
  X.foldr (fun px acc1 =>
    V.foldr (fun pv acc2 =>
      let cs := f4_br_col px.1 pv.1
      if cs.isEmpty then acc2
      else
        let prod := f4_poly5_mul px.2 pv.2
        cs.foldr (fun c acc3 => f4_vec5_ins c.1 c.2 prod acc3) acc2) acc1) []

theorem f4_ad5_step_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) (X V : f4_Vec5) (l : Fin 52) :
    f4_vec5_eval d2 d4 d6 d8 d12 (f4_ad5_step X V) l =
      ∑ j : Fin 52, (∑ m : Fin 52,
        f4_vec5_eval d2 d4 d6 d8 d12 X m * (f4_br52 m j l : S)) *
          f4_vec5_eval d2 d4 d6 d8 d12 V j := by
  have hcs : ∀ (m j : Fin 52) (prod : f4_Poly5) (a0 : f4_Vec5),
      f4_vec5_eval d2 d4 d6 d8 d12
        (let cs := f4_br_col m j
         if cs.isEmpty then a0
         else cs.foldr (fun c acc3 => f4_vec5_ins c.1 c.2 prod acc3) a0) l =
      (f4_br52 m j l : S) * f4_poly5_eval d2 d4 d6 d8 d12 prod +
        f4_vec5_eval d2 d4 d6 d8 d12 a0 l := by
    intro m j prod a0
    have hfold_cs : ∀ L : List (Fin 52 × ℤ),
        f4_vec5_eval d2 d4 d6 d8 d12
          (L.foldr (fun c acc3 => f4_vec5_ins c.1 c.2 prod acc3) a0) l =
        ((L.map (fun c => (c.2 : S) * (if c.1 = l then (1 : S) else 0))).sum) *
          f4_poly5_eval d2 d4 d6 d8 d12 prod +
          f4_vec5_eval d2 d4 d6 d8 d12 a0 l := by
      intro L; induction L with
      | nil => simp
      | cons c cs ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons, f4_vec5_ins_eval h3, ih]
          split_ifs <;> ring
    have hsum_col : (((f4_br_col m j).map (fun c => (c.2 : S) * (if c.1 = l then (1 : S) else 0))).sum) =
        (f4_br52 m j l : S) := by
      rw [← f4_br52_col_sum m j (fun r => if r = l then (1 : S) else 0)]
      have hpt : ∀ r : Fin 52, (f4_br52 m j r : S) * (if r = l then (1 : S) else 0) =
          if r = l then (f4_br52 m j r : S) else 0 := fun r => by split_ifs <;> ring
      simp_rw [hpt]; rw [Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ l)]
    dsimp only
    by_cases hemp : (f4_br_col m j).isEmpty = true
    · rw [if_pos hemp]
      rw [List.isEmpty_iff] at hemp; rw [hemp] at hsum_col; simp only [List.map_nil, List.sum_nil] at hsum_col
      rw [← hsum_col, zero_mul, zero_add]
    · rw [if_neg hemp, hfold_cs, hsum_col]
  have hinner : ∀ (px : Fin 52 × f4_Poly5) (Vs a0 : f4_Vec5),
      f4_vec5_eval d2 d4 d6 d8 d12
        (Vs.foldr (fun pv acc2 =>
          let cs := f4_br_col px.1 pv.1
          if cs.isEmpty then acc2
          else
            let prod := f4_poly5_mul px.2 pv.2
            cs.foldr (fun c acc3 => f4_vec5_ins c.1 c.2 prod acc3) acc2) a0) l =
      f4_poly5_eval d2 d4 d6 d8 d12 px.2 *
        (∑ j : Fin 52, (f4_br52 px.1 j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 Vs j) +
      f4_vec5_eval d2 d4 d6 d8 d12 a0 l := by
    intro px Vs; induction Vs with
    | nil => intro a0; simp [f4_vec5_eval]
    | cons pv pvs ihv =>
        intro a0; rcases pv with ⟨cj, qv⟩
        simp only [List.foldr_cons]
        rw [hcs px.1 cj (f4_poly5_mul px.2 qv), f4_poly5_mul_eval h3, ihv]
        have hsp : (∑ j : Fin 52, (f4_br52 px.1 j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 ((cj, qv) :: pvs) j) =
            (f4_br52 px.1 cj l : S) * f4_poly5_eval d2 d4 d6 d8 d12 qv +
            ∑ j : Fin 52, (f4_br52 px.1 j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 pvs j := by
          dsimp only [f4_vec5_eval]
          have hadd : ∀ j : Fin 52, (f4_br52 px.1 j l : S) *
              ((if cj = j then f4_poly5_eval d2 d4 d6 d8 d12 qv else 0) + f4_vec5_eval d2 d4 d6 d8 d12 pvs j) =
              (if cj = j then (f4_br52 px.1 j l : S) * f4_poly5_eval d2 d4 d6 d8 d12 qv else 0) +
              (f4_br52 px.1 j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 pvs j := fun j => by split_ifs <;> ring
          simp_rw [hadd]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ cj, if_pos (Finset.mem_univ cj)]
        rw [hsp]; ring
  dsimp only [f4_ad5_step]
  have hout : ∀ Xs : f4_Vec5,
      f4_vec5_eval d2 d4 d6 d8 d12
        (Xs.foldr (fun px acc1 =>
          V.foldr (fun pv acc2 =>
            let cs := f4_br_col px.1 pv.1
            if cs.isEmpty then acc2
            else
              let prod := f4_poly5_mul px.2 pv.2
              cs.foldr (fun c acc3 => f4_vec5_ins c.1 c.2 prod acc3) acc2) acc1) []) l =
      ∑ m : Fin 52, f4_vec5_eval d2 d4 d6 d8 d12 Xs m *
        (∑ j : Fin 52, (f4_br52 m j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 V j) := by
    intro Xs; induction Xs with
    | nil => simp [f4_vec5_eval]
    | cons px pxs ihx =>
        rcases px with ⟨cm, qx⟩
        dsimp only [List.foldr_cons]; rw [hinner (cm, qx), ihx]
        have hsp : (∑ m : Fin 52, f4_vec5_eval d2 d4 d6 d8 d12 ((cm, qx) :: pxs) m *
            (∑ j : Fin 52, (f4_br52 m j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 V j)) =
            f4_poly5_eval d2 d4 d6 d8 d12 qx *
              (∑ j : Fin 52, (f4_br52 cm j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 V j) +
            ∑ m : Fin 52, f4_vec5_eval d2 d4 d6 d8 d12 pxs m *
              (∑ j : Fin 52, (f4_br52 m j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 V j) := by
          dsimp only [f4_vec5_eval]
          have hadd : ∀ m : Fin 52,
              ((if cm = m then f4_poly5_eval d2 d4 d6 d8 d12 qx else 0) + f4_vec5_eval d2 d4 d6 d8 d12 pxs m) *
                (∑ j : Fin 52, (f4_br52 m j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 V j) =
              (if cm = m then f4_poly5_eval d2 d4 d6 d8 d12 qx *
                (∑ j : Fin 52, (f4_br52 m j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 V j) else 0) +
              f4_vec5_eval d2 d4 d6 d8 d12 pxs m *
                (∑ j : Fin 52, (f4_br52 m j l : S) * f4_vec5_eval d2 d4 d6 d8 d12 V j) :=
            fun m => by split_ifs <;> ring
          simp_rw [hadd]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ cm, if_pos (Finset.mem_univ cm)]
        rw [hsp]
  rw [hout X]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

 

def f4_ad5_iter : ℕ → f4_Vec5 → f4_Vec5
  | 0, V => V
  | n + 1, V => f4_ad5_step f4_X5_vec (f4_ad5_iter n V)

def f4_e27_vec5 : f4_Vec5 := [((27 : Fin 52), [((0, 0, 0, 0, 0), 1)])]

def f4_vec5_get : f4_Vec5 → Fin 52 → f4_Poly5
  | [], _ => []
  | (i, p) :: rest, r =>
      if i = r then f4_poly5_add_sc 1 p (f4_vec5_get rest r)
      else f4_vec5_get rest r

theorem f4_vec5_get_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) :
    ∀ (V : f4_Vec5) (r : Fin 52),
      f4_poly5_eval d2 d4 d6 d8 d12 (f4_vec5_get V r) = f4_vec5_eval d2 d4 d6 d8 d12 V r
  | [], _ => rfl
  | (i, p) :: rest, r => by
      dsimp only [f4_vec5_get, f4_vec5_eval]
      by_cases hir : i = r
      · rw [if_pos hir, if_pos hir, f4_poly5_add_sc_eval h3, f4_vec5_get_eval h3 d2 d4 d6 d8 d12 rest r]
        push_cast; ring
      · rw [if_neg hir, if_neg hir, zero_add, f4_vec5_get_eval h3 d2 d4 d6 d8 d12 rest r]

def f4_vec5_eqb (A B : f4_Vec5) : Bool :=
  (List.finRange 52).all (fun r =>
    (f4_poly5_add_sc (-1) (f4_vec5_get B r) (f4_vec5_get A r)).isEmpty)

theorem f4_vec5_eqb_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) {A B : f4_Vec5} (heq : f4_vec5_eqb A B = true) (r : Fin 52) :
    f4_vec5_eval d2 d4 d6 d8 d12 A r = f4_vec5_eval d2 d4 d6 d8 d12 B r := by
  dsimp only [f4_vec5_eqb] at heq; rw [List.all_eq_true] at heq
  have hr := heq r (List.mem_finRange r); rw [List.isEmpty_iff] at hr
  have h0 : f4_poly5_eval d2 d4 d6 d8 d12
      (f4_poly5_add_sc (-1) (f4_vec5_get B r) (f4_vec5_get A r)) = 0 := by rw [hr]; rfl
  rw [f4_poly5_add_sc_eval h3, f4_vec5_get_eval h3, f4_vec5_get_eval h3] at h0
  push_cast at h0; linear_combination h0

theorem f4_ad5_iter_step_from {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) :
    ∀ (m n : ℕ) (V : f4_Vec5),
      (∀ r : Fin 52, f4_vec5_eval d2 d4 d6 d8 d12 V r =
        ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ n) r (27 : Fin 52)) →
      ∀ r : Fin 52, f4_vec5_eval d2 d4 d6 d8 d12 (f4_ad5_iter m V) r =
        ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ (n + m)) r (27 : Fin 52)
  | 0, n, V, hV, r => by rw [Nat.add_zero]; exact hV r
  | m + 1, n, V, hV, r => by
      dsimp only [f4_ad5_iter]
      rw [f4_ad5_step_eval h3, ← Nat.add_assoc, pow_succ', Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro j _
      rw [f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 m n V hV j]
      congr 1; dsimp only [f4_ad52, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro x _
      rw [f4_X5_vec_eval h3]

def f4_poly5_kill0 : f4_Poly5 → f4_Poly5
  | [] => []
  | (m, c) :: rest => if m.1 = 0 then (m, c) :: f4_poly5_kill0 rest else f4_poly5_kill0 rest

def f4_poly5_kill1 : f4_Poly5 → f4_Poly5
  | [] => []
  | (m, c) :: rest => if m.2.1 = 0 then (m, c) :: f4_poly5_kill1 rest else f4_poly5_kill1 rest

def f4_poly5_kill3 : f4_Poly5 → f4_Poly5
  | [] => []
  | (m, c) :: rest => if m.2.2.2.1 = 0 then (m, c) :: f4_poly5_kill3 rest else f4_poly5_kill3 rest

theorem f4_poly5_kill0_eval {S : Type*} [CommRing S] (d4 d6 d8 d12 : S) :
    ∀ p : f4_Poly5, f4_poly5_eval (0 : S) d4 d6 d8 d12 (f4_poly5_kill0 p) = f4_poly5_eval (0 : S) d4 d6 d8 d12 p
  | [] => rfl
  | (m, c) :: rest => by
      dsimp only [f4_poly5_kill0]
      by_cases h0 : m.1 = 0
      · rw [if_pos h0]; dsimp only [f4_poly5_eval]; rw [f4_poly5_kill0_eval d4 d6 d8 d12 rest]
      · rw [if_neg h0, f4_poly5_kill0_eval d4 d6 d8 d12 rest]
        dsimp only [f4_poly5_eval, f4_mon5_eval]; rw [zero_pow h0]; ring

theorem f4_poly5_kill1_eval {S : Type*} [CommRing S] (d2 d6 d8 d12 : S) :
    ∀ p : f4_Poly5, f4_poly5_eval d2 (0 : S) d6 d8 d12 (f4_poly5_kill1 p) = f4_poly5_eval d2 (0 : S) d6 d8 d12 p
  | [] => rfl
  | (m, c) :: rest => by
      dsimp only [f4_poly5_kill1]
      by_cases h0 : m.2.1 = 0
      · rw [if_pos h0]; dsimp only [f4_poly5_eval]; rw [f4_poly5_kill1_eval d2 d6 d8 d12 rest]
      · rw [if_neg h0, f4_poly5_kill1_eval d2 d6 d8 d12 rest]
        dsimp only [f4_poly5_eval, f4_mon5_eval]; rw [zero_pow h0]; ring

theorem f4_poly5_kill3_eval {S : Type*} [CommRing S] (d2 d4 d6 d12 : S) :
    ∀ p : f4_Poly5, f4_poly5_eval d2 d4 d6 (0 : S) d12 (f4_poly5_kill3 p) = f4_poly5_eval d2 d4 d6 (0 : S) d12 p
  | [] => rfl
  | (m, c) :: rest => by
      dsimp only [f4_poly5_kill3]
      by_cases h0 : m.2.2.2.1 = 0
      · rw [if_pos h0]; dsimp only [f4_poly5_eval]; rw [f4_poly5_kill3_eval d2 d4 d6 d12 rest]
      · rw [if_neg h0, f4_poly5_kill3_eval d2 d4 d6 d12 rest]
        dsimp only [f4_poly5_eval, f4_mon5_eval]; rw [zero_pow h0]; ring

def f4_v8_lit : f4_Vec5 := [((22 : Fin 52), [((0, 1, 0, 0, 0), 2)]), ((25 : Fin 52), [((0, 0, 1, 0, 0), 1), ((3, 0, 0, 0, 0), 1)]), ((23 : Fin 52), [((0, 1, 0, 0, 0), 2), ((2, 0, 0, 0, 0), 1)]), ((27 : Fin 52), [((1, 0, 1, 0, 0), 2), ((0, 0, 0, 1, 0), 2)]), ((18 : Fin 52), [((1, 0, 0, 0, 0), 1)]), ((17 : Fin 52), [((1, 0, 0, 0, 0), 2)])]
def f4_v14_lit : f4_Vec5 := [((11 : Fin 52), [((3, 0, 0, 0, 0), 1)]), ((19 : Fin 52), [((4, 0, 0, 0, 0), 1), ((2, 1, 0, 0, 0), 1), ((0, 2, 0, 0, 0), 1)]), ((22 : Fin 52), [((2, 0, 1, 0, 0), 1), ((3, 1, 0, 0, 0), 1), ((1, 0, 0, 1, 0), 1)]), ((23 : Fin 52), [((0, 1, 1, 0, 0), 2), ((3, 1, 0, 0, 0), 2), ((1, 0, 0, 1, 0), 2), ((2, 0, 1, 0, 0), 1), ((5, 0, 0, 0, 0), 1)]), ((12 : Fin 52), [((1, 1, 0, 0, 0), 1), ((3, 0, 0, 0, 0), 2)]), ((25 : Fin 52), [((1, 1, 1, 0, 0), 1), ((0, 3, 0, 0, 0), 1), ((0, 0, 2, 0, 0), 1), ((3, 0, 1, 0, 0), 1), ((6, 0, 0, 0, 0), 1)]), ((18 : Fin 52), [((1, 0, 1, 0, 0), 1), ((4, 0, 0, 0, 0), 1), ((0, 2, 0, 0, 0), 1), ((0, 0, 0, 1, 0), 2)]), ((27 : Fin 52), [((2, 1, 1, 0, 0), 2), ((1, 0, 2, 0, 0), 2), ((4, 0, 1, 0, 0), 2), ((1, 1, 0, 1, 0), 2), ((0, 0, 1, 1, 0), 2), ((3, 0, 0, 1, 0), 2)]), ((5 : Fin 52), [((2, 0, 0, 0, 0), 1)]), ((13 : Fin 52), [((1, 1, 0, 0, 0), 1), ((3, 0, 0, 0, 0), 2)]), ((4 : Fin 52), [((2, 0, 0, 0, 0), 2), ((0, 1, 0, 0, 0), 2)]), ((30 : Fin 52), [((1, 0, 0, 0, 0), 1)]), ((7 : Fin 52), [((2, 0, 0, 0, 0), 2), ((0, 1, 0, 0, 0), 1)]), ((17 : Fin 52), [((1, 0, 1, 0, 0), 1), ((2, 1, 0, 0, 0), 1), ((4, 0, 0, 0, 0), 2), ((0, 2, 0, 0, 0), 1), ((0, 0, 0, 1, 0), 2)])]
def f4_v18_lit : f4_Vec5 := [((6 : Fin 52), [((0, 2, 0, 0, 0), 1)]), ((11 : Fin 52), [((5, 0, 0, 0, 0), 2), ((0, 1, 1, 0, 0), 2), ((1, 0, 0, 1, 0), 1), ((3, 1, 0, 0, 0), 2), ((1, 2, 0, 0, 0), 1)]), ((22 : Fin 52), [((4, 0, 1, 0, 0), 2), ((5, 1, 0, 0, 0), 1), ((1, 1, 0, 1, 0), 1), ((1, 3, 0, 0, 0), 1), ((1, 0, 2, 0, 0), 1), ((7, 0, 0, 0, 0), 1), ((0, 2, 1, 0, 0), 1), ((3, 0, 0, 1, 0), 2), ((3, 2, 0, 0, 0), 1), ((0, 0, 1, 1, 0), 2)]), ((19 : Fin 52), [((6, 0, 0, 0, 0), 2), ((2, 0, 0, 1, 0), 2), ((4, 1, 0, 0, 0), 1), ((1, 1, 1, 0, 0), 1), ((0, 1, 0, 1, 0), 2)]), ((12 : Fin 52), [((1, 2, 0, 0, 0), 2), ((5, 0, 0, 0, 0), 1), ((1, 0, 0, 1, 0), 2)]), ((5 : Fin 52), [((1, 0, 1, 0, 0), 2), ((4, 0, 0, 0, 0), 2)]), ((23 : Fin 52), [((3, 2, 0, 0, 0), 1), ((1, 3, 0, 0, 0), 2), ((0, 2, 1, 0, 0), 1), ((4, 0, 1, 0, 0), 2), ((1, 1, 0, 1, 0), 1), ((1, 0, 2, 0, 0), 1), ((0, 0, 1, 1, 0), 1), ((7, 0, 0, 0, 0), 1)]), ((25 : Fin 52), [((3, 1, 1, 0, 0), 1), ((4, 2, 0, 0, 0), 1), ((0, 4, 0, 0, 0), 1), ((6, 1, 0, 0, 0), 1), ((2, 0, 2, 0, 0), 1), ((4, 0, 0, 1, 0), 1), ((2, 0, 0, 0, 1), 2), ((2, 1, 0, 1, 0), 1), ((2, 3, 0, 0, 0), 1), ((8, 0, 0, 0, 0), 1), ((0, 2, 0, 1, 0), 2), ((0, 0, 0, 2, 0), 1)]), ((27 : Fin 52), [((3, 0, 2, 0, 0), 2), ((2, 2, 1, 0, 0), 1), ((2, 0, 1, 1, 0), 2), ((0, 3, 1, 0, 0), 2), ((0, 1, 1, 1, 0), 2), ((1, 0, 0, 2, 0), 2), ((3, 1, 0, 1, 0), 1), ((1, 2, 0, 1, 0), 2), ((3, 0, 0, 0, 1), 1), ((1, 1, 0, 0, 1), 2)]), ((18 : Fin 52), [((1, 1, 1, 0, 0), 1), ((2, 0, 0, 1, 0), 2), ((4, 1, 0, 0, 0), 2), ((0, 0, 2, 0, 0), 1), ((6, 0, 0, 0, 0), 1), ((3, 0, 1, 0, 0), 2), ((2, 2, 0, 0, 0), 1)]), ((35 : Fin 52), [((2, 0, 0, 0, 0), 1)]), ((28 : Fin 52), [((1, 1, 0, 0, 0), 2)]), ((13 : Fin 52), [((2, 0, 1, 0, 0), 1), ((3, 1, 0, 0, 0), 1), ((1, 2, 0, 0, 0), 1), ((5, 0, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 2)]), ((36 : Fin 52), [((2, 0, 0, 0, 0), 2)]), ((4 : Fin 52), [((1, 0, 1, 0, 0), 1), ((4, 0, 0, 0, 0), 1), ((0, 2, 0, 0, 0), 1)]), ((29 : Fin 52), [((1, 1, 0, 0, 0), 1)]), ((30 : Fin 52), [((1, 1, 0, 0, 0), 2)]), ((7 : Fin 52), [((2, 1, 0, 0, 0), 2), ((0, 2, 0, 0, 0), 1)]), ((17 : Fin 52), [((3, 0, 1, 0, 0), 2), ((4, 1, 0, 0, 0), 2), ((0, 1, 0, 1, 0), 1), ((0, 3, 0, 0, 0), 1), ((0, 0, 2, 0, 0), 1), ((6, 0, 0, 0, 0), 1)])]
def f4_v19_lit : f4_Vec5 := [((10 : Fin 52), [((1, 2, 0, 0, 0), 2), ((2, 0, 1, 0, 0), 1), ((5, 0, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 2)]), ((1 : Fin 52), [((2, 1, 0, 0, 0), 1), ((0, 2, 0, 0, 0), 2)]), ((32 : Fin 52), [((3, 0, 0, 0, 0), 1), ((1, 1, 0, 0, 0), 2)]), ((21 : Fin 52), [((2, 1, 1, 0, 0), 1), ((5, 1, 0, 0, 0), 1), ((3, 2, 0, 0, 0), 2), ((0, 2, 1, 0, 0), 2), ((4, 0, 1, 0, 0), 1), ((1, 1, 0, 1, 0), 2), ((1, 0, 2, 0, 0), 2), ((7, 0, 0, 0, 0), 2)]), ((26 : Fin 52), [((5, 2, 0, 0, 0), 2), ((1, 4, 0, 0, 0), 2), ((7, 1, 0, 0, 0), 2), ((5, 0, 0, 1, 0), 2), ((3, 3, 0, 0, 0), 2), ((9, 0, 0, 0, 0), 1), ((1, 1, 2, 0, 0), 1), ((3, 1, 0, 1, 0), 2), ((1, 2, 0, 1, 0), 1), ((2, 2, 1, 0, 0), 1), ((2, 0, 1, 1, 0), 2), ((0, 1, 1, 1, 0), 2), ((1, 0, 0, 2, 0), 2), ((1, 1, 0, 0, 1), 2)]), ((9 : Fin 52), [((1, 2, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 2)]), ((16 : Fin 52), [((0, 3, 0, 0, 0), 1), ((0, 0, 2, 0, 0), 1), ((3, 0, 1, 0, 0), 2), ((2, 0, 0, 1, 0), 2), ((0, 1, 0, 1, 0), 2)]), ((14 : Fin 52), [((1, 1, 1, 0, 0), 1), ((0, 3, 0, 0, 0), 1), ((3, 0, 1, 0, 0), 2), ((0, 1, 0, 1, 0), 2), ((0, 0, 2, 0, 0), 1), ((6, 0, 0, 0, 0), 1), ((2, 0, 0, 1, 0), 1), ((4, 1, 0, 0, 0), 1), ((2, 2, 0, 0, 0), 2)]), ((2 : Fin 52), [((2, 1, 0, 0, 0), 2), ((1, 0, 1, 0, 0), 2), ((4, 0, 0, 0, 0), 2)]), ((15 : Fin 52), [((2, 0, 0, 1, 0), 2), ((4, 1, 0, 0, 0), 1), ((0, 0, 2, 0, 0), 2), ((6, 0, 0, 0, 0), 2), ((3, 0, 1, 0, 0), 1), ((2, 2, 0, 0, 0), 2)]), ((20 : Fin 52), [((4, 0, 1, 0, 0), 1), ((5, 1, 0, 0, 0), 1), ((1, 1, 0, 1, 0), 1), ((1, 3, 0, 0, 0), 1), ((7, 0, 0, 0, 0), 1), ((3, 0, 0, 1, 0), 2), ((3, 2, 0, 0, 0), 1), ((0, 0, 1, 1, 0), 2)]), ((24 : Fin 52), [((5, 0, 1, 0, 0), 1), ((0, 1, 2, 0, 0), 1), ((1, 2, 1, 0, 0), 2), ((0, 2, 0, 1, 0), 2), ((4, 2, 0, 0, 0), 2), ((0, 4, 0, 0, 0), 2), ((6, 1, 0, 0, 0), 2), ((2, 0, 2, 0, 0), 2), ((2, 0, 0, 0, 1), 1), ((2, 1, 0, 1, 0), 2), ((2, 3, 0, 0, 0), 2), ((8, 0, 0, 0, 0), 2), ((0, 0, 0, 2, 0), 2)]), ((3 : Fin 52), [((1, 0, 1, 0, 0), 1), ((4, 0, 0, 0, 0), 1), ((0, 2, 0, 0, 0), 1)]), ((8 : Fin 52), [((5, 0, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 1), ((1, 0, 0, 1, 0), 2), ((3, 1, 0, 0, 0), 1), ((1, 2, 0, 0, 0), 2)]), ((0 : Fin 52), [((2, 1, 0, 0, 0), 1), ((0, 2, 0, 0, 0), 2)]), ((34 : Fin 52), [((1, 1, 0, 0, 0), 2)]), ((40 : Fin 52), [((2, 0, 0, 0, 0), 2)]), ((39 : Fin 52), [((2, 0, 0, 0, 0), 1)])]
def f4_v20_lit : f4_Vec5 := [((31 : Fin 52), [((0, 2, 0, 0, 0), 2)]), ((11 : Fin 52), [((6, 0, 0, 0, 0), 2), ((1, 1, 1, 0, 0), 1), ((0, 3, 0, 0, 0), 2), ((0, 1, 0, 1, 0), 1)]), ((22 : Fin 52), [((5, 0, 1, 0, 0), 2), ((4, 0, 0, 1, 0), 2), ((1, 0, 1, 1, 0), 2), ((0, 1, 2, 0, 0), 1), ((1, 2, 1, 0, 0), 2), ((0, 2, 0, 1, 0), 2), ((0, 4, 0, 0, 0), 2), ((2, 0, 2, 0, 0), 2), ((0, 0, 0, 2, 0), 2)]), ((19 : Fin 52), [((2, 1, 1, 0, 0), 2), ((5, 1, 0, 0, 0), 2), ((0, 2, 1, 0, 0), 1), ((3, 2, 0, 0, 0), 2), ((7, 0, 0, 0, 0), 2)]), ((12 : Fin 52), [((0, 3, 0, 0, 0), 1), ((1, 1, 1, 0, 0), 2), ((4, 1, 0, 0, 0), 2), ((6, 0, 0, 0, 0), 1), ((2, 2, 0, 0, 0), 2), ((2, 0, 0, 1, 0), 1)]), ((25 : Fin 52), [((4, 1, 1, 0, 0), 2), ((0, 1, 1, 1, 0), 1), ((1, 1, 2, 0, 0), 2), ((0, 3, 1, 0, 0), 1), ((3, 0, 2, 0, 0), 2), ((0, 0, 3, 0, 0), 1), ((6, 0, 1, 0, 0), 1), ((1, 0, 0, 2, 0), 1), ((1, 1, 0, 0, 1), 1), ((9, 0, 0, 0, 0), 1), ((3, 1, 0, 1, 0), 2), ((1, 2, 0, 1, 0), 1)]), ((23 : Fin 52), [((6, 1, 0, 0, 0), 2), ((3, 1, 1, 0, 0), 2), ((2, 3, 0, 0, 0), 2), ((1, 2, 1, 0, 0), 2), ((1, 0, 1, 1, 0), 1), ((4, 0, 0, 1, 0), 1), ((5, 0, 1, 0, 0), 2), ((0, 1, 2, 0, 0), 2), ((0, 4, 0, 0, 0), 1), ((2, 0, 2, 0, 0), 1), ((2, 1, 0, 1, 0), 1), ((8, 0, 0, 0, 0), 1), ((0, 0, 0, 2, 0), 1)]), ((5 : Fin 52), [((2, 0, 1, 0, 0), 2), ((5, 0, 0, 0, 0), 2), ((1, 0, 0, 1, 0), 1), ((3, 1, 0, 0, 0), 2)]), ((4 : Fin 52), [((2, 0, 1, 0, 0), 1), ((5, 0, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 1), ((1, 0, 0, 1, 0), 2), ((3, 1, 0, 0, 0), 1), ((1, 2, 0, 0, 0), 2)]), ((18 : Fin 52), [((1, 0, 2, 0, 0), 1), ((4, 0, 1, 0, 0), 2), ((1, 1, 0, 1, 0), 1), ((1, 3, 0, 0, 0), 2), ((7, 0, 0, 0, 0), 1), ((3, 0, 0, 1, 0), 1), ((3, 2, 0, 0, 0), 1), ((0, 0, 1, 1, 0), 1), ((0, 2, 1, 0, 0), 2)]), ((27 : Fin 52), [((2, 1, 2, 0, 0), 1), ((5, 1, 1, 0, 0), 1), ((3, 2, 1, 0, 0), 2), ((0, 2, 2, 0, 0), 2), ((4, 0, 2, 0, 0), 1), ((1, 1, 1, 1, 0), 2), ((1, 0, 3, 0, 0), 2), ((7, 0, 1, 0, 0), 2), ((2, 0, 0, 2, 0), 2), ((4, 1, 0, 1, 0), 1), ((0, 0, 2, 1, 0), 2), ((6, 0, 0, 1, 0), 2), ((3, 0, 1, 1, 0), 1), ((2, 2, 0, 1, 0), 2), ((2, 1, 0, 0, 1), 2), ((0, 2, 0, 0, 1), 1)]), ((13 : Fin 52), [((1, 1, 1, 0, 0), 2), ((2, 0, 0, 1, 0), 2), ((4, 1, 0, 0, 0), 2), ((6, 0, 0, 0, 0), 1), ((2, 2, 0, 0, 0), 1), ((0, 3, 0, 0, 0), 2), ((3, 0, 1, 0, 0), 1), ((0, 1, 0, 1, 0), 1)]), ((28 : Fin 52), [((0, 2, 0, 0, 0), 1), ((2, 1, 0, 0, 0), 2)]), ((37 : Fin 52), [((1, 1, 0, 0, 0), 2)]), ((43 : Fin 52), [((2, 0, 0, 0, 0), 1)]), ((30 : Fin 52), [((0, 2, 0, 0, 0), 2), ((1, 0, 1, 0, 0), 2), ((4, 0, 0, 0, 0), 2)]), ((35 : Fin 52), [((3, 0, 0, 0, 0), 1), ((1, 1, 0, 0, 0), 2)]), ((7 : Fin 52), [((1, 2, 0, 0, 0), 2), ((2, 0, 1, 0, 0), 1), ((5, 0, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 2)]), ((17 : Fin 52), [((4, 0, 1, 0, 0), 2), ((5, 1, 0, 0, 0), 2), ((1, 1, 0, 1, 0), 2), ((1, 3, 0, 0, 0), 2), ((7, 0, 0, 0, 0), 2), ((3, 0, 0, 1, 0), 1), ((3, 2, 0, 0, 0), 2), ((0, 0, 1, 1, 0), 1)])]
def f4_v21_lit : f4_Vec5 := [((10 : Fin 52), [((3, 0, 1, 0, 0), 2), ((6, 0, 0, 0, 0), 2), ((1, 1, 1, 0, 0), 1), ((2, 0, 0, 1, 0), 2), ((4, 1, 0, 0, 0), 2), ((0, 3, 0, 0, 0), 2), ((0, 1, 0, 1, 0), 1)]), ((32 : Fin 52), [((4, 0, 0, 0, 0), 1), ((0, 2, 0, 0, 0), 2)]), ((1 : Fin 52), [((1, 2, 0, 0, 0), 2), ((2, 0, 1, 0, 0), 2), ((5, 0, 0, 0, 0), 2)]), ((40 : Fin 52), [((3, 0, 0, 0, 0), 2), ((1, 1, 0, 0, 0), 1)]), ((21 : Fin 52), [((2, 0, 2, 0, 0), 1), ((4, 0, 0, 1, 0), 1), ((4, 2, 0, 0, 0), 1), ((1, 0, 1, 1, 0), 1), ((0, 2, 0, 1, 0), 1), ((6, 1, 0, 0, 0), 1), ((3, 1, 1, 0, 0), 1), ((1, 2, 1, 0, 0), 1), ((5, 0, 1, 0, 0), 1)]), ((9 : Fin 52), [((2, 0, 0, 1, 0), 2), ((0, 1, 0, 1, 0), 1), ((1, 1, 1, 0, 0), 1), ((0, 3, 0, 0, 0), 1)]), ((26 : Fin 52), [((5, 1, 1, 0, 0), 2), ((2, 1, 2, 0, 0), 2), ((10, 0, 0, 0, 0), 1), ((4, 1, 0, 1, 0), 2), ((0, 5, 0, 0, 0), 2), ((0, 1, 0, 2, 0), 1), ((1, 1, 1, 1, 0), 1), ((0, 2, 0, 0, 1), 2), ((3, 2, 1, 0, 0), 2), ((0, 0, 2, 1, 0), 2), ((3, 0, 1, 1, 0), 1)]), ((16 : Fin 52), [((1, 3, 0, 0, 0), 1), ((2, 1, 1, 0, 0), 1), ((3, 0, 0, 1, 0), 2), ((1, 0, 2, 0, 0), 1), ((4, 0, 1, 0, 0), 2), ((0, 0, 1, 1, 0), 1), ((0, 2, 1, 0, 0), 1)]), ((34 : Fin 52), [((2, 1, 0, 0, 0), 2), ((1, 0, 1, 0, 0), 2), ((4, 0, 0, 0, 0), 2)]), ((14 : Fin 52), [((2, 1, 1, 0, 0), 2), ((4, 0, 1, 0, 0), 2), ((3, 0, 0, 1, 0), 1), ((0, 0, 1, 1, 0), 1), ((1, 0, 2, 0, 0), 2), ((1, 1, 0, 1, 0), 2), ((3, 2, 0, 0, 0), 2), ((0, 2, 1, 0, 0), 1)]), ((8 : Fin 52), [((2, 0, 0, 1, 0), 1), ((6, 0, 0, 0, 0), 1), ((0, 3, 0, 0, 0), 1), ((0, 1, 0, 1, 0), 2)]), ((20 : Fin 52), [((2, 0, 2, 0, 0), 1), ((5, 0, 1, 0, 0), 1), ((3, 1, 1, 0, 0), 2), ((2, 0, 0, 0, 1), 2), ((4, 0, 0, 1, 0), 2), ((0, 2, 0, 1, 0), 2), ((0, 4, 0, 0, 0), 2), ((0, 0, 0, 2, 0), 2)]), ((24 : Fin 52), [((2, 0, 1, 1, 0), 1), ((5, 0, 0, 1, 0), 1), ((1, 0, 0, 2, 0), 1), ((3, 1, 0, 1, 0), 2), ((1, 2, 0, 1, 0), 1), ((4, 1, 1, 0, 0), 1), ((0, 1, 1, 1, 0), 2), ((3, 0, 2, 0, 0), 1), ((0, 0, 3, 0, 0), 2), ((9, 0, 0, 0, 0), 2)]), ((45 : Fin 52), [((2, 0, 0, 0, 0), 1)]), ((39 : Fin 52), [((1, 1, 0, 0, 0), 1), ((3, 0, 0, 0, 0), 1)]), ((3 : Fin 52), [((2, 0, 1, 0, 0), 1), ((5, 0, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 1), ((1, 0, 0, 1, 0), 2), ((3, 1, 0, 0, 0), 1), ((1, 2, 0, 0, 0), 2)]), ((38 : Fin 52), [((3, 0, 0, 0, 0), 1), ((1, 1, 0, 0, 0), 2)]), ((33 : Fin 52), [((0, 2, 0, 0, 0), 2), ((1, 0, 1, 0, 0), 2), ((4, 0, 0, 0, 0), 2)]), ((15 : Fin 52), [((1, 0, 2, 0, 0), 2), ((4, 0, 1, 0, 0), 1), ((1, 1, 0, 1, 0), 2), ((1, 3, 0, 0, 0), 1), ((7, 0, 0, 0, 0), 2), ((3, 0, 0, 1, 0), 2), ((3, 2, 0, 0, 0), 2), ((0, 0, 1, 1, 0), 2), ((0, 2, 1, 0, 0), 1)]), ((2 : Fin 52), [((2, 0, 1, 0, 0), 2), ((5, 0, 0, 0, 0), 2), ((1, 0, 0, 1, 0), 1), ((3, 1, 0, 0, 0), 2)]), ((0 : Fin 52), [((1, 2, 0, 0, 0), 1), ((2, 0, 1, 0, 0), 2), ((5, 0, 0, 0, 0), 2), ((0, 1, 1, 0, 0), 1)])]
def f4_v22_lit : f4_Vec5 := [((6 : Fin 52), [((1, 1, 1, 0, 0), 1), ((2, 0, 0, 1, 0), 2), ((4, 1, 0, 0, 0), 2), ((0, 3, 0, 0, 0), 2)]), ((29 : Fin 52), [((2, 0, 1, 0, 0), 1), ((5, 0, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 1)]), ((42 : Fin 52), [((1, 1, 0, 0, 0), 1)]), ((22 : Fin 52), [((3, 0, 2, 0, 0), 2), ((6, 0, 1, 0, 0), 1), ((3, 0, 0, 0, 1), 1), ((1, 4, 0, 0, 0), 2), ((1, 1, 0, 0, 1), 1), ((2, 0, 1, 1, 0), 1), ((3, 1, 0, 1, 0), 2), ((0, 1, 1, 1, 0), 2), ((0, 0, 3, 0, 0), 2), ((9, 0, 0, 0, 0), 2)]), ((11 : Fin 52), [((1, 3, 0, 0, 0), 1), ((2, 1, 1, 0, 0), 1), ((1, 0, 2, 0, 0), 2), ((3, 2, 0, 0, 0), 2), ((0, 2, 1, 0, 0), 1), ((1, 1, 0, 1, 0), 1), ((3, 0, 0, 1, 0), 1)]), ((31 : Fin 52), [((3, 1, 0, 0, 0), 2), ((1, 2, 0, 0, 0), 2), ((0, 1, 1, 0, 0), 2)]), ((19 : Fin 52), [((2, 3, 0, 0, 0), 1), ((2, 0, 2, 0, 0), 2), ((1, 0, 1, 1, 0), 2), ((2, 1, 0, 1, 0), 2), ((0, 4, 0, 0, 0), 2), ((4, 0, 0, 1, 0), 1), ((0, 2, 0, 1, 0), 1), ((3, 1, 1, 0, 0), 1)]), ((12 : Fin 52), [((1, 3, 0, 0, 0), 1), ((2, 1, 1, 0, 0), 1), ((1, 0, 2, 0, 0), 1), ((3, 0, 0, 1, 0), 1)]), ((23 : Fin 52), [((1, 1, 2, 0, 0), 2), ((4, 1, 1, 0, 0), 1), ((1, 2, 0, 1, 0), 1), ((1, 4, 0, 0, 0), 2), ((7, 1, 0, 0, 0), 1), ((3, 3, 0, 0, 0), 1), ((0, 1, 1, 1, 0), 2), ((1, 0, 0, 2, 0), 1), ((1, 1, 0, 0, 1), 1), ((3, 0, 0, 0, 1), 1), ((2, 0, 1, 1, 0), 2), ((3, 0, 2, 0, 0), 2), ((0, 0, 3, 0, 0), 1), ((9, 0, 0, 0, 0), 1)]), ((5 : Fin 52), [((4, 1, 0, 0, 0), 2), ((3, 0, 1, 0, 0), 2), ((2, 0, 0, 1, 0), 2), ((6, 0, 0, 0, 0), 2)]), ((28 : Fin 52), [((1, 2, 0, 0, 0), 1), ((0, 1, 1, 0, 0), 1), ((3, 1, 0, 0, 0), 1)]), ((25 : Fin 52), [((2, 1, 0, 0, 1), 1), ((4, 1, 0, 1, 0), 1), ((0, 5, 0, 0, 0), 1), ((0, 1, 0, 2, 0), 2), ((4, 0, 2, 0, 0), 2), ((3, 0, 1, 1, 0), 2), ((1, 0, 3, 0, 0), 2), ((0, 2, 2, 0, 0), 1), ((2, 0, 0, 2, 0), 1), ((6, 0, 0, 1, 0), 1), ((1, 0, 1, 0, 1), 2), ((4, 0, 0, 0, 1), 2), ((2, 1, 2, 0, 0), 2), ((10, 0, 0, 0, 0), 1), ((0, 2, 0, 0, 1), 2)]), ((18 : Fin 52), [((2, 0, 2, 0, 0), 2), ((5, 0, 1, 0, 0), 2), ((0, 1, 2, 0, 0), 1), ((2, 0, 0, 0, 1), 2), ((0, 4, 0, 0, 0), 1), ((0, 0, 0, 2, 0), 1), ((4, 0, 0, 1, 0), 1), ((4, 2, 0, 0, 0), 1), ((1, 0, 1, 1, 0), 1), ((0, 2, 0, 1, 0), 1), ((6, 1, 0, 0, 0), 1), ((3, 1, 1, 0, 0), 1)]), ((7 : Fin 52), [((3, 0, 1, 0, 0), 1), ((1, 1, 1, 0, 0), 2), ((6, 0, 0, 0, 0), 2), ((2, 0, 0, 1, 0), 2), ((4, 1, 0, 0, 0), 2), ((0, 3, 0, 0, 0), 2), ((0, 1, 0, 1, 0), 1)]), ((30 : Fin 52), [((2, 0, 1, 0, 0), 2), ((0, 1, 1, 0, 0), 2), ((1, 0, 0, 1, 0), 1), ((3, 1, 0, 0, 0), 2), ((5, 0, 0, 0, 0), 1)]), ((27 : Fin 52), [((2, 0, 3, 0, 0), 1), ((4, 0, 1, 1, 0), 2), ((4, 2, 1, 0, 0), 1), ((0, 2, 1, 1, 0), 2), ((6, 1, 1, 0, 0), 1), ((3, 1, 2, 0, 0), 1), ((1, 2, 2, 0, 0), 1), ((5, 0, 2, 0, 0), 1), ((1, 1, 0, 2, 0), 2), ((1, 3, 0, 1, 0), 1), ((7, 0, 0, 1, 0), 2), ((3, 0, 0, 2, 0), 2), ((3, 2, 0, 1, 0), 2), ((0, 0, 1, 2, 0), 2), ((1, 2, 0, 0, 1), 2), ((2, 0, 1, 0, 1), 1), ((5, 0, 0, 0, 1), 1), ((0, 1, 1, 0, 1), 2)]), ((4 : Fin 52), [((3, 0, 1, 0, 0), 1), ((1, 1, 1, 0, 0), 2), ((2, 0, 0, 1, 0), 1), ((6, 0, 0, 0, 0), 1), ((0, 3, 0, 0, 0), 1), ((0, 1, 0, 1, 0), 2)]), ((13 : Fin 52), [((1, 3, 0, 0, 0), 1), ((7, 0, 0, 0, 0), 1), ((3, 2, 0, 0, 0), 1), ((2, 1, 1, 0, 0), 2), ((4, 0, 1, 0, 0), 1)]), ((35 : Fin 52), [((0, 2, 0, 0, 0), 1), ((1, 0, 1, 0, 0), 2)]), ((41 : Fin 52), [((3, 0, 0, 0, 0), 2), ((1, 1, 0, 0, 0), 1)]), ((46 : Fin 52), [((2, 0, 0, 0, 0), 2)]), ((36 : Fin 52), [((0, 2, 0, 0, 0), 1), ((1, 0, 1, 0, 0), 1), ((4, 0, 0, 0, 0), 1)]), ((47 : Fin 52), [((2, 0, 0, 0, 0), 1)]), ((37 : Fin 52), [((2, 1, 0, 0, 0), 2), ((1, 0, 1, 0, 0), 1), ((4, 0, 0, 0, 0), 1), ((0, 2, 0, 0, 0), 2)]), ((43 : Fin 52), [((3, 0, 0, 0, 0), 1), ((1, 1, 0, 0, 0), 2)]), ((17 : Fin 52), [((2, 0, 2, 0, 0), 2), ((5, 0, 1, 0, 0), 2), ((3, 1, 1, 0, 0), 1), ((2, 0, 0, 0, 1), 1), ((4, 0, 0, 1, 0), 1), ((0, 2, 0, 1, 0), 1), ((0, 4, 0, 0, 0), 1), ((0, 0, 0, 2, 0), 1)])]

set_option maxRecDepth 20000 in
theorem f4_v8_ok : f4_vec5_eqb (f4_ad5_iter 8 f4_e27_vec5) f4_v8_lit = true := by decide
set_option maxRecDepth 20000 in
theorem f4_v14_ok : f4_vec5_eqb (f4_ad5_iter 6 f4_v8_lit) f4_v14_lit = true := by decide
set_option maxRecDepth 20000 in
theorem f4_v18_ok : f4_vec5_eqb (f4_ad5_iter 4 f4_v14_lit) f4_v18_lit = true := by decide
set_option maxRecDepth 20000 in
theorem f4_v19_ok : f4_vec5_eqb (f4_ad5_iter 1 f4_v18_lit) f4_v19_lit = true := by decide
set_option maxRecDepth 20000 in
theorem f4_v20_ok : f4_vec5_eqb (f4_ad5_iter 1 f4_v19_lit) f4_v20_lit = true := by decide
set_option maxRecDepth 20000 in
theorem f4_v21_ok : f4_vec5_eqb (f4_ad5_iter 1 f4_v20_lit) f4_v21_lit = true := by decide
set_option maxRecDepth 20000 in
theorem f4_v22_ok : f4_vec5_eqb (f4_ad5_iter 1 f4_v21_lit) f4_v22_lit = true := by decide

def f4_v23_vec : f4_Vec5 := f4_ad5_iter 1 f4_v22_lit

theorem f4_v23_vec_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (d2 d4 d6 d8 d12 : S) (r : Fin 52) :
    f4_vec5_eval d2 d4 d6 d8 d12 f4_v23_vec r =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 23) r (27 : Fin 52) := by
  have h0 : ∀ j : Fin 52, f4_vec5_eval d2 d4 d6 d8 d12 f4_e27_vec5 j =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 0) j (27 : Fin 52) := by
    intro j; rw [pow_zero]; dsimp [f4_e27_vec5, f4_vec5_eval, f4_poly5_eval, f4_mon5_eval, Matrix.one_apply]
    by_cases h : (27 : Fin 52) = j
    · subst h; simp
    · have h' : j ≠ (27 : Fin 52) := fun e => h e.symm
      rw [if_neg h, if_neg h']; ring
  have h8 : ∀ j, f4_vec5_eval d2 d4 d6 d8 d12 f4_v8_lit j =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 8) j (27 : Fin 52) := fun j =>
    (f4_vec5_eqb_eval h3 d2 d4 d6 d8 d12 f4_v8_ok j).symm.trans
      (f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 8 0 f4_e27_vec5 h0 j)
  have h14 : ∀ j, f4_vec5_eval d2 d4 d6 d8 d12 f4_v14_lit j =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 14) j (27 : Fin 52) := fun j =>
    (f4_vec5_eqb_eval h3 d2 d4 d6 d8 d12 f4_v14_ok j).symm.trans
      (f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 6 8 f4_v8_lit h8 j)
  have h18 : ∀ j, f4_vec5_eval d2 d4 d6 d8 d12 f4_v18_lit j =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 18) j (27 : Fin 52) := fun j =>
    (f4_vec5_eqb_eval h3 d2 d4 d6 d8 d12 f4_v18_ok j).symm.trans
      (f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 4 14 f4_v14_lit h14 j)
  have h19 : ∀ j, f4_vec5_eval d2 d4 d6 d8 d12 f4_v19_lit j =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 19) j (27 : Fin 52) := fun j =>
    (f4_vec5_eqb_eval h3 d2 d4 d6 d8 d12 f4_v19_ok j).symm.trans
      (f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 1 18 f4_v18_lit h18 j)
  have h20 : ∀ j, f4_vec5_eval d2 d4 d6 d8 d12 f4_v20_lit j =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 20) j (27 : Fin 52) := fun j =>
    (f4_vec5_eqb_eval h3 d2 d4 d6 d8 d12 f4_v20_ok j).symm.trans
      (f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 1 19 f4_v19_lit h19 j)
  have h21 : ∀ j, f4_vec5_eval d2 d4 d6 d8 d12 f4_v21_lit j =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 21) j (27 : Fin 52) := fun j =>
    (f4_vec5_eqb_eval h3 d2 d4 d6 d8 d12 f4_v21_ok j).symm.trans
      (f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 1 20 f4_v20_lit h20 j)
  have h22 : ∀ j, f4_vec5_eval d2 d4 d6 d8 d12 f4_v22_lit j =
      ((f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 22) j (27 : Fin 52) := fun j =>
    (f4_vec5_eqb_eval h3 d2 d4 d6 d8 d12 f4_v22_ok j).symm.trans
      (f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 1 21 f4_v21_lit h21 j)
  exact f4_ad5_iter_step_from h3 d2 d4 d6 d8 d12 1 22 f4_v22_lit h22 r

def f4_ad23_check (V : f4_Vec5) : Bool :=
  let p39 := f4_vec5_get V (39 : Fin 52)
  let p38 := f4_poly5_kill0 (f4_vec5_get V (38 : Fin 52))
  let p14 := f4_poly5_kill1 (f4_poly5_kill0 (f4_vec5_get V (14 : Fin 52)))
  let p20 := f4_poly5_kill3 (f4_poly5_kill1 (f4_poly5_kill0 (f4_vec5_get V (20 : Fin 52))))
  (f4_poly5_add_sc (-1) [((4, 0, 0, 0, 0), 1)] p39).isEmpty &&
  (f4_poly5_add_sc (-1) [((0, 2, 0, 0, 0), 2)] p38).isEmpty &&
  (f4_poly5_add_sc (-1) [((0, 0, 0, 2, 0), 1)] p14).isEmpty &&
  (f4_poly5_add_sc (-1) [((0, 0, 3, 0, 0), 2)] p20).isEmpty

set_option maxRecDepth 20000 in
theorem f4_ad23_e27_ok_true : f4_ad23_check f4_v23_vec = true := by decide

theorem f4_pow_eq_zero {k : Type*} [Field k] {x : k} : ∀ {n : ℕ}, x ^ n = 0 → x = 0
  | 0, h => by simp at h
  | n + 1, h => by rw [pow_succ] at h; exact (mul_eq_zero.mp h).elim f4_pow_eq_zero id

theorem f4_elim_5vars {k : Type*} [Field k] (hk3 : (3 : k) = 0)
    (d2 d4 d6 d8 d12 : k)
    (hnil : (f4_ad52 (f4_X_of_cov (f4_cov5_fun d2 d4 d6 d8 d12))) ^ 23 = 0) :
    d2 = 0 ∧ d4 = 0 ∧ d6 = 0 ∧ d8 = 0 := by
  have hok := f4_ad23_e27_ok_true
  dsimp only [f4_ad23_check] at hok
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  rcases hok with ⟨⟨⟨h39, h38⟩, h14⟩, h20⟩
  have hget0 : ∀ (a2 a4 a6 a8 a12 : k) (r : Fin 52),
      f4_cov5_fun a2 a4 a6 a8 a12 = f4_cov5_fun d2 d4 d6 d8 d12 →
      f4_poly5_eval a2 a4 a6 a8 a12 (f4_vec5_get f4_v23_vec r) = 0 := by
    intro a2 a4 a6 a8 a12 r heq
    rw [f4_vec5_get_eval hk3, f4_v23_vec_eval hk3, heq, hnil]; rfl
  have hd2 : d2 = 0 := by
    have e39 : f4_poly5_eval d2 d4 d6 d8 d12
        (f4_poly5_add_sc (-1) [((4, 0, 0, 0, 0), 1)] (f4_vec5_get f4_v23_vec (39 : Fin 52))) = 0 := by
      rw [h39]; rfl
    rw [f4_poly5_add_sc_eval hk3, hget0 d2 d4 d6 d8 d12 (39 : Fin 52) rfl] at e39
    dsimp [f4_poly5_eval, f4_mon5_eval] at e39; push_cast at e39
    have hd24 : d2 ^ 4 = 0 := by linear_combination -e39
    exact f4_pow_eq_zero hd24
  subst hd2
  have hd4 : d4 = 0 := by
    have e38 : f4_poly5_eval (0 : k) d4 d6 d8 d12
        (f4_poly5_add_sc (-1) [((0, 2, 0, 0, 0), 2)]
          (f4_poly5_kill0 (f4_vec5_get f4_v23_vec (38 : Fin 52)))) = 0 := by
      rw [h38]; rfl
    rw [f4_poly5_add_sc_eval hk3, f4_poly5_kill0_eval, hget0 0 d4 d6 d8 d12 (38 : Fin 52) rfl] at e38
    dsimp [f4_poly5_eval, f4_mon5_eval] at e38; push_cast at e38
    have hd42 : d4 ^ 2 = 0 := by linear_combination e38 + (d4 ^ 2) * hk3
    exact f4_pow_eq_zero hd42
  subst hd4
  have hd8 : d8 = 0 := by
    have e14 : f4_poly5_eval (0 : k) (0 : k) d6 d8 d12
        (f4_poly5_add_sc (-1) [((0, 0, 0, 2, 0), 1)]
          (f4_poly5_kill1 (f4_poly5_kill0 (f4_vec5_get f4_v23_vec (14 : Fin 52))))) = 0 := by
      rw [h14]; rfl
    rw [f4_poly5_add_sc_eval hk3, f4_poly5_kill1_eval, f4_poly5_kill0_eval,
        hget0 0 0 d6 d8 d12 (14 : Fin 52) rfl] at e14
    dsimp [f4_poly5_eval, f4_mon5_eval] at e14; push_cast at e14
    have hd82 : d8 ^ 2 = 0 := by linear_combination -e14
    exact f4_pow_eq_zero hd82
  subst hd8
  have hd6 : d6 = 0 := by
    have e20 : f4_poly5_eval (0 : k) (0 : k) d6 (0 : k) d12
        (f4_poly5_add_sc (-1) [((0, 0, 3, 0, 0), 2)]
          (f4_poly5_kill3 (f4_poly5_kill1 (f4_poly5_kill0 (f4_vec5_get f4_v23_vec (20 : Fin 52)))))) = 0 := by
      rw [h20]; rfl
    rw [f4_poly5_add_sc_eval hk3, f4_poly5_kill3_eval, f4_poly5_kill1_eval, f4_poly5_kill0_eval,
        hget0 0 0 d6 0 d12 (20 : Fin 52) rfl] at e20
    dsimp [f4_poly5_eval, f4_mon5_eval] at e20; push_cast at e20
    have hd63 : d6 ^ 3 = 0 := by linear_combination e20 + (d6 ^ 3) * hk3
    exact f4_pow_eq_zero hd63
  exact ⟨rfl, rfl, hd6, rfl⟩

 

def f4_elim_step {A : Type*} [CommRing A] (y0 : Fin 52 → A) : ℕ → (Fin 24 → A)
  | 0 => fun _ => 0
  | H + 1 =>
      let prev := f4_elim_step y0 H
      fun i =>
        if f4_wt i < H + 1 then prev i
        else if f4_wt i = H + 1 then
          - f4_Ainv_mul (fun r => if r = (12 : Fin 24) then 0 else f4_vec_M0 prev y0 (f4_piv r)) i
        else 0

theorem f4_elim_step_support {A : Type*} [CommRing A] (y0 : Fin 52 → A) :
    ∀ (H : ℕ) (i : Fin 24), H < f4_wt i → f4_elim_step y0 H i = 0 := by
  intro H; induction H with
  | zero => intros; rfl
  | succ H _ => intro i hgt; dsimp only [f4_elim_step]; rw [if_neg (by omega), if_neg (by omega)]

theorem f4_A_mul_neg {A : Type*} [CommRing A] (u : Fin 24 → A) (i : Fin 24) :
    f4_A_mul (fun r => - u r) i = - f4_A_mul u i := by
  fin_cases i <;> (dsimp [f4_A_mul]; try ring)

theorem f4_elim_step_piv_zero {A : Type*} [CommRing A] (h3 : (3 : A) = 0)
    (y0 : Fin 52 → A) (hy0 : f4_is_xi_like y0) :
    ∀ (H : ℕ), H ≤ 11 → ∀ (i : Fin 24), i ≠ (12 : Fin 24) → f4_wt i ≤ H →
      f4_vec_M0 (f4_elim_step y0 H) y0 (f4_piv i) = 0 := by
  intro H; induction H with
  | zero => intro _ i _ hi; exact absurd hi (by have := (f4_wt_props i).1; omega)
  | succ H ih =>
      intro hH11 i hi12 hi
      set uH := f4_elim_step y0 H
      set uH1 := f4_elim_step y0 (H + 1)
      have htrunc : (fun r : Fin 24 => if f4_wt r < H + 1 then uH1 r else 0) = uH := by
        ext r; by_cases hlt : f4_wt r < H + 1
        · rw [if_pos hlt]; dsimp [uH1, f4_elim_step]; exact if_pos hlt
        · rw [if_neg hlt]; exact (f4_elim_step_support y0 H r (by omega)).symm
      have ⟨hdec_lt, hdec_eq⟩ := f4_vec_M0_decomp (H + 1) (by omega) uH1 y0 hy0
      rw [htrunc] at hdec_lt hdec_eq
      have hpiv_w := (f4_piv_props i hi12).1
      by_cases hlt : f4_wt i < H + 1
      · rw [hdec_lt (f4_piv i) (by omega)]; exact ih (by omega) i hi12 (by omega)
      · have heqH : f4_wt i = H + 1 := by omega
        rw [hdec_eq (f4_piv i) (by omega)]
        have hsum_A : (∑ k : Fin 24, if f4_wt k = H + 1 then (f4_dxi0 k (f4_piv i) : A) * uH1 k else 0) =
            f4_A_mul uH1 i := by
          rw [f4_A_mul_linear_sum uH1 i]
          apply Finset.sum_congr rfl; intro k _
          have hmod : (if f4_wt k = H + 1 then f4_dxi0 k (f4_piv i) else 0) % 3 =
              (f4_A_mul (fun r => if r = k then (1 : ℤ) else 0) i) % 3 := by
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            exact f4_A_mul_matches_phi (H + 1) (by omega) hH11 i heqH hi12 k
          have hm : ((if f4_wt k = H + 1 then f4_dxi0 k (f4_piv i) else 0 : ℤ) : A) =
              ((f4_A_mul (fun r => if r = k then (1 : ℤ) else 0) i : ℤ) : A) :=
            f4_int_mod3_eq h3 _ _ hmod
          rw [← hm]; split_ifs <;> simp
        rw [hsum_A]
        let g : Fin 24 → A := fun r => if r = (12 : Fin 24) then 0 else f4_vec_M0 uH y0 (f4_piv r)
        have hloc : f4_A_mul uH1 i = f4_A_mul (fun r => - f4_Ainv_mul g r) i := by
          apply f4_A_mul_wt_local; intro k hk; rw [heqH] at hk
          dsimp [uH1, f4_elim_step]; rw [if_neg (by omega), if_pos hk]
        rw [hloc, f4_A_mul_neg, f4_A_Ainv h3]
        dsimp [g]; rw [if_neg hi12]; ring

theorem f4_non_piv_cases : ∀ m : Fin 52,
    ((List.finRange 24).any (fun i => decide (i ≠ (12 : Fin 24) ∧ m = f4_piv i)) = true) ∨
    f4_w52 m < 0 ∨ f4_w52 m = 0 ∨
    m.val = 30 ∨ m.val = 36 ∨ m.val = 42 ∨ m.val = 47 ∨ m.val = 51 := by decide

theorem f4_piv_not_cov5 : ∀ i : Fin 24, i ≠ (12 : Fin 24) →
    ¬ (4 ≤ (f4_piv i).val ∧ (f4_piv i).val < 8) ∧
    (f4_piv i).val ≠ 30 ∧ (f4_piv i).val ≠ 36 ∧ (f4_piv i).val ≠ 42 ∧
    (f4_piv i).val ≠ 47 ∧ (f4_piv i).val ≠ 51 := by decide

theorem f4_w52_le0_not_cov5 : ∀ m : Fin 52, f4_w52 m ≤ 0 →
    m.val ≠ 30 ∧ m.val ≠ 36 ∧ m.val ≠ 42 ∧ m.val ≠ 47 ∧ m.val ≠ 51 := by decide

theorem f4_reduced_eq_cov5 {A : Type*} [CommRing A] (y' : Fin 52 → A)
    (hxi : f4_is_xi_like y')
    (hpiv : ∀ i : Fin 24, i ≠ (12 : Fin 24) → y' (f4_piv i) = 0) (m : Fin 52) :
    y' m = f4_cov5_fun (y' (30 : Fin 52)) (y' (36 : Fin 52)) (y' (42 : Fin 52))
      (y' (47 : Fin 52)) (y' (51 : Fin 52)) m := by
  rcases f4_non_piv_cases m with hp | hw_lt | hw_eq | h30 | h36 | h42 | h47 | h51
  · rw [List.any_eq_true] at hp
    rcases hp with ⟨i, _, hi_dec⟩
    rcases of_decide_eq_true hi_dec with ⟨hi12, rfl⟩
    rw [hpiv i hi12]
    have ⟨h0, h1, h2, h3, h4, h5⟩ := f4_piv_not_cov5 i hi12
    dsimp [f4_cov5_fun, f4_xi0]; simp [h0, h1, h2, h3, h4, h5]
  · rw [hxi.1 m hw_lt]
    have hnot_xi : (f4_xi0 m : A) = 0 := f4_xi0_is_xi_like.1 m hw_lt
    have ⟨h1, h2, h3, h4, h5⟩ := f4_w52_le0_not_cov5 m (by omega)
    dsimp [f4_cov5_fun]; simp [hnot_xi, h1, h2, h3, h4, h5]
  · rw [hxi.2 m hw_eq]
    have ⟨h1, h2, h3, h4, h5⟩ := f4_w52_le0_not_cov5 m (by omega)
    dsimp [f4_cov5_fun]; simp [h1, h2, h3, h4, h5]
  · have hm : m = (30 : Fin 52) := Fin.ext h30; subst hm; dsimp [f4_cov5_fun, f4_xi0]; ring
  · have hm : m = (36 : Fin 52) := Fin.ext h36; subst hm; dsimp [f4_cov5_fun, f4_xi0]; ring
  · have hm : m = (42 : Fin 52) := Fin.ext h42; subst hm; dsimp [f4_cov5_fun, f4_xi0]; ring
  · have hm : m = (47 : Fin 52) := Fin.ext h47; subst hm; dsimp [f4_cov5_fun, f4_xi0]; ring
  · have hm : m = (51 : Fin 52) := Fin.ext h51; subst hm; dsimp [f4_cov5_fun, f4_xi0]; ring

 

def f4_push_inv {S : Type*} [CommRing S] : ℕ → (Fin 24 → S) → (Fin 24 → S) → (Fin 24 → S)
  | 0, _, acc => acc
  | rem + 1, u, acc =>
      if h : rem < 24 then
        let im : Fin 24 := ⟨23 - rem, by omega⟩
        f4_push_inv rem u (f4_left_mul im (- u im) acc)
      else acc

theorem f4_M_rem_mul_push_inv {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (u : Fin 24 → S) :
    ∀ (rem : ℕ) (acc : Fin 24 → S),
      f4_M_rem S rem u * f4_M0 S (f4_push_inv rem u acc) = f4_M0 S acc
  | 0, acc => by dsimp [f4_M_rem, f4_push_inv]; exact Matrix.one_mul _
  | rem + 1, acc => by
      dsimp only [f4_M_rem, f4_push_inv]
      by_cases hlt : rem < 24
      · rw [dif_pos hlt, dif_pos hlt, Matrix.mul_assoc,
            f4_M_rem_mul_push_inv h3 u rem, ← f4_left_mul_matrix h3,
            ← Matrix.mul_assoc]
        dsimp only [f4_step_pos]
        rw [f4_step52_mul_neg h3, Matrix.one_mul]
      · rw [dif_neg hlt, dif_neg hlt, Matrix.one_mul]

theorem f4_M0_zero_eq_one (S : Type*) [CommRing S] :
    f4_M0 S (fun _ => 0) = 1 := by
  have hrem : ∀ rem : ℕ, f4_M_rem S rem (fun _ => 0) = 1 := by
    intro rem; induction rem with
    | zero => rfl
    | succ rem ih =>
        dsimp only [f4_M_rem]; split_ifs
        · dsimp only [f4_step_pos]; rw [f4_step52_zero, Matrix.one_mul, ih]
        · rfl
  exact hrem 24

theorem f4_M0_mul_inv {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (u : Fin 24 → S) :
    f4_M0 S u * f4_M0 S (f4_push_inv 24 u (fun _ => 0)) = 1 := by
  exact (f4_M_rem_mul_push_inv h3 u 24 (fun _ => 0)).trans (f4_M0_zero_eq_one S)

 

theorem f4_ad52_vec_M_rem_iff {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (hJac52 : ∀ x y z w : Fin 52, ∑ m : Fin 52,
      (f4_br52 x y m * f4_br52 m z w + f4_br52 y z m * f4_br52 m x w + f4_br52 z x m * f4_br52 m y w) = 0)
    (u : Fin 24 → S) :
    ∀ (rem : ℕ) (v : Fin 52 → S),
      (f4_ad52 (f4_X_of_cov (f4_vec_M_rem rem u v))) ^ 23 = 0 ↔
        (f4_ad52 (f4_X_of_cov v)) ^ 23 = 0
  | 0, _ => Iff.rfl
  | rem + 1, v => by
      dsimp only [f4_vec_M_rem]
      by_cases hlt : rem < 24
      · rw [dif_pos hlt, f4_ad52_vec_M_rem_iff h3 hJac52 u rem]
        have hstep_eq : f4_vec_step ⟨23 - rem, by omega⟩ (u ⟨23 - rem, by omega⟩) v =
            fun j => ∑ l : Fin 52, v l * f4_step52 S ⟨23 - rem, by omega⟩ (u ⟨23 - rem, by omega⟩) l j := by
          ext j; exact f4_vec_step_eq_sum ⟨23 - rem, by omega⟩ (u ⟨23 - rem, by omega⟩) v j
        rw [hstep_eq]
        exact f4_ad52_step52_pow23_iff h3 hJac52 _ _ v
      · rw [dif_neg hlt]

theorem f4_ad52_list_steps_iff {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (hJac52 : ∀ x y z w : Fin 52, ∑ m : Fin 52,
      (f4_br52 x y m * f4_br52 m z w + f4_br52 y z m * f4_br52 m x w + f4_br52 z x m * f4_br52 m y w) = 0) :
    ∀ (L : List (Fin 48 × S)) (v : Fin 52 → S),
      (f4_ad52 (f4_X_of_cov (fun j => ∑ l : Fin 52, v l * ((L.map (fun p => f4_step52 S p.1 p.2)).prod l j)))) ^ 23 = 0 ↔
        (f4_ad52 (f4_X_of_cov v)) ^ 23 = 0
  | [], v => by
      have hid : (fun j : Fin 52 => ∑ l : Fin 52, v l * (1 : Matrix (Fin 52) (Fin 52) S) l j) = v := by
        ext j; simp [Matrix.one_apply]
      simp only [List.map_nil, List.prod_nil, hid]
  | (d, t) :: rest, v => by
      simp only [List.map_cons, List.prod_cons]
      have hassoc : (fun j : Fin 52 => ∑ l : Fin 52, v l * (f4_step52 S d t * (rest.map (fun p => f4_step52 S p.1 p.2)).prod) l j) =
          (fun j : Fin 52 => ∑ m : Fin 52, (∑ l : Fin 52, v l * f4_step52 S d t l m) *
            ((rest.map (fun p => f4_step52 S p.1 p.2)).prod m j)) := by
        ext j; simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [hassoc, f4_ad52_list_steps_iff h3 hJac52 rest, f4_ad52_step52_pow23_iff h3 hJac52 d t v]

 

theorem f4_jacobi_to_52
    (br : (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → ℤ)
    (hJac : ∀ i j l r : Fin 4 ⊕ (Bool × Fin 24), ∑ b : Fin 4 ⊕ (Bool × Fin 24),
      (br i j b * br b l r + br j l b * br b i r + br l i b * br b j r) = 0)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (heps : ∀ r : Fin 24, eps r = 1 ∨ eps r = -1)
    (hbr : ∀ x y l, br x y l = f4_sgnJ σ eps x * f4_sgnJ σ eps y * f4_sgnJ σ eps l *
      f4_br52 (f4_to52 σ x) (f4_to52 σ y) (f4_to52 σ l)) :
    ∀ x y z w : Fin 52, ∑ m : Fin 52,
      (f4_br52 x y m * f4_br52 m z w + f4_br52 y z m * f4_br52 m x w + f4_br52 z x m * f4_br52 m y w) = 0 := by
  intro x y z w
  let ix := (f4_to52 σ).symm x
  let iy := (f4_to52 σ).symm y
  let iz := (f4_to52 σ).symm z
  let iw := (f4_to52 σ).symm w
  let S4 : ℤ := f4_sgn52 eps x * f4_sgn52 eps y * f4_sgn52 eps z * f4_sgn52 eps w
  have hS4_sq : S4 * S4 = 1 := by
    calc S4 * S4 = (f4_sgn52 eps x * f4_sgn52 eps x) * (f4_sgn52 eps y * f4_sgn52 eps y) *
        (f4_sgn52 eps z * f4_sgn52 eps z) * (f4_sgn52 eps w * f4_sgn52 eps w) := by dsimp [S4]; ring
      _ = 1 := by
          rw [f4_sgn52_sq eps heps x, f4_sgn52_sq eps heps y,
              f4_sgn52_sq eps heps z, f4_sgn52_sq eps heps w]; ring
  have hterm : ∀ b : Fin 4 ⊕ (Bool × Fin 24),
      br ix iy b * br b iz iw + br iy iz b * br b ix iw + br iz ix b * br b iy iw =
      S4 * (f4_br52 x y (f4_to52 σ b) * f4_br52 (f4_to52 σ b) z w +
            f4_br52 y z (f4_to52 σ b) * f4_br52 (f4_to52 σ b) x w +
            f4_br52 z x (f4_to52 σ b) * f4_br52 (f4_to52 σ b) y w) := by
    intro b
    rw [hbr ix iy b, hbr b iz iw, hbr iy iz b, hbr b ix iw, hbr iz ix b, hbr b iy iw]
    simp only [f4_sgnJ_eq_sgn52, ix, iy, iz, iw, Equiv.apply_symm_apply]
    have hb2 : f4_sgn52 eps (f4_to52 σ b) * f4_sgn52 eps (f4_to52 σ b) = 1 :=
      f4_sgn52_sq eps heps (f4_to52 σ b)
    calc _ = (f4_sgn52 eps (f4_to52 σ b) * f4_sgn52 eps (f4_to52 σ b)) * S4 *
        (f4_br52 x y (f4_to52 σ b) * f4_br52 (f4_to52 σ b) z w +
         f4_br52 y z (f4_to52 σ b) * f4_br52 (f4_to52 σ b) x w +
         f4_br52 z x (f4_to52 σ b) * f4_br52 (f4_to52 σ b) y w) := by dsimp [S4]; ring
      _ = _ := by rw [hb2, one_mul]
  have hj := hJac ix iy iz iw
  simp_rw [hterm, ← Finset.mul_sum] at hj
  rw [Equiv.sum_comp (f4_to52 σ) (fun m => f4_br52 x y m * f4_br52 m z w +
      f4_br52 y z m * f4_br52 m x w + f4_br52 z x m * f4_br52 m y w)] at hj
  have hmul := congr_arg (S4 * ·) hj
  rw [← mul_assoc, hS4_sq, one_mul, mul_zero] at hmul
  exact hmul

open Classical in
theorem f4_first_conjunct (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
    (a : Fin 24 → (Fin 4 → ℤ))
    (br : (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → ℤ)
    (hJac : ∀ i j l r : Fin 4 ⊕ (Bool × Fin 24), ∑ b : Fin 4 ⊕ (Bool × Fin 24),
      (br i j b * br b l r + br j l b * br b i r + br l i b * br b j r) = 0)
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
    let φ := fun x : I → k => act ξ (word x)
    ∀ y : J → k, (∀ j : J, 0 < ht (root j) → y j = ξ j) →
      ((∃ g : List (Bool × I × k), ∀ j : J, ht (root j) ≤ 0 → act y g j = 0) ↔ y ∈ Set.range φ) := by
  intro I J V ht root step act ξ word φ y hy_pos
  have hk3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hJac52 := f4_jacobi_to_52 br hJac σ eps heps hbr
  have hht_root : ∀ j : J, ht (root j) = f4_ht (f4_rt52 (f4_to52 σ j)) := by
    intro j; dsimp [ht, root]; rw [f4_ht_eq_sum, f4_rt52_to52_eq a σ ha_σ j]
  have hstep_inv : ∀ d : Bool × I × k, step d * step (d.1, d.2.1, -d.2.2) = 1 := by
    intro d
    dsimp only [step]
    rw [f4_step_eq_Phi k br σ eps heps hbr d,
        f4_step_eq_Phi k br σ eps heps hbr (d.1, d.2.1, -d.2.2)]
    dsimp only
    rw [← f4_Phi_mul k σ eps heps, mul_neg, f4_step52_mul_neg hk3, f4_Phi_one k σ eps heps]
  have hlist_inv : ∀ L : List (Bool × I × k),
      (L.map step).prod * ((L.reverse.map (fun d => (d.1, d.2.1, -d.2.2))).map step).prod = 1 := by
    intro L; induction L with
    | nil => simp
    | cons d ds ih =>
        simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
          List.map_nil, List.prod_nil, Matrix.mul_one]
        calc (step d * (ds.map step).prod) *
              (((ds.reverse.map (fun x => (x.1, x.2.1, -x.2.2))).map step).prod * step (d.1, d.2.1, -d.2.2))
            = step d * ((ds.map step).prod *
                ((ds.reverse.map (fun x => (x.1, x.2.1, -x.2.2))).map step).prod) *
              step (d.1, d.2.1, -d.2.2) := by simp only [Matrix.mul_assoc]
          _ = step d * step (d.1, d.2.1, -d.2.2) := by rw [ih, Matrix.mul_one]
          _ = 1 := hstep_inv d
  constructor
  · rintro ⟨g, hg0⟩
    let y0 : Fin 52 → k := fun m => (f4_sgn52 eps m : k) * y ((f4_to52 σ).symm m)
    let z0 : Fin 52 → k := fun m => (f4_sgn52 eps m : k) * act y g ((f4_to52 σ).symm m)
    have hy0 : f4_is_xi_like y0 := by
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · have hgt1 : 1 < f4_ht (f4_rt52 m) := by dsimp [f4_w52] at hm; omega
        have hpos_j : 0 < ht (root ((f4_to52 σ).symm m)) := by
          rw [hht_root, Equiv.apply_symm_apply]; omega
        dsimp [y0]; rw [hy_pos _ hpos_j]; dsimp [ξ]
        rw [hht_root, Equiv.apply_symm_apply, if_neg (by omega), mul_zero]
      · have heq1 : f4_ht (f4_rt52 m) = 1 := by dsimp [f4_w52] at hm; omega
        have hpos_j : 0 < ht (root ((f4_to52 σ).symm m)) := by
          rw [hht_root, Equiv.apply_symm_apply]; omega
        dsimp [y0]; rw [hy_pos _ hpos_j]; dsimp [ξ]
        rw [hht_root, Equiv.apply_symm_apply, if_pos heq1]
        have hm48 : 4 ≤ m.val ∧ m.val < 8 := (f4_ht_rt52_cases m).1.mp heq1
        have hxi1 : (f4_xi0 m : k) = 1 := if_pos hm48
        rw [← hxi1, f4_sgn52_on_xi0 eps heps_simp m]
    have hz0_neg : ∀ m : Fin 52, f4_ht (f4_rt52 m) ≤ 0 → z0 m = 0 := by
      intro m hm
      have hle_j : ht (root ((f4_to52 σ).symm m)) ≤ 0 := by
        rw [hht_root, Equiv.apply_symm_apply]; exact hm
      dsimp [z0]; rw [hg0 _ hle_j, mul_zero]
    let g52 : List (Fin 48 × k) := g.map (fun d => (f4_c48 d.1 (σ d.2.1), (eps (σ d.2.1) : k) * d.2.2))
    have hg_prod : (g.map step).prod =
        f4_Phi k σ eps ((g52.map (fun p => f4_step52 k p.1 p.2)).prod) := by
      rw [f4_Phi_list_prod k σ eps heps]
      dsimp only [g52]; rw [List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro d _
      dsimp only [Function.comp, step]
      exact f4_step_eq_Phi k br σ eps heps hbr d
    have hz0_eq : z0 = fun m => ∑ l : Fin 52, y0 l * ((g52.map (fun p => f4_step52 k p.1 p.2)).prod l m) := by
      ext m; dsimp only [z0, y0, act]
      rw [hg_prod]; dsimp only [f4_Phi, Matrix.of_apply]
      rw [Equiv.apply_symm_apply]
      have hpull : ∀ j : J,
          y j * ((f4_sgnJ σ eps j : k) * (f4_sgnJ σ eps ((f4_to52 σ).symm m) : k) *
            ((g52.map (fun p => f4_step52 k p.1 p.2)).prod (f4_to52 σ j) m)) =
          (f4_sgn52 eps m : k) * (((f4_sgn52 eps (f4_to52 σ j) : k) * y j) *
            ((g52.map (fun p => f4_step52 k p.1 p.2)).prod (f4_to52 σ j) m)) := by
        intro j; simp only [f4_sgnJ_eq_sgn52, Equiv.apply_symm_apply]; ring
      simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc]
      have hsq := congr_arg (Int.cast : ℤ → k) (f4_sgn52_sq eps heps m)
      push_cast at hsq; rw [hsq, one_mul]
      rw [← Equiv.sum_comp (f4_to52 σ).symm]
      simp only [Equiv.apply_symm_apply]
    have hnil_z0 : (f4_ad52 (f4_X_of_cov z0)) ^ 23 = 0 := f4_ad52_pow23_zero z0 hz0_neg
    have hnil_y0 : (f4_ad52 (f4_X_of_cov y0)) ^ 23 = 0 := by
      rw [hz0_eq, f4_ad52_list_steps_iff hk3 hJac52 g52 y0] at hnil_z0
      exact hnil_z0
    let u_elim := f4_elim_step y0 11
    let y' := f4_vec_M0 u_elim y0
    have hy'_xi : f4_is_xi_like y' := f4_vec_M_rem_xi_like 24 u_elim y0 hy0
    have hy'_piv : ∀ i : Fin 24, i ≠ (12 : Fin 24) → y' (f4_piv i) = 0 :=
      fun i hi => f4_elim_step_piv_zero hk3 y0 hy0 11 (le_refl 11) i hi (f4_wt_props i).2.1
    have hnil_y' : (f4_ad52 (f4_X_of_cov y')) ^ 23 = 0 :=
      (f4_ad52_vec_M_rem_iff hk3 hJac52 u_elim 24 y0).mpr hnil_y0
    have hy'_cov5 : y' = f4_cov5_fun (y' (30 : Fin 52)) (y' (36 : Fin 52)) (y' (42 : Fin 52))
        (y' (47 : Fin 52)) (y' (51 : Fin 52)) := by
      ext m; exact f4_reduced_eq_cov5 y' hy'_xi hy'_piv m
    rw [hy'_cov5] at hnil_y'
    obtain ⟨h30, h36, h42, h47⟩ := f4_elim_5vars hk3 _ _ _ _ _ hnil_y'
    obtain ⟨z, hz3⟩ := IsAlgClosed.exists_pow_nat_eq (y' (51 : Fin 52)) (Nat.zero_lt_succ 2)
    have hy'_kap : ∀ m : Fin 52, y' m = ∑ l : Fin 52, f4_xi0 l * f4_M0 k (f4_kappa0 z) l m := by
      intro m
      rw [← f4_vec_M0_eq_sum]
      change y' m = f4_phi0_fun (f4_kappa0 z) m
      rw [f4_phi0_kappa0 hk3 z m, hz3, congr_fun hy'_cov5 m, h30, h36, h42, h47]
      dsimp [f4_cov5_fun, f4_L0]; simp
    let u_inv := f4_push_inv 24 u_elim (fun _ => 0)
    let u_tot := f4_kappa0_mul_vec z u_inv
    let x := f4_Q_fun σ eps u_tot
    have hy0_orb : ∀ m : Fin 52, y0 m = ∑ l : Fin 52, f4_xi0 l * f4_M0 k u_tot l m := by
      intro m
      have hminv : f4_M0 k u_elim * f4_M0 k u_inv = 1 := f4_M0_mul_inv hk3 u_elim
      have hy0_id : y0 m = ∑ r : Fin 52, y' r * f4_M0 k u_inv r m := by
        have h1 : ∀ r : Fin 52, y' r = ∑ l : Fin 52, y0 l * f4_M0 k u_elim l r :=
          f4_vec_M0_eq_sum u_elim y0
        simp_rw [h1, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        have h2 : ∀ l : Fin 52, ∑ r : Fin 52, y0 l * (f4_M0 k u_elim l r * f4_M0 k u_inv r m) =
            if l = m then y0 l else 0 := by
          intro l; rw [← Finset.mul_sum, ← Matrix.mul_apply, hminv, Matrix.one_apply]; split_ifs <;> ring
        simp_rw [h2]; rw [Finset.sum_ite_eq' Finset.univ m, if_pos (Finset.mem_univ m)]
      rw [hy0_id]; simp_rw [hy'_kap, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [← Finset.mul_sum, ← Matrix.mul_apply, f4_kappa0_mul_M0 hk3 z u_inv]
    refine ⟨x, ?_⟩
    ext j
    dsimp only [φ, act, word, step]
    rw [f4_M_eq_Phi_M0 hk3 br σ eps heps hbr x, f4_P_Q_inv σ eps heps]
    dsimp only [f4_Phi, Matrix.of_apply]
    have hxi_k : ∀ l : J, ξ l * (f4_sgnJ σ eps l : k) = (f4_xi0 (f4_to52 σ l) : k) := by
      intro l; dsimp only [ξ]
      simp only [hht_root l, (f4_ht_rt52_cases (f4_to52 σ l)).1, f4_sgnJ_eq_sgn52]
      have h1 : (if 4 ≤ (f4_to52 σ l).val ∧ (f4_to52 σ l).val < 8 then (1 : k) else 0) =
          (f4_xi0 (f4_to52 σ l) : k) := by dsimp only [f4_xi0]; try split_ifs; try rfl
      rw [h1, mul_comm]; exact f4_sgn52_on_xi0 eps heps_simp (f4_to52 σ l)
    have hpull : ∀ l : J,
        ξ l * ((f4_sgnJ σ eps l : k) * (f4_sgnJ σ eps j : k) * f4_M0 k u_tot (f4_to52 σ l) (f4_to52 σ j)) =
        (f4_sgnJ σ eps j : k) * ((f4_xi0 (f4_to52 σ l) : k) * f4_M0 k u_tot (f4_to52 σ l) (f4_to52 σ j)) := by
      intro l; rw [← mul_assoc (ξ l), ← mul_assoc (ξ l), hxi_k l]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    rw [Equiv.sum_comp (f4_to52 σ) (fun l => (f4_xi0 l : k) * f4_M0 k u_tot l (f4_to52 σ j)),
        ← hy0_orb (f4_to52 σ j)]
    dsimp only [y0]; rw [Equiv.symm_apply_apply, f4_sgnJ_eq_sgn52, ← mul_assoc]
    have hsq := congr_arg (Int.cast : ℤ → k) (f4_sgn52_sq eps heps (f4_to52 σ j))
    push_cast at hsq; rw [hsq, one_mul]
  · rintro ⟨x, rfl⟩
    let g : List (Bool × I × k) := (word x).reverse.map (fun d => (d.1, d.2.1, -d.2.2))
    refine ⟨g, fun j hj => ?_⟩
    have hact_comp : act (φ x) g j = ξ j := by
      dsimp only [φ, act]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have h1 : ∀ l : J, ∑ m : J, ξ l * (((word x).map step).prod l m * (g.map step).prod m j) =
          if l = j then ξ l else 0 := by
        intro l; rw [← Finset.mul_sum, ← Matrix.mul_apply, hlist_inv (word x), Matrix.one_apply]
        split_ifs <;> ring
      simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    rw [hact_comp]; dsimp [ξ]; exact if_neg (by omega)

end F4CubicOrbit
