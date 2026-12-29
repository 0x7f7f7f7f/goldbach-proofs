import Conjectures.LanglandsBridges.FFourRegularCubicOrbit.Part1

open scoped BigOperators

namespace F4CubicOrbit

theorem f4_char3_zero (k : Type*) [Field k] [CharP k 3] (S : Type*) [CommRing S] [Algebra k S] :
    (3 : S) = 0 := by
  calc (3 : S) = algebraMap k S (3 : k) := (map_ofNat (algebraMap k S) 3).symm
    _ = algebraMap k S ((3 : ℕ) : k) := rfl
    _ = algebraMap k S 0 := by rw [CharP.cast_eq_zero k 3]
    _ = 0 := map_zero _

theorem f4_int_mod3_eq {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (a b : ℤ)
    (h : a % 3 = b % 3) : (a : S) = (b : S) := by
  have hab : a = b + 3 * ((a - b) / 3) := by omega
  rw [hab]; push_cast; rw [h3]; ring

def f4_D52 (S : Type*) [CommRing S] (d : Fin 48) : Matrix (Fin 52) (Fin 52) S :=
  Matrix.of fun l j => (f4_br52 ⟨4 + d.val, by omega⟩ j l : S)

def f4_step52 (S : Type*) [CommRing S] (d : Fin 48) (t : S) : Matrix (Fin 52) (Fin 52) S :=
  1 + t • f4_D52 S d - (t ^ 2) • (f4_D52 S d * f4_D52 S d)

def f4_step_pos (S : Type*) [CommRing S] (i : Fin 24) (t : S) : Matrix (Fin 52) (Fin 52) S :=
  f4_step52 S ⟨i.val, by omega⟩ t

def f4_c48 (b : Bool) (u : Fin 24) : Fin 48 :=
  if b then ⟨u.val, by omega⟩ else ⟨24 + u.val, by omega⟩

def f4_Phi (S : Type*) [CommRing S] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (A : Matrix (Fin 52) (Fin 52) S) :
    Matrix (Fin 4 ⊕ (Bool × Fin 24)) (Fin 4 ⊕ (Bool × Fin 24)) S :=
  Matrix.of fun l j => (f4_sgnJ σ eps l : S) * (f4_sgnJ σ eps j : S) * A (f4_to52 σ l) (f4_to52 σ j)

theorem f4_Phi_one (S : Type*) [CommRing S] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1) :
    f4_Phi S σ eps 1 = 1 := by
  ext l j
  dsimp [f4_Phi, Matrix.one_apply]
  by_cases h : l = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hsq := congr_arg (Int.cast : ℤ → S) (f4_sgnJ_sq σ eps heps l)
    push_cast at hsq; rw [hsq]; ring
  · have hne : f4_to52 σ l ≠ f4_to52 σ j := fun heq => h ((f4_to52 σ).injective heq)
    rw [if_neg hne, if_neg h]; ring

theorem f4_Phi_mul (S : Type*) [CommRing S] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1) (A B : Matrix (Fin 52) (Fin 52) S) :
    f4_Phi S σ eps (A * B) = f4_Phi S σ eps A * f4_Phi S σ eps B := by
  ext l j
  dsimp [f4_Phi, Matrix.mul_apply]
  have hterm : ∀ m : Fin 4 ⊕ (Bool × Fin 24),
      (f4_sgnJ σ eps l : S) * (f4_sgnJ σ eps m : S) * A (f4_to52 σ l) (f4_to52 σ m) *
        ((f4_sgnJ σ eps m : S) * (f4_sgnJ σ eps j : S) * B (f4_to52 σ m) (f4_to52 σ j)) =
      (f4_sgnJ σ eps l : S) * (f4_sgnJ σ eps j : S) *
        (A (f4_to52 σ l) (f4_to52 σ m) * B (f4_to52 σ m) (f4_to52 σ j)) := by
    intro m
    have hsq := congr_arg (Int.cast : ℤ → S) (f4_sgnJ_sq σ eps heps m)
    push_cast at hsq
    calc _ = ((f4_sgnJ σ eps m : S) * (f4_sgnJ σ eps m : S)) *
        ((f4_sgnJ σ eps l : S) * (f4_sgnJ σ eps j : S) *
          (A (f4_to52 σ l) (f4_to52 σ m) * B (f4_to52 σ m) (f4_to52 σ j))) := by ring
      _ = _ := by rw [hsq]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Equiv.sum_comp (f4_to52 σ) (fun m' => A (f4_to52 σ l) m' * B m' (f4_to52 σ j))]

theorem f4_Phi_list_prod (S : Type*) [CommRing S] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1) :
    ∀ L : List (Matrix (Fin 52) (Fin 52) S),
      f4_Phi S σ eps L.prod = (L.map (f4_Phi S σ eps)).prod
  | [] => f4_Phi_one S σ eps heps
  | A :: As => by
      rw [List.prod_cons, List.map_cons, List.prod_cons, f4_Phi_mul S σ eps heps,
          f4_Phi_list_prod S σ eps heps As]

theorem f4_step_eq_Phi (S : Type*) [CommRing S]
    (br : (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → ℤ)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1)
    (hbr : ∀ x y l, br x y l = f4_sgnJ σ eps x * f4_sgnJ σ eps y * f4_sgnJ σ eps l *
      f4_br52 (f4_to52 σ x) (f4_to52 σ y) (f4_to52 σ l))
    (d : Bool × Fin 24 × S) :
    (let D := Matrix.of fun i j => (br (Sum.inr (d.1, d.2.1)) j i : S)
     1 + d.2.2 • D - (d.2.2 ^ 2) • (D * D)) =
    f4_Phi S σ eps (f4_step52 S (f4_c48 d.1 (σ d.2.1)) ((eps (σ d.2.1) : S) * d.2.2)) := by
  rcases d with ⟨b, i, t⟩
  dsimp only
  have hto : f4_to52 σ (Sum.inr (b, i)) = ⟨4 + (f4_c48 b (σ i)).val, by omega⟩ := by
    cases b <;> (ext; dsimp [f4_to52, f4_c48]; try omega)
  have hD : (Matrix.of fun l j => (br (Sum.inr (b, i)) j l : S)) =
      (eps (σ i) : S) • f4_Phi S σ eps (f4_D52 S (f4_c48 b (σ i))) := by
    ext l j
    dsimp only [f4_Phi, f4_D52, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [hbr (Sum.inr (b, i)) j l, hto]
    have hsgn : f4_sgnJ σ eps (Sum.inr (b, i)) = eps (σ i) := by cases b <;> rfl
    rw [hsgn]; push_cast; ring
  have he2 : (eps (σ i) : S) ^ 2 = 1 := by
    rcases heps (σ i) with h1 | h1 <;> rw [h1] <;> norm_num
  dsimp only [f4_step52]
  rw [hD]
  have hmulD : (((eps (σ i) : S) • f4_Phi S σ eps (f4_D52 S (f4_c48 b (σ i)))) *
      ((eps (σ i) : S) • f4_Phi S σ eps (f4_D52 S (f4_c48 b (σ i))))) =
      f4_Phi S σ eps (f4_D52 S (f4_c48 b (σ i)) * f4_D52 S (f4_c48 b (σ i))) := by
    rw [smul_mul_smul_comm, ← f4_Phi_mul S σ eps heps, ← sq, he2, one_smul]
  rw [hmulD, ← f4_Phi_one S σ eps heps]
  ext l j
  dsimp only [f4_Phi]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [mul_pow, he2, one_mul]; ring

 

theorem f4_rt48_neg : ∀ d : Fin 48, f4_rt48 (f4_neg48 d) = -f4_rt48 d := by decide
theorem f4_neg48_inv : ∀ d : Fin 48, f4_neg48 (f4_neg48 d) = d := by decide

theorem f4_sum_eq_nodup_list {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (g : α → M) (hz : ∀ x, x ∉ L → g x = 0) :
    (∑ x : α, g x) = (L.map g).sum := by
  have hgen : ∀ (L' : List α) (s : Finset α), L'.Nodup →
      (∀ x ∈ L', x ∈ s) → (∀ x ∈ s, x ∉ L' → g x = 0) →
      (∑ x ∈ s, g x) = (L'.map g).sum := by
    intro L'; induction L' with
    | nil =>
        intro s _ _ hzs
        simp only [List.map_nil, List.sum_nil]
        exact Finset.sum_eq_zero (fun x hx => hzs x hx (List.not_mem_nil))
    | cons a as ih =>
        intro s hnd' hmem hzs
        rw [List.nodup_cons] at hnd'
        rw [List.map_cons, List.sum_cons, ← Finset.add_sum_erase s g (hmem a List.mem_cons_self)]
        congr 1
        apply ih (s.erase a) hnd'.2
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxa => hnd'.1 (hxa ▸ hx), hmem x (List.mem_cons_of_mem _ hx)⟩
        · intro x hx hnot
          rcases Finset.mem_erase.mp hx with ⟨hxa, hxs⟩
          exact hzs x hxs (fun hcons => (List.mem_cons.mp hcons).elim hxa hnot)
  exact hgen L Finset.univ hnd (fun x _ => Finset.mem_univ x) (fun x _ hx => hz x hx)

def f4_D_cols (d : Fin 48) (l : Fin 52) : List (Fin 52) :=
  if l.val < 4 then [⟨4 + (f4_neg48 d).val, by omega⟩]
  else if l.val = 4 + d.val then [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  else
    let s := f4_sum_idx ⟨l.val - 4, by omega⟩ (f4_neg48 d)
    if h : 0 < s then
      [⟨3 + s, by have := f4_sum_idx_le48 ⟨l.val - 4, by omega⟩ (f4_neg48 d); omega⟩]
    else []

def f4_D_row (d : Fin 48) (l : Fin 52) : List (Fin 52 × ℤ) :=
  (f4_D_cols d l).filterMap (fun j =>
    let v := f4_br52 ⟨4 + d.val, by omega⟩ j l
    if v = 0 then none else some (j, v))

theorem f4_D_cols_nodup (d : Fin 48) (l : Fin 52) : (f4_D_cols d l).Nodup := by
  dsimp [f4_D_cols]
  split_ifs
  · exact List.nodup_singleton _
  · decide
  · exact List.nodup_singleton _
  · exact List.nodup_nil

theorem f4_D_cols_complete (d : Fin 48) (l j : Fin 52)
    (hnot : j ∉ f4_D_cols d l) : f4_br52 ⟨4 + d.val, by omega⟩ j l = 0 := by
  dsimp only [f4_br52, f4_mk_br, f4_br_base]
  by_cases hj4 : j.val < 4
  · have nh : ¬ (4 ≤ 4 + d.val ∧ 4 ≤ j.val) := by omega
    have hi4 : ¬ (4 + d.val < 4) := by omega
    simp only [nh, hi4, hj4, ↓reduceDIte]
    by_cases hld : l = ⟨4 + d.val, by omega⟩
    · exfalso; apply hnot
      have hlv : l.val = 4 + d.val := congr_arg Fin.val hld
      have nl4 : ¬ (l.val < 4) := by omega
      dsimp [f4_D_cols]; rw [if_neg nl4, if_pos hlv]
      simp only [List.mem_cons]
      have : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨ j = ⟨3, by decide⟩ := by
        rcases j with ⟨jv, hjlt⟩
        interval_cases jv <;> simp
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · exact if_neg hld
  · have hge : 4 ≤ 4 + d.val ∧ 4 ≤ j.val := by omega
    have hi4 : ¬ (4 + d.val < 4) := by omega
    rw [dif_pos hge]
    simp only [hi4, hj4, ↓reduceDIte]
    have ha_eq : (⟨4 + d.val - 4, by omega⟩ : Fin 48) = d := by ext; dsimp; omega
    rw [ha_eq]
    let b : Fin 48 := ⟨j.val - 4, by omega⟩
    change (if b ≠ f4_neg48 d ∧ f4_sum_idx d b > 0 ∧ l.val = f4_sum_idx d b + 3 then f4_N0 d b
      else if b = f4_neg48 d then
        if hl : l.val < 4 then f4_rt48 d ⟨l.val, hl⟩ * f4_len ⟨l.val, hl⟩ / f4_Bf (f4_rt48 d) (f4_rt48 d)
        else 0
      else 0) = 0
    by_cases hbn : b = f4_neg48 d
    · have hc1 : ¬ (b ≠ f4_neg48 d ∧ f4_sum_idx d b > 0 ∧ l.val = f4_sum_idx d b + 3) := fun h => h.1 hbn
      rw [if_neg hc1, if_pos hbn]
      by_cases hl4 : l.val < 4
      · exfalso; apply hnot
        dsimp [f4_D_cols]; rw [if_pos hl4, List.mem_singleton]
        ext; dsimp; have := congr_arg Fin.val hbn; dsimp [b] at this; omega
      · exact dif_neg hl4
    · rw [if_neg hbn]
      by_cases hcond : b ≠ f4_neg48 d ∧ f4_sum_idx d b > 0 ∧ l.val = f4_sum_idx d b + 3
      · exfalso; apply hnot
        have hrt_l := ((f4_sum_idx_spec d b).2 l).mpr (by rw [if_neg hbn]; exact ⟨hcond.2.1, hcond.2.2⟩)
        have hl_ge4 : ¬ (l.val < 4) := by omega
        have hl_ne_d : l.val ≠ 4 + d.val := by
          intro heq
          have hrl : f4_rt52 l = f4_rt48 d := by
            dsimp [f4_rt52]; rw [dif_neg hl_ge4]; congr 1; ext; dsimp; omega
          rw [hrl] at hrt_l
          have hb0 : f4_rt48 b = 0 := by
            ext q; have hq := congr_fun hrt_l q; dsimp at hq ⊢; linarith
          exact f4_rt52_ne_zero j (by omega) (by dsimp [f4_rt52]; rw [dif_neg hj4]; exact hb0)
        dsimp [f4_D_cols]; rw [if_neg hl_ge4, if_neg hl_ne_d]
        let cl : Fin 48 := ⟨l.val - 4, by omega⟩
        have hrl : f4_rt52 l = f4_rt48 cl := dif_neg hl_ge4
        have hrneg : f4_rt48 (f4_neg48 d) = -f4_rt48 d := f4_rt48_neg d
        have hrj : f4_rt52 j = f4_rt48 cl + f4_rt48 (f4_neg48 d) := by
          have : f4_rt52 j = f4_rt48 b := dif_neg hj4
          rw [this, hrneg]; rw [hrl] at hrt_l
          ext q; have hq := congr_fun hrt_l q; dsimp at hq ⊢; linarith
        have hnd_ne : f4_neg48 d ≠ f4_neg48 cl := by
          intro hne
          have hdc : d = cl := by rw [← f4_neg48_inv d, hne, f4_neg48_inv cl]
          have := congr_arg Fin.val hdc; dsimp [cl] at this; omega
        have hj_spec := ((f4_sum_idx_spec cl (f4_neg48 d)).2 j).mp hrj
        rw [if_neg hnd_ne] at hj_spec
        rw [dif_pos hj_spec.1, List.mem_singleton]
        ext; dsimp; have hjs2 := hj_spec.2; dsimp [cl] at hjs2 ⊢; omega
      · exact if_neg hcond

theorem f4_D52_mul_row_sum {S : Type*} [CommRing S] (d : Fin 48) (l : Fin 52) (f : Fin 52 → S) :
    (∑ j : Fin 52, f4_D52 S d l j * f j) =
      ((f4_D_row d l).map (fun p => (p.2 : S) * f p.1)).sum := by
  have hsub : ((f4_D_row d l).map (fun p => (p.2 : S) * f p.1)).sum =
      ((f4_D_cols d l).map (fun j => f4_D52 S d l j * f j)).sum := by
    dsimp only [f4_D_row, f4_D52, Matrix.of_apply]
    induction (f4_D_cols d l) with
    | nil => rfl
    | cons j js ih =>
        dsimp only [List.filterMap_cons]
        split_ifs with hv
        · rw [List.map_cons, List.sum_cons, ih, hv]; simp
        · simp only [List.map_cons, List.sum_cons, ih]
  rw [hsub]
  apply f4_sum_eq_nodup_list (f4_D_cols d l) (f4_D_cols_nodup d l)
  intro j hj_not
  dsimp [f4_D52]
  rw [f4_D_cols_complete d l j hj_not]
  simp


 

abbrev f4_RowST := List (Fin 52 × (ℕ × ℕ) × ℤ)

def f4_row_eval (S : Type*) [CommRing S] (s t : S) : f4_RowST → Fin 52 → S
  | [], _ => 0
  | (col, (es, et), c) :: rest, r =>
      (if col = r then (c : S) * s ^ es * t ^ et else 0) + f4_row_eval S s t rest r

def f4_row_ins (col : Fin 52) (deg : ℕ × ℕ) (c : ℤ) : f4_RowST → f4_RowST
  | [] => if c % 3 = 0 then [] else [(col, deg, c % 3)]
  | (col', deg', c') :: rest =>
      if col = col' ∧ deg = deg' then
        if (c' + c) % 3 = 0 then rest else (col', deg', (c' + c) % 3) :: rest
      else (col', deg', c') :: f4_row_ins col deg c rest

theorem f4_row_ins_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (s t : S)
    (col : Fin 52) (deg : ℕ × ℕ) (c : ℤ) :
    ∀ (row : f4_RowST) (r : Fin 52),
      f4_row_eval S s t (f4_row_ins col deg c row) r =
        (if col = r then (c : S) * s ^ deg.1 * t ^ deg.2 else 0) + f4_row_eval S s t row r
  | [], r => by
      rcases deg with ⟨es, et⟩
      dsimp only [f4_row_ins]
      by_cases hc0 : c % 3 = 0
      · rw [if_pos hc0]; simp only [f4_row_eval]
        have hcS : (c : S) = 0 := by simpa using f4_int_mod3_eq h3 c 0 hc0
        split_ifs <;> simp [hcS]
      · rw [if_neg hc0]; simp only [f4_row_eval]
        have hcS : ((c % 3 : ℤ) : S) = (c : S) := f4_int_mod3_eq h3 (c % 3) c (Int.emod_emod _ _)
        split_ifs <;> simp [hcS]
  | (col', (es', et'), c') :: rest, r => by
      rcases deg with ⟨es, et⟩
      dsimp only [f4_row_ins]
      by_cases hmatch : col = col' ∧ (es, et) = (es', et')
      · rcases hmatch with ⟨rfl, hdeg⟩
        injection hdeg with hes het; subst hes het
        simp only [and_self, ↓reduceIte]
        by_cases hsum0 : (c' + c) % 3 = 0
        · rw [if_pos hsum0]; simp only [f4_row_eval]
          have hsumS : ((c' + c : ℤ) : S) = 0 := by simpa using f4_int_mod3_eq h3 (c' + c) 0 hsum0
          by_cases hcr : col = r
          · simp only [hcr, ↓reduceIte]
            calc f4_row_eval S s t rest r
                = ((c' + c : ℤ) : S) * s ^ es * t ^ et + f4_row_eval S s t rest r := by rw [hsumS]; ring
              _ = _ := by push_cast; ring
          · simp only [hcr, ↓reduceIte]; ring
        · rw [if_neg hsum0]; simp only [f4_row_eval]
          have hsumS : (((c' + c) % 3 : ℤ) : S) = ((c' + c : ℤ) : S) :=
            f4_int_mod3_eq h3 ((c' + c) % 3) (c' + c) (Int.emod_emod _ _)
          by_cases hcr : col = r
          · simp only [hcr, ↓reduceIte, hsumS]; push_cast; ring
          · simp only [hcr, ↓reduceIte]; ring
      · rw [if_neg hmatch]
        dsimp [f4_row_eval]
        rw [f4_row_ins_eval h3 s t col (es, et) c rest r]
        ring

def f4_row_add_scaled (sc : ℤ) : f4_RowST → f4_RowST → f4_RowST
  | [], acc => acc
  | (col, deg, c) :: xs, acc => f4_row_ins col deg (sc * c) (f4_row_add_scaled sc xs acc)

theorem f4_row_add_scaled_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (s t : S)
    (sc : ℤ) :
    ∀ (xs acc : f4_RowST) (r : Fin 52),
      f4_row_eval S s t (f4_row_add_scaled sc xs acc) r =
        (sc : S) * f4_row_eval S s t xs r + f4_row_eval S s t acc r
  | [], acc, r => by dsimp [f4_row_add_scaled, f4_row_eval]; ring
  | (col, (es, et), c) :: xs, acc, r => by
      dsimp only [f4_row_add_scaled, f4_row_eval]
      rw [f4_row_ins_eval h3 s t, f4_row_add_scaled_eval h3 s t sc xs acc r]
      split_ifs <;> (push_cast; ring)

def f4_row_ins_Dcols (es et : ℕ) (coeff : ℤ) : List (Fin 52 × ℤ) → f4_RowST → f4_RowST
  | [], acc => acc
  | (col, w) :: cs, acc => f4_row_ins col (es, et) (coeff * w) (f4_row_ins_Dcols es et coeff cs acc)

theorem f4_row_ins_Dcols_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (s t : S)
    (es et : ℕ) (coeff : ℤ) :
    ∀ (cs : List (Fin 52 × ℤ)) (acc : f4_RowST) (r : Fin 52),
      f4_row_eval S s t (f4_row_ins_Dcols es et coeff cs acc) r =
        (coeff : S) * s ^ es * t ^ et *
          ((cs.map (fun p => (p.2 : S) * (if p.1 = r then (1 : S) else 0))).sum) +
        f4_row_eval S s t acc r
  | [], acc, r => by simp [f4_row_ins_Dcols]
  | (col, w) :: cs, acc, r => by
      dsimp only [f4_row_ins_Dcols]
      rw [List.map_cons, List.sum_cons, f4_row_ins_eval h3 s t,
          f4_row_ins_Dcols_eval h3 s t es et coeff cs acc r]
      split_ifs <;> (push_cast; ring)

def f4_row_mul_D (d : Fin 48) (as at_ : ℕ) (cm : ℤ) : f4_RowST → f4_RowST
  | [] => []
  | (m, (es, et), c) :: rest =>
      f4_row_ins_Dcols (es + as) (et + at_) (cm * c) (f4_D_row d m)
        (f4_row_mul_D d as at_ cm rest)

theorem f4_row_mul_D_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (s t : S)
    (d : Fin 48) (as at_ : ℕ) (cm : ℤ) :
    ∀ (row : f4_RowST) (r : Fin 52),
      f4_row_eval S s t (f4_row_mul_D d as at_ cm row) r =
        (cm : S) * s ^ as * t ^ at_ * ∑ m : Fin 52, f4_row_eval S s t row m * f4_D52 S d m r
  | [], r => by simp [f4_row_mul_D, f4_row_eval]
  | (m0, (es, et), c) :: rest, r => by
      dsimp only [f4_row_mul_D]
      rw [f4_row_ins_Dcols_eval h3 s t, f4_row_mul_D_eval h3 s t d as at_ cm rest r]
      have hD_entry : ((f4_D_row d m0).map (fun p => (p.2 : S) * (if p.1 = r then (1 : S) else 0))).sum =
          f4_D52 S d m0 r := by
        rw [← f4_D52_mul_row_sum d m0 (fun j => if j = r then (1 : S) else 0)]
        have hsum_r : (∑ j : Fin 52, f4_D52 S d m0 j * (if j = r then (1 : S) else 0)) =
            (∑ j : Fin 52, if j = r then f4_D52 S d m0 j else 0) := by
          apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
        rw [hsum_r, Finset.sum_ite_eq' Finset.univ r]
        exact if_pos (Finset.mem_univ r)
      rw [hD_entry]
      have hsplit : (∑ m : Fin 52, f4_row_eval S s t ((m0, (es, et), c) :: rest) m * f4_D52 S d m r) =
          ((c : S) * s ^ es * t ^ et) * f4_D52 S d m0 r +
          ∑ m : Fin 52, f4_row_eval S s t rest m * f4_D52 S d m r := by
        dsimp only [f4_row_eval]
        have hadd : ∀ m : Fin 52,
            ((if m0 = m then (c : S) * s ^ es * t ^ et else 0) + f4_row_eval S s t rest m) * f4_D52 S d m r =
            (if m0 = m then ((c : S) * s ^ es * t ^ et) * f4_D52 S d m r else 0) +
              f4_row_eval S s t rest m * f4_D52 S d m r := by
          intro m; split_ifs <;> ring
        simp_rw [hadd]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq Finset.univ m0]
        exact if_pos (Finset.mem_univ m0)
      rw [hsplit, pow_add, pow_add]
      push_cast; ring

def f4_row_mul_step (d : Fin 48) (as at_ : ℕ) (cm : ℤ) (row : f4_RowST) : f4_RowST :=
  let d1 := f4_row_mul_D d as at_ cm row
  let d2 := f4_row_mul_D d as at_ cm d1
  f4_row_add_scaled (-1) d2 (f4_row_add_scaled 1 d1 row)

theorem f4_row_mul_step_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (s t : S)
    (d : Fin 48) (as at_ : ℕ) (cm : ℤ) (row : f4_RowST) (r : Fin 52) :
    f4_row_eval S s t (f4_row_mul_step d as at_ cm row) r =
      ∑ m : Fin 52, f4_row_eval S s t row m * f4_step52 S d ((cm : S) * s ^ as * t ^ at_) m r := by
  dsimp only [f4_row_mul_step]
  rw [f4_row_add_scaled_eval h3 s t, f4_row_add_scaled_eval h3 s t,
      f4_row_mul_D_eval h3 s t]
  simp_rw [f4_row_mul_D_eval h3 s t]
  set u : S := (cm : S) * s ^ as * t ^ at_
  have hd2 : ∑ m1 : Fin 52, (u * ∑ m : Fin 52, f4_row_eval S s t row m * f4_D52 S d m m1) * f4_D52 S d m1 r =
      u * ∑ m : Fin 52, f4_row_eval S s t row m * (f4_D52 S d * f4_D52 S d) m r := by
    simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hd2]
  have hstep_exp : (∑ m : Fin 52, f4_row_eval S s t row m * f4_step52 S d u m r) =
      f4_row_eval S s t row r +
      u * (∑ m : Fin 52, f4_row_eval S s t row m * f4_D52 S d m r) -
      u * (u * ∑ m : Fin 52, f4_row_eval S s t row m * (f4_D52 S d * f4_D52 S d) m r) := by
    have hpt : ∀ m : Fin 52,
        f4_row_eval S s t row m * f4_step52 S d u m r =
        (if m = r then f4_row_eval S s t row m else 0) +
        u * (f4_row_eval S s t row m * f4_D52 S d m r) -
        (u * u) * (f4_row_eval S s t row m * (f4_D52 S d * f4_D52 S d) m r) := by
      intro m; dsimp only [f4_step52]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]
    ring
  rw [hstep_exp]
  push_cast; ring

 

def f4_D3_zero_ok : Bool :=
  (List.finRange 48).all (fun d =>
    (List.finRange 52).all (fun l =>
      (f4_row_mul_D d 0 0 1 (f4_row_mul_D d 0 0 1 (f4_row_mul_D d 0 0 1 [(l, (0, 0), 1)]))).isEmpty))

theorem f4_D3_zero_ok_true : f4_D3_zero_ok = true := by decide

theorem f4_D52_cube_zero {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (d : Fin 48) :
    f4_D52 S d * f4_D52 S d * f4_D52 S d = 0 := by
  have hok := f4_D3_zero_ok_true
  dsimp only [f4_D3_zero_ok] at hok
  rw [List.all_eq_true] at hok
  ext l r
  have hd := hok d (List.mem_finRange d); rw [List.all_eq_true] at hd
  have hl := hd l (List.mem_finRange l)
  rw [List.isEmpty_iff] at hl
  have hev : f4_row_eval S (1 : S) (1 : S)
      (f4_row_mul_D d 0 0 1 (f4_row_mul_D d 0 0 1 (f4_row_mul_D d 0 0 1 [(l, (0, 0), 1)]))) r = 0 := by
    rw [hl]; rfl
  have hev1 : ∀ r1 : Fin 52, f4_row_eval S (1 : S) (1 : S) (f4_row_mul_D d 0 0 1 [(l, (0, 0), 1)]) r1 =
      f4_D52 S d l r1 := by
    intro r1; rw [f4_row_mul_D_eval h3]; simp [f4_row_eval]
  have hev2 : ∀ r2 : Fin 52, f4_row_eval S (1 : S) (1 : S)
      (f4_row_mul_D d 0 0 1 (f4_row_mul_D d 0 0 1 [(l, (0, 0), 1)])) r2 =
      (f4_D52 S d * f4_D52 S d) l r2 := by
    intro r2; rw [f4_row_mul_D_eval h3]
    have h11 : ((1 : ℤ) : S) * (1 : S) ^ 0 * (1 : S) ^ 0 = 1 := by norm_num
    rw [h11, one_mul]; simp_rw [hev1]; rfl
  have hev3 : f4_row_eval S (1 : S) (1 : S)
      (f4_row_mul_D d 0 0 1 (f4_row_mul_D d 0 0 1 (f4_row_mul_D d 0 0 1 [(l, (0, 0), 1)]))) r =
      (f4_D52 S d * f4_D52 S d * f4_D52 S d) l r := by
    rw [f4_row_mul_D_eval h3]
    have h11 : ((1 : ℤ) : S) * (1 : S) ^ 0 * (1 : S) ^ 0 = 1 := by norm_num
    rw [h11, one_mul]; simp_rw [hev2]; rfl
  rw [hev3] at hev
  exact hev

theorem f4_step52_zero (S : Type*) [CommRing S] (d : Fin 48) :
    f4_step52 S d 0 = 1 := by
  dsimp [f4_step52]; simp

theorem f4_step52_add {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (d : Fin 48) (s t : S) :
    f4_step52 S d s * f4_step52 S d t = f4_step52 S d (s + t) := by
  dsimp only [f4_step52]
  set D := f4_D52 S d
  have hD3 : D * D * D = 0 := f4_D52_cube_zero h3 d
  have hD3' : D * (D * D) = 0 := by rw [← Matrix.mul_assoc, hD3]
  have hD4 : (D * D) * (D * D) = 0 := by rw [← Matrix.mul_assoc, hD3, Matrix.zero_mul]
  ext l r
  have expand : ((1 + s • D - (s ^ 2) • (D * D)) * (1 + t • D - (t ^ 2) • (D * D))) =
      1 + (s + t) • D - ((t ^ 2 - s * t + s ^ 2) : S) • (D * D) := by
    simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      hD3, hD3', hD4, smul_zero, neg_zero, add_zero]
    ext a b
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [expand]
  have h3st : (t ^ 2 - s * t + s ^ 2 : S) = (s + t) ^ 2 := by
    calc t ^ 2 - s * t + s ^ 2 = (s + t) ^ 2 - (3 : S) * (s * t) := by ring
      _ = (s + t) ^ 2 := by rw [h3]; ring
  rw [h3st]

theorem f4_step52_mul_neg {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (d : Fin 48) (t : S) :
    f4_step52 S d t * f4_step52 S d (-t) = 1 := by
  rw [f4_step52_add h3, add_neg_cancel, f4_step52_zero]

 

def f4_comm_packed (k : ℕ) : ℕ :=
  (ite (k<315)
  (ite (k<217)
  (ite (k<145)
  (ite (k<120) (ite (k<74) (ite (k<49) (ite (k=24) 278 0) (ite (k=49) 1124694 0)) (ite (k<98) (ite (k=74) 406 0) (ite (k=98) 1757653 0))) (ite (k<123) (ite (k<121) (ite (k=120) 470 0) (ite (k=121) 533 0)) (ite (k<124) (ite (k=123) 2017877 0) (ite (k=124) 662 0))))
  (ite (k<172) (ite (k<169) (ite (k<148) (ite (k=145) 1649238 0) (ite (k=148) 2173654 0)) (ite (k<171) (ite (k=169) 662 0) (ite (k=171) 2411221 0))) (ite (k<195) (ite (k<192) (ite (k=172) 853 0) (ite (k=192) 1780374 0)) (ite (k<198) (ite (k=195) 789 0) (ite (k<216) (ite (k=198) 981 0) (ite (k=216) 726 0))))))
  (ite (k<265)
  (ite (k<240) (ite (k<221) (ite (k<220) (ite (k=217) 789 0) (ite (k=220) 918 0)) (ite (k<223) (ite (k=221) 982 0) (ite (k=223) 1109 0))) (ite (k<246) (ite (k<243) (ite (k=240) 853 0) (ite (k=243) 2804629 0)) (ite (k<249) (ite (k=246) 2935893 0) (ite (k=249) 1237 0))))
  (ite (k<272) (ite (k<269) (ite (k<268) (ite (k=265) 918 0) (ite (k=268) 1045 0)) (ite (k<271) (ite (k=269) 1109 0) (ite (k=271) 1174 0))) (ite (k<288) (ite (k<274) (ite (k=272) 3067093 0) (ite (k=274) 1301 0)) (ite (k<290) (ite (k=288) 2173846 0) (ite (k<295) (ite (k=290) 982 0) (ite (k=295) 2962645 0)))))))
  (ite (k<409)
  (ite (k<346)
  (ite (k<336) (ite (k<321) (ite (k<318) (ite (k=315) 1045 0) (ite (k=318) 1173 0)) (ite (k<324) (ite (k=321) 3093781 0) (ite (k=324) 1365 0))) (ite (k<341) (ite (k<338) (ite (k=336) 1045 0) (ite (k=338) 3066966 0)) (ite (k<343) (ite (k=341) 1238 0) (ite (k=343) 1301 0))))
  (ite (k<386) (ite (k<364) (ite (k<360) (ite (k=346) 1366 0) (ite (k=360) 2436182 0)) (ite (k<373) (ite (k=364) 2829525 0) (ite (k=373) 1430 0))) (ite (k<392) (ite (k<389) (ite (k=386) 1174 0) (ite (k=389) 2962710 0)) (ite (k<399) (ite (k=392) 1366 0) (ite (k<408) (ite (k=399) 1494 0) (ite (k=408) 1173 0))))))
  (ite (k<460)
  (ite (k<433) (ite (k<418) (ite (k<412) (ite (k=409) 1238 0) (ite (k=412) 1301 0)) (ite (k<422) (ite (k=418) 1430 0) (ite (k=422) 1493 0))) (ite (k<444) (ite (k<440) (ite (k=433) 2829590 0) (ite (k=440) 1430 0)) (ite (k<456) (ite (k=444) 1493 0) (ite (k=456) 1302 0))))
  (ite (k<485) (ite (k<467) (ite (k<463) (ite (k=460) 1366 0) (ite (k=463) 1429 0)) (ite (k<481) (ite (k=467) 1494 0) (ite (k=481) 1365 0))) (ite (k<506) (ite (k<489) (ite (k=485) 1430 0) (ite (k=489) 1493 0)) (ite (k<510) (ite (k=506) 1430 0) (ite (k<531) (ite (k=510) 1493 0) (ite (k=531) 1494 0))))))))

def f4_unpack_comm1 (u : ℕ) : List (Fin 24 × ℕ × ℕ × ℤ) :=
  if u % 4 = 0 then []
  else [(⟨(u / 64) % 24, Nat.mod_lt _ (by decide)⟩, (u / 4) % 4, (u / 16) % 4, ((u % 4 : ℕ) : ℤ))]

def f4_comm_list (j im : Fin 24) : List (Fin 24 × ℕ × ℕ × ℤ) :=
  let p := f4_comm_packed (j.val * 24 + im.val)
  f4_unpack_comm1 (p % 2048) ++ f4_unpack_comm1 (p / 2048)

def f4_comm_prod (S : Type*) [CommRing S] (s t : S) :
    List (Fin 24 × ℕ × ℕ × ℤ) → Matrix (Fin 52) (Fin 52) S
  | [] => 1
  | (k_idx, a, b, c) :: rest =>
      f4_step_pos S k_idx ((c : S) * s ^ a * t ^ b) * f4_comm_prod S s t rest

def f4_row_mul_comm_list : List (Fin 24 × ℕ × ℕ × ℤ) → f4_RowST → f4_RowST
  | [], row => row
  | (k_idx, a, b, c) :: rest, row =>
      f4_row_mul_comm_list rest (f4_row_mul_step ⟨k_idx.val, by omega⟩ a b c row)

theorem f4_row_mul_comm_list_eval {S : Type*} [CommRing S] (h3 : (3 : S) = 0) (s t : S) :
    ∀ (cs : List (Fin 24 × ℕ × ℕ × ℤ)) (row : f4_RowST) (r : Fin 52),
      f4_row_eval S s t (f4_row_mul_comm_list cs row) r =
        ∑ m : Fin 52, f4_row_eval S s t row m * f4_comm_prod S s t cs m r
  | [], row, r => by simp [f4_row_mul_comm_list, f4_comm_prod, Matrix.one_apply]
  | (k_idx, a, b, c) :: rest, row, r => by
      dsimp only [f4_row_mul_comm_list, f4_comm_prod, f4_step_pos]
      rw [f4_row_mul_comm_list_eval h3 s t rest]
      simp_rw [f4_row_mul_step_eval h3 s t, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro m2 _
      ring

theorem f4_step52_comm_of_D_comm {S : Type*} [CommRing S] (d1 d2 : Fin 48)
    (hcomm : f4_D52 S d1 * f4_D52 S d2 = f4_D52 S d2 * f4_D52 S d1) (s t : S) :
    f4_step52 S d1 s * f4_step52 S d2 t = f4_step52 S d2 t * f4_step52 S d1 s := by
  dsimp only [f4_step52]
  set A := f4_D52 S d1
  set B := f4_D52 S d2
  have hAAB : A * A * B = B * (A * A) := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have hABB : A * (B * B) = B * B * A := by
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hAABB : A * A * (B * B) = B * B * (A * A) := by
    rw [← Matrix.mul_assoc (A * A), hAAB, Matrix.mul_assoc B (A * A) B, hAAB,
        ← Matrix.mul_assoc B B (A * A)]
  simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    hcomm, hAAB, hABB, hAABB]
  ext a b
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

def f4_D_cart_packed (i : Fin 24) : ℕ :=
  (ite (i.val<12) (ite (i.val<6) (ite (i.val<3) (ite (i.val<1) 27016 (ite (i.val<2) 38552 35433)) (ite (i.val<4) 34966 (ite (i.val<5) 30616 39033))) (ite (i.val<9) (ite (i.val<7) 35447 (ite (i.val<8) 31097 42633)) (ite (i.val<10) 39047 (ite (i.val<11) 34697 31111)))) (ite (i.val<18) (ite (i.val<15) (ite (i.val<13) 42647 (ite (i.val<14) 26761 34711)) (ite (i.val<16) 43128 (ite (i.val<17) 26775 35192))) (ite (i.val<21) (ite (i.val<19) 27256 (ite (i.val<20) 38792 30856)) (ite (i.val<22) 34456 (ite (i.val<23) 34937 34951)))))

def f4_D_pos_fast_packed (k : ℕ) : ℕ :=
  (ite (k<610)
  (ite (k<319)
  (ite (k<169)
  (ite (k<75)
  (ite (k<37)
  (ite (k<20) (ite (k<14) (ite (k<8) (ite (k=3) 457 0) (ite (k<11) (ite (k=8) 89 0) (ite (k=11) 153 0))) (ite (k<17) (ite (k<15) (ite (k=14) 201 0) (ite (k=15) 217 0)) (ite (k<18) (ite (k=17) 234 0) (ite (k=18) 265 0)))) (ite (k<24) (ite (k<21) (ite (k=20) 298 0) (ite (k<22) (ite (k=21) 313 0) (ite (k=22) 346 0))) (ite (k<33) (ite (k<29) (ite (k=24) 377 0) (ite (k=29) 519 0)) (ite (k<36) (ite (k=33) 567 0) (ite (k=36) 614 0)))))
  (ite (k<54) (ite (k<42) (ite (k<38) (ite (k=37) 631 0) (ite (k<40) (ite (k=38) 663 0) (ite (k=40) 678 0))) (ite (k<45) (ite (k<43) (ite (k=42) 711 0) (ite (k=43) 726 0)) (ite (k<47) (ite (k=45) 743 0) (ite (k=47) 775 0)))) (ite (k<65) (ite (k<61) (ite (k<60) (ite (k=54) 473 0) (ite (k=60) 71 0)) (ite (k<64) (ite (k=61) 105 0) (ite (k=64) 154 0))) (ite (k<68) (ite (k<66) (ite (k=65) 169 0) (ite (k=66) 185 0)) (ite (k<70) (ite (k=68) 218 0) (ite (k=70) 249 0))))))
  (ite (k<114)
  (ite (k<87) (ite (k<80) (ite (k<76) (ite (k=75) 345 0) (ite (k<77) (ite (k=76) 361 0) (ite (k=77) 394 0))) (ite (k<85) (ite (k<82) (ite (k=80) 521 0) (ite (k=82) 534 0)) (ite (k<86) (ite (k=85) 583 0) (ite (k=86) 598 0)))) (ite (k<98) (ite (k<91) (ite (k<89) (ite (k=87) 615 0) (ite (k=89) 647 0)) (ite (k<97) (ite (k=91) 679 0) (ite (k=97) 759 0))) (ite (k<105) (ite (k<100) (ite (k=98) 774 0) (ite (k=100) 791 0)) (ite (k<113) (ite (k=105) 489 0) (ite (k=113) 87 0)))))
  (ite (k<135) (ite (k<125) (ite (k<115) (ite (k=114) 121 0) (ite (k<123) (ite (k=115) 135 0) (ite (k=123) 265 0))) (ite (k<130) (ite (k<126) (ite (k=125) 297 0) (ite (k=126) 329 0)) (ite (k<133) (ite (k=130) 409 0) (ite (k=133) 537 0)))) (ite (k<148) (ite (k<144) (ite (k<136) (ite (k=135) 551 0) (ite (k=136) 569 0)) (ite (k<146) (ite (k=144) 695 0) (ite (k=146) 727 0))) (ite (k<156) (ite (k<153) (ite (k=148) 743 0) (ite (k=153) 807 0)) (ite (k<166) (ite (k=156) 505 0) (ite (k=166) 103 0)))))))
  (ite (k<245)
  (ite (k<212)
  (ite (k<189) (ite (k<174) (ite (k<171) (ite (k=169) 151 0) (ite (k<172) (ite (k=171) 183 0) (ite (k=172) 199 0))) (ite (k<183) (ite (k<176) (ite (k=174) 231 0) (ite (k=176) 279 0)) (ite (k<186) (ite (k=183) 425 0) (ite (k=186) 553 0)))) (ite (k<197) (ite (k<192) (ite (k<191) (ite (k=189) 601 0) (ite (k=191) 633 0)) (ite (k<194) (ite (k=192) 649 0) (ite (k=194) 681 0))) (ite (k<210) (ite (k<206) (ite (k=197) 713 0) (ite (k=206) 823 0)) (ite (k<211) (ite (k=210) 521 0) (ite (k=211) 521 0)))))
  (ite (k<228) (ite (k<222) (ite (k<213) (ite (k=212) 473 0) (ite (k<219) (ite (k=213) 455 0) (ite (k=219) 105 0))) (ite (k<225) (ite (k<223) (ite (k=222) 153 0) (ite (k=223) 169 0)) (ite (k<226) (ite (k=225) 186 0) (ite (k=226) 217 0)))) (ite (k<238) (ite (k<232) (ite (k<231) (ite (k=228) 250 0) (ite (k=231) 311 0)) (ite (k<233) (ite (k=232) 343 0) (ite (k=233) 374 0))) (ite (k<242) (ite (k<241) (ite (k=238) 566 0) (ite (k=241) 615 0)) (ite (k<243) (ite (k=242) 630 0) (ite (k=243) 663 0))))))
  (ite (k<283)
  (ite (k<265) (ite (k<253) (ite (k<247) (ite (k=245) 679 0) (ite (k<251) (ite (k=247) 711 0) (ite (k=251) 762 0))) (ite (k<261) (ite (k<255) (ite (k=253) 777 0) (ite (k=255) 793 0)) (ite (k<262) (ite (k=261) 538 0) (ite (k=262) 537 0)))) (ite (k<273) (ite (k<271) (ite (k<266) (ite (k=265) 489 0) (ite (k=266) 470 0)) (ite (k<272) (ite (k=271) 71 0) (ite (k=272) 86 0))) (ite (k<279) (ite (k<274) (ite (k=273) 121 0) (ite (k=274) 135 0)) (ite (k<281) (ite (k=279) 214 0) (ite (k=281) 247 0)))))
  (ite (k<297) (ite (k<288) (ite (k<284) (ite (k=283) 297 0) (ite (k<286) (ite (k=284) 329 0) (ite (k=286) 390 0))) (ite (k<291) (ite (k<289) (ite (k=288) 569 0) (ite (k=289) 585 0)) (ite (k<292) (ite (k=291) 598 0) (ite (k=292) 617 0)))) (ite (k<308) (ite (k<302) (ite (k<299) (ite (k=297) 697 0) (ite (k=299) 729 0)) (ite (k<304) (ite (k=302) 759 0) (ite (k=304) 774 0))) (ite (k<313) (ite (k<312) (ite (k=308) 809 0) (ite (k=312) 553 0)) (ite (k<318) (ite (k=313) 553 0) (ite (k=318) 505 0))))))))
  (ite (k<484)
  (ite (k<396)
  (ite (k<367)
  (ite (k<341) (ite (k<331) (ite (k<325) (ite (k=319) 487 0) (ite (k<327) (ite (k=325) 87 0) (ite (k=327) 135 0))) (ite (k<334) (ite (k<333) (ite (k=331) 199 0) (ite (k=333) 231 0)) (ite (k<339) (ite (k=334) 279 0) (ite (k=339) 407 0)))) (ite (k<353) (ite (k<348) (ite (k<344) (ite (k=341) 601 0) (ite (k=344) 633 0)) (ite (k<350) (ite (k=348) 697 0) (ite (k=350) 729 0))) (ite (k<365) (ite (k<361) (ite (k=353) 745 0) (ite (k=361) 825 0)) (ite (k<366) (ite (k=365) 570 0) (ite (k=366) 569 0)))))
  (ite (k<381) (ite (k<372) (ite (k<368) (ite (k=367) 569 0) (ite (k<370) (ite (k=368) 537 0) (ite (k=370) 518 0))) (ite (k<378) (ite (k<373) (ite (k=372) 489 0) (ite (k=373) 455 0)) (ite (k<379) (ite (k=378) 87 0) (ite (k=379) 121 0)))) (ite (k<388) (ite (k<386) (ite (k<385) (ite (k=381) 134 0) (ite (k=385) 215 0)) (ite (k<387) (ite (k=386) 246 0) (ite (k=387) 263 0))) (ite (k<393) (ite (k<390) (ite (k=388) 295 0) (ite (k=390) 378 0)) (ite (k<395) (ite (k=393) 617 0) (ite (k=395) 630 0))))))
  (ite (k<442)
  (ite (k<418) (ite (k<404) (ite (k<401) (ite (k=396) 665 0) (ite (k<403) (ite (k=401) 729 0) (ite (k=403) 745 0))) (ite (k<411) (ite (k<406) (ite (k=404) 762 0) (ite (k=406) 777 0)) (ite (k<417) (ite (k=411) 807 0) (ite (k=417) 585 0)))) (ite (k<432) (ite (k<425) (ite (k<421) (ite (k=418) 585 0) (ite (k=421) 537 0)) (ite (k<430) (ite (k=425) 471 0) (ite (k=430) 71 0))) (ite (k<439) (ite (k<435) (ite (k=432) 121 0) (ite (k=435) 169 0)) (ite (k<441) (ite (k=439) 247 0) (ite (k=441) 329 0)))))
  (ite (k<468) (ite (k<450) (ite (k<444) (ite (k=442) 361 0) (ite (k<447) (ite (k=444) 617 0) (ite (k=447) 647 0))) (ite (k<460) (ite (k<455) (ite (k=450) 695 0) (ite (k=455) 761 0)) (ite (k<462) (ite (k=460) 791 0) (ite (k=462) 807 0)))) (ite (k<475) (ite (k<470) (ite (k<469) (ite (k=468) 602 0) (ite (k=469) 602 0)) (ite (k<473) (ite (k=470) 601 0) (ite (k=473) 553 0))) (ite (k<478) (ite (k<477) (ite (k=475) 534 0) (ite (k=477) 505 0)) (ite (k<483) (ite (k=478) 470 0) (ite (k=483) 71 0)))))))
  (ite (k<546)
  (ite (k<521)
  (ite (k<496) (ite (k<489) (ite (k<486) (ite (k=484) 86 0) (ite (k<487) (ite (k=486) 135 0) (ite (k=487) 154 0))) (ite (k<492) (ite (k<491) (ite (k=489) 185 0) (ite (k=491) 231 0)) (ite (k<495) (ite (k=492) 279 0) (ite (k=495) 394 0)))) (ite (k<503) (ite (k<500) (ite (k<497) (ite (k=496) 633 0) (ite (k=497) 649 0)) (ite (k<501) (ite (k=500) 681 0) (ite (k=501) 695 0))) (ite (k<509) (ite (k<506) (ite (k=503) 727 0) (ite (k=506) 761 0)) (ite (k<516) (ite (k=509) 778 0) (ite (k=516) 823 0)))))
  (ite (k<531) (ite (k<524) (ite (k<522) (ite (k=521) 618 0) (ite (k<523) (ite (k=522) 618 0) (ite (k=523) 617 0))) (ite (k<528) (ite (k<525) (ite (k=524) 585 0) (ite (k=525) 569 0)) (ite (k<529) (ite (k=528) 537 0) (ite (k=529) 519 0)))) (ite (k<541) (ite (k<537) (ite (k<532) (ite (k=531) 471 0) (ite (k=532) 454 0)) (ite (k<538) (ite (k=537) 70 0) (ite (k=538) 121 0))) (ite (k<544) (ite (k<543) (ite (k=541) 169 0) (ite (k=543) 217 0)) (ite (k<545) (ite (k=544) 247 0) (ite (k=545) 294 0))))))
  (ite (k<582)
  (ite (k<565) (ite (k<554) (ite (k<548) (ite (k=546) 342 0) (ite (k<551) (ite (k=548) 665 0) (ite (k=551) 678 0))) (ite (k<559) (ite (k<557) (ite (k=554) 726 0) (ite (k=557) 759 0)) (ite (k<562) (ite (k=559) 777 0) (ite (k=562) 793 0)))) (ite (k<575) (ite (k<573) (ite (k<572) (ite (k=565) 809 0) (ite (k=572) 634 0)) (ite (k<574) (ite (k=573) 634 0) (ite (k=574) 633 0))) (ite (k<579) (ite (k<576) (ite (k=575) 633 0) (ite (k=576) 601 0)) (ite (k<580) (ite (k=579) 566 0) (ite (k=580) 553 0)))))
  (ite (k<595) (ite (k<590) (ite (k<583) (ite (k=582) 518 0) (ite (k<585) (ite (k=583) 505 0) (ite (k=585) 455 0))) (ite (k<593) (ite (k<592) (ite (k=590) 87 0) (ite (k=592) 134 0)) (ite (k<594) (ite (k=593) 153 0) (ite (k=594) 186 0)))) (ite (k<604) (ite (k<599) (ite (k<596) (ite (k=595) 201 0) (ite (k=596) 233 0)) (ite (k<601) (ite (k=599) 374 0) (ite (k=601) 681 0))) (ite (k<607) (ite (k<605) (ite (k=604) 713 0) (ite (k=605) 727 0)) (ite (k<608) (ite (k=607) 743 0) (ite (k=608) 758 0)))))))))
  (ite (k<936)
  (ite (k<773)
  (ite (k<701)
  (ite (k<652)
  (ite (k<636) (ite (k<625) (ite (k<619) (ite (k=610) 775 0) (ite (k<624) (ite (k=619) 825 0) (ite (k=624) 649 0))) (ite (k<629) (ite (k<626) (ite (k=625) 649 0) (ite (k=626) 649 0)) (ite (k<631) (ite (k=629) 601 0) (ite (k=631) 583 0)))) (ite (k<643) (ite (k<637) (ite (k=636) 505 0) (ite (k<642) (ite (k=637) 471 0) (ite (k=642) 71 0))) (ite (k<649) (ite (k<647) (ite (k=643) 103 0) (ite (k=647) 185 0)) (ite (k<651) (ite (k=649) 279 0) (ite (k=651) 359 0)))))
  (ite (k<679) (ite (k<665) (ite (k<654) (ite (k=652) 681 0) (ite (k<659) (ite (k=654) 697 0) (ite (k=659) 759 0))) (ite (k<677) (ite (k<670) (ite (k=665) 793 0) (ite (k=670) 825 0)) (ite (k<678) (ite (k=677) 665 0) (ite (k=678) 665 0)))) (ite (k<690) (ite (k<684) (ite (k<680) (ite (k=679) 665 0) (ite (k=680) 617 0)) (ite (k<687) (ite (k=684) 569 0) (ite (k=687) 519 0))) (ite (k<698) (ite (k<696) (ite (k=690) 455 0) (ite (k=696) 121 0)) (ite (k<700) (ite (k=698) 169 0) (ite (k=700) 217 0))))))
  (ite (k<741)
  (ite (k<728) (ite (k<710) (ite (k<702) (ite (k=701) 265 0) (ite (k<707) (ite (k=702) 313 0) (ite (k=707) 711 0))) (ite (k<716) (ite (k<713) (ite (k=710) 743 0) (ite (k=713) 775 0)) (ite (k<719) (ite (k=716) 791 0) (ite (k=719) 807 0)))) (ite (k<732) (ite (k<730) (ite (k<729) (ite (k=728) 682 0) (ite (k=729) 682 0)) (ite (k<731) (ite (k=730) 682 0) (ite (k=731) 681 0))) (ite (k<735) (ite (k<733) (ite (k=732) 649 0) (ite (k=733) 633 0)) (ite (k<736) (ite (k=735) 614 0) (ite (k=736) 601 0)))))
  (ite (k<752) (ite (k<744) (ite (k<742) (ite (k=741) 519 0) (ite (k<743) (ite (k=742) 505 0) (ite (k=743) 471 0))) (ite (k<749) (ite (k<748) (ite (k=744) 454 0) (ite (k=748) 70 0)) (ite (k<751) (ite (k=749) 103 0) (ite (k=751) 151 0)))) (ite (k<758) (ite (k<755) (ite (k<753) (ite (k=752) 185 0) (ite (k=753) 234 0)) (ite (k<756) (ite (k=755) 346 0) (ite (k=756) 713 0))) (ite (k<763) (ite (k<761) (ite (k=758) 730 0) (ite (k=761) 761 0)) (ite (k<766) (ite (k=763) 775 0) (ite (k=766) 791 0)))))))
  (ite (k<857)
  (ite (k<812)
  (ite (k<792) (ite (k<782) (ite (k<780) (ite (k=773) 823 0) (ite (k<781) (ite (k=780) 697 0) (ite (k=781) 698 0))) (ite (k<789) (ite (k<786) (ite (k=782) 697 0) (ite (k=786) 649 0)) (ite (k<790) (ite (k=789) 599 0) (ite (k=790) 583 0)))) (ite (k<803) (ite (k<796) (ite (k<793) (ite (k=792) 553 0) (ite (k=793) 537 0)) (ite (k<801) (ite (k=796) 487 0) (ite (k=801) 71 0))) (ite (k<807) (ite (k<806) (ite (k=803) 137 0) (ite (k=806) 279 0)) (ite (k<808) (ite (k=807) 329 0) (ite (k=808) 729 0)))))
  (ite (k<836) (ite (k<832) (ite (k<821) (ite (k=812) 759 0) (ite (k<824) (ite (k=821) 809 0) (ite (k=824) 823 0))) (ite (k<834) (ite (k<833) (ite (k=832) 713 0) (ite (k=833) 713 0)) (ite (k<835) (ite (k=834) 713 0) (ite (k=835) 713 0)))) (ite (k<849) (ite (k<840) (ite (k<839) (ite (k=836) 681 0) (ite (k=839) 663 0)) (ite (k<847) (ite (k=840) 633 0) (ite (k=847) 519 0))) (ite (k<854) (ite (k<850) (ite (k=849) 505 0) (ite (k=850) 455 0)) (ite (k<856) (ite (k=854) 103 0) (ite (k=856) 151 0))))))
  (ite (k<897)
  (ite (k<885) (ite (k<865) (ite (k<859) (ite (k=857) 199 0) (ite (k<862) (ite (k=859) 311 0) (ite (k=862) 745 0))) (ite (k<875) (ite (k<868) (ite (k=865) 777 0) (ite (k=868) 793 0)) (ite (k<884) (ite (k=875) 825 0) (ite (k=884) 730 0)))) (ite (k<890) (ite (k<887) (ite (k<886) (ite (k=885) 732 0) (ite (k=886) 730 0)) (ite (k<888) (ite (k=887) 729 0) (ite (k=888) 697 0))) (ite (k<894) (ite (k<893) (ite (k=890) 682 0) (ite (k=893) 631 0)) (ite (k<895) (ite (k=894) 614 0) (ite (k=895) 599 0)))))
  (ite (k<908) (ite (k<902) (ite (k<898) (ite (k=897) 569 0) (ite (k<899) (ite (k=898) 553 0) (ite (k=899) 537 0))) (ite (k<906) (ite (k<903) (ite (k=902) 487 0) (ite (k=903) 454 0)) (ite (k<907) (ite (k=906) 70 0) (ite (k=907) 87 0)))) (ite (k<913) (ite (k<911) (ite (k<910) (ite (k=908) 137 0) (ite (k=910) 234 0)) (ite (k<912) (ite (k=911) 294 0) (ite (k=912) 745 0))) (ite (k<922) (ite (k<916) (ite (k=913) 761 0) (ite (k=916) 775 0)) (ite (k<926) (ite (k=922) 807 0) (ite (k=926) 825 0))))))))
  (ite (k<1065)
  (ite (k<1004)
  (ite (k<965)
  (ite (k<947) (ite (k<939) (ite (k<937) (ite (k=936) 745 0) (ite (k<938) (ite (k=937) 746 0) (ite (k=938) 745 0))) (ite (k<942) (ite (k<940) (ite (k=939) 745 0) (ite (k=940) 729 0)) (ite (k<946) (ite (k=942) 713 0) (ite (k=946) 663 0)))) (ite (k<957) (ite (k<953) (ite (k<951) (ite (k=947) 631 0) (ite (k=951) 569 0)) (ite (k<956) (ite (k=953) 553 0) (ite (k=956) 487 0))) (ite (k<962) (ite (k<960) (ite (k=957) 455 0) (ite (k=960) 87 0)) (ite (k<963) (ite (k=962) 199 0) (ite (k=963) 265 0)))))
  (ite (k<993) (ite (k<988) (ite (k<972) (ite (k=965) 777 0) (ite (k<976) (ite (k=972) 809 0) (ite (k=976) 823 0))) (ite (k<990) (ite (k<989) (ite (k=988) 762 0) (ite (k=989) 764 0)) (ite (k<991) (ite (k=990) 763 0) (ite (k=991) 761 0)))) (ite (k<1000) (ite (k<997) (ite (k<996) (ite (k=993) 729 0) (ite (k=996) 695 0)) (ite (k<999) (ite (k=997) 681 0) (ite (k=999) 647 0))) (ite (k<1002) (ite (k<1001) (ite (k=1000) 630 0) (ite (k=1001) 615 0)) (ite (k<1003) (ite (k=1002) 601 0) (ite (k=1003) 585 0))))))
  (ite (k<1043)
  (ite (k<1015) (ite (k<1009) (ite (k<1006) (ite (k=1004) 570 0) (ite (k<1007) (ite (k=1006) 535 0) (ite (k=1007) 522 0))) (ite (k<1013) (ite (k<1012) (ite (k=1009) 471 0) (ite (k=1012) 71 0)) (ite (k<1014) (ite (k=1013) 138 0) (ite (k=1014) 182 0)))) (ite (k<1027) (ite (k<1020) (ite (k<1016) (ite (k=1015) 250 0) (ite (k=1016) 777 0)) (ite (k<1023) (ite (k=1020) 791 0) (ite (k=1023) 809 0))) (ite (k<1041) (ite (k<1040) (ite (k=1027) 823 0) (ite (k=1040) 778 0)) (ite (k<1042) (ite (k=1041) 780 0) (ite (k=1042) 779 0)))))
  (ite (k<1054) (ite (k<1048) (ite (k<1044) (ite (k=1043) 778 0) (ite (k<1045) (ite (k=1044) 761 0) (ite (k=1045) 745 0))) (ite (k<1051) (ite (k<1049) (ite (k=1048) 727 0) (ite (k=1049) 713 0)) (ite (k<1053) (ite (k=1051) 679 0) (ite (k=1053) 663 0)))) (ite (k<1060) (ite (k<1057) (ite (k<1055) (ite (k=1054) 631 0) (ite (k=1055) 617 0)) (ite (k<1058) (ite (k=1057) 602 0) (ite (k=1058) 569 0))) (ite (k<1062) (ite (k<1061) (ite (k=1060) 534 0) (ite (k=1061) 521 0)) (ite (k<1063) (ite (k=1062) 470 0) (ite (k=1063) 455 0)))))))
  (ite (k<1155)
  (ite (k<1109)
  (ite (k<1093) (ite (k<1069) (ite (k<1066) (ite (k=1065) 86 0) (ite (k<1067) (ite (k=1066) 154 0) (ite (k=1067) 214 0))) (ite (k<1077) (ite (k<1073) (ite (k=1069) 793 0) (ite (k=1073) 807 0)) (ite (k<1092) (ite (k=1077) 825 0) (ite (k=1092) 793 0)))) (ite (k<1100) (ite (k<1095) (ite (k<1094) (ite (k=1093) 794 0) (ite (k=1094) 794 0)) (ite (k<1097) (ite (k=1095) 793 0) (ite (k=1097) 777 0))) (ite (k<1106) (ite (k<1104) (ite (k=1100) 759 0) (ite (k=1104) 713 0)) (ite (k<1108) (ite (k=1106) 679 0) (ite (k=1108) 663 0)))))
  (ite (k<1122) (ite (k<1115) (ite (k<1110) (ite (k=1109) 649 0) (ite (k<1112) (ite (k=1110) 617 0) (ite (k=1112) 583 0))) (ite (k<1118) (ite (k<1116) (ite (k=1115) 521 0) (ite (k=1116) 471 0)) (ite (k<1119) (ite (k=1118) 103 0) (ite (k=1119) 169 0)))) (ite (k<1146) (ite (k<1144) (ite (k<1126) (ite (k=1122) 809 0) (ite (k=1126) 823 0)) (ite (k<1145) (ite (k=1144) 809 0) (ite (k=1145) 811 0))) (ite (k<1150) (ite (k<1147) (ite (k=1146) 810 0) (ite (k=1147) 809 0)) (ite (k<1153) (ite (k=1150) 793 0) (ite (k=1153) 775 0))))))
  (ite (k<1199)
  (ite (k<1167) (ite (k<1161) (ite (k<1156) (ite (k=1155) 761 0) (ite (k<1158) (ite (k=1156) 745 0) (ite (k=1158) 727 0))) (ite (k<1165) (ite (k<1163) (ite (k=1161) 697 0) (ite (k=1163) 663 0)) (ite (k<1166) (ite (k=1165) 617 0) (ite (k=1166) 583 0)))) (ite (k<1175) (ite (k<1169) (ite (k<1168) (ite (k=1167) 567 0) (ite (k=1168) 537 0)) (ite (k<1171) (ite (k=1169) 487 0) (ite (k=1171) 119 0))) (ite (k<1197) (ite (k<1196) (ite (k=1175) 825 0) (ite (k=1196) 826 0)) (ite (k<1198) (ite (k=1197) 827 0) (ite (k=1198) 826 0)))))
  (ite (k<1215) (ite (k<1209) (ite (k<1203) (ite (k=1199) 825 0) (ite (k<1206) (ite (k=1203) 809 0) (ite (k=1206) 791 0))) (ite (k<1212) (ite (k<1211) (ite (k=1209) 777 0) (ite (k=1211) 759 0)) (ite (k<1214) (ite (k=1212) 743 0) (ite (k=1214) 729 0)))) (ite (k<1219) (ite (k<1217) (ite (k<1216) (ite (k=1215) 713 0) (ite (k=1216) 695 0)) (ite (k<1218) (ite (k=1217) 679 0) (ite (k=1218) 649 0))) (ite (k<1221) (ite (k<1220) (ite (k=1219) 633 0) (ite (k=1220) 599 0)) (ite (k<1222) (ite (k=1221) 553 0) (ite (k=1222) 503 0))))))))))

def f4_D_pos_fast (i : Fin 24) (l : Fin 52) : List (Fin 52 × ℤ) :=
  if l.val = 4 + i.val then
    let p := f4_D_cart_packed i
    ([ (⟨0, by decide⟩, ((p % 16 : ℕ) : ℤ) - 8),
       (⟨1, by decide⟩, (((p / 16) % 16 : ℕ) : ℤ) - 8),
       (⟨2, by decide⟩, (((p / 256) % 16 : ℕ) : ℤ) - 8),
       (⟨3, by decide⟩, (((p / 4096) % 16 : ℕ) : ℤ) - 8) ] : List (Fin 52 × ℤ)).filter (fun x => x.2 ≠ 0)
  else
    let p := f4_D_pos_fast_packed (i.val * 52 + l.val)
    if p = 0 then []
    else [(⟨(p / 16) % 52, Nat.mod_lt _ (by decide)⟩, ((p % 16 : ℕ) : ℤ) - 8)]

theorem f4_D_pos_fast_eq : ∀ (i : Fin 24) (l : Fin 52),
    f4_D_pos_fast i l = f4_D_row ⟨i.val, by omega⟩ l := by decide

def f4_row_mul_D_pos (i : Fin 24) (as at_ : ℕ) (cm : ℤ) : f4_RowST → f4_RowST
  | [] => []
  | (m, (es, et), c) :: rest =>
      f4_row_ins_Dcols (es + as) (et + at_) (cm * c) (f4_D_pos_fast i m)
        (f4_row_mul_D_pos i as at_ cm rest)

theorem f4_row_mul_D_pos_eq (i : Fin 24) (as at_ : ℕ) (cm : ℤ) :
    ∀ row : f4_RowST, f4_row_mul_D_pos i as at_ cm row = f4_row_mul_D ⟨i.val, by omega⟩ as at_ cm row
  | [] => rfl
  | (m, (es, et), c) :: rest => by
      dsimp only [f4_row_mul_D_pos, f4_row_mul_D]
      rw [f4_D_pos_fast_eq i m, f4_row_mul_D_pos_eq i as at_ cm rest]

def f4_row_mul_step_pos (i : Fin 24) (as at_ : ℕ) (cm : ℤ) (row : f4_RowST) : f4_RowST :=
  let d1 := f4_row_mul_D_pos i as at_ cm row
  let d2 := f4_row_mul_D_pos i as at_ cm d1
  f4_row_add_scaled (-1) d2 (f4_row_add_scaled 1 d1 row)

theorem f4_row_mul_step_pos_eq (i : Fin 24) (as at_ : ℕ) (cm : ℤ) (row : f4_RowST) :
    f4_row_mul_step_pos i as at_ cm row = f4_row_mul_step ⟨i.val, by omega⟩ as at_ cm row := by
  dsimp only [f4_row_mul_step_pos, f4_row_mul_step]
  rw [f4_row_mul_D_pos_eq, f4_row_mul_D_pos_eq]

def f4_row_mul_comm_pos : List (Fin 24 × ℕ × ℕ × ℤ) → f4_RowST → f4_RowST
  | [], row => row
  | (k_idx, a, b, c) :: rest, row =>
      f4_row_mul_comm_pos rest (f4_row_mul_step_pos k_idx a b c row)

theorem f4_row_mul_comm_pos_eq :
    ∀ (cs : List (Fin 24 × ℕ × ℕ × ℤ)) (row : f4_RowST),
      f4_row_mul_comm_pos cs row = f4_row_mul_comm_list cs row
  | [], _ => rfl
  | (k_idx, a, b, c) :: rest, row => by
      dsimp only [f4_row_mul_comm_pos, f4_row_mul_comm_list]
      rw [f4_row_mul_step_pos_eq, f4_row_mul_comm_pos_eq rest]

def f4_D_comm_all_ok : Bool :=
  (List.finRange 24).all (fun j =>
    (List.finRange 24).all (fun im =>
      if im.val < j.val ∧ f4_comm_packed (j.val * 24 + im.val) = 0 then
        (List.finRange 52).all (fun l =>
          let lhs := f4_row_mul_D_pos im 0 0 1 (f4_row_mul_D_pos j 0 0 1 [(l, (0, 0), 1)])
          let rhs := f4_row_mul_D_pos j 0 0 1 (f4_row_mul_D_pos im 0 0 1 [(l, (0, 0), 1)])
          (f4_row_add_scaled (-1) rhs lhs).isEmpty)
      else true))

theorem f4_D_comm_all_ok_true : f4_D_comm_all_ok = true := by decide

def f4_comm_nontriv_ok (j im : Fin 24) : Bool :=
  if im.val < j.val ∧ f4_comm_packed (j.val * 24 + im.val) ≠ 0 then
    let cs := f4_comm_list j im
    (List.finRange 52).all (fun l =>
      let lhs := f4_row_mul_step_pos im 0 1 1 (f4_row_mul_step_pos j 1 0 1 [(l, (0, 0), 1)])
      let rhs := f4_row_mul_comm_pos cs
        (f4_row_mul_step_pos j 1 0 1 (f4_row_mul_step_pos im 0 1 1 [(l, (0, 0), 1)]))
      (f4_row_add_scaled (-1) rhs lhs).isEmpty)
  else true

def f4_comm_nt_chunk (lo hi : ℕ) : Bool :=
  (List.finRange 24).all (fun j =>
    if lo ≤ j.val ∧ j.val < hi then
      (List.finRange 24).all (fun im => f4_comm_nontriv_ok j im)
    else true)

def f4_comm_nt_sub (jv lo_im hi_im : ℕ) : Bool :=
  if h : jv < 24 then
    let j : Fin 24 := ⟨jv, h⟩
    (List.finRange 24).all (fun im =>
      if lo_im ≤ im.val ∧ im.val < hi_im then f4_comm_nontriv_ok j im else true)
  else true

theorem f4_comm_nt_0a : f4_comm_nt_chunk 0 8 = true := by decide
theorem f4_comm_nt_0b : f4_comm_nt_chunk 8 12 = true := by decide
theorem f4_comm_nt_1a : f4_comm_nt_chunk 12 15 = true := by decide
theorem f4_comm_nt_1b : f4_comm_nt_chunk 15 17 = true := by decide
theorem f4_comm_nt_2a : f4_comm_nt_chunk 17 19 = true := by decide
theorem f4_comm_nt_2b1 : f4_comm_nt_chunk 19 20 = true := by decide
theorem f4_comm_nt_20a1 : f4_comm_nt_sub 20 0 5 = true := by decide
theorem f4_comm_nt_20a2 : f4_comm_nt_sub 20 5 10 = true := by decide
theorem f4_comm_nt_20b1 : f4_comm_nt_sub 20 10 12 = true := by decide
theorem f4_comm_nt_20b2 : f4_comm_nt_sub 20 12 15 = true := by decide
theorem f4_comm_nt_20c : f4_comm_nt_sub 20 15 24 = true := by decide
theorem f4_comm_nt_3 : f4_comm_nt_chunk 21 24 = true := by decide

theorem f4_comm_pos_eq {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (j im : Fin 24) (hlt : im.val < j.val) (s t : S) :
    f4_step_pos S j s * f4_step_pos S im t =
      f4_step_pos S im t * f4_step_pos S j s * f4_comm_prod S s t (f4_comm_list j im) := by
  by_cases hp0 : f4_comm_packed (j.val * 24 + im.val) = 0
  · have hcl_nil : f4_comm_list j im = [] := by
      dsimp [f4_comm_list, f4_unpack_comm1]; rw [hp0]; rfl
    rw [hcl_nil]; dsimp [f4_comm_prod]; rw [Matrix.mul_one]
    apply f4_step52_comm_of_D_comm
    have hok := f4_D_comm_all_ok_true
    dsimp only [f4_D_comm_all_ok] at hok; rw [List.all_eq_true] at hok
    have hj := hok j (List.mem_finRange j); rw [List.all_eq_true] at hj
    have him := hj im (List.mem_finRange im)
    rw [if_pos ⟨hlt, hp0⟩, List.all_eq_true] at him
    ext l r
    have hl := him l (List.mem_finRange l); rw [List.isEmpty_iff] at hl
    simp only [f4_row_mul_D_pos_eq] at hl
    have hev : f4_row_eval S (1 : S) (1 : S) (f4_row_add_scaled (-1)
        (f4_row_mul_D ⟨j.val, by omega⟩ 0 0 1 (f4_row_mul_D ⟨im.val, by omega⟩ 0 0 1 [(l, (0, 0), 1)]))
        (f4_row_mul_D ⟨im.val, by omega⟩ 0 0 1 (f4_row_mul_D ⟨j.val, by omega⟩ 0 0 1 [(l, (0, 0), 1)]))) r = 0 := by
      rw [hl]; rfl
    rw [f4_row_add_scaled_eval h3] at hev
    have hmul2 : ∀ (d1 d2 : Fin 48),
        f4_row_eval S (1 : S) (1 : S) (f4_row_mul_D d2 0 0 1 (f4_row_mul_D d1 0 0 1 [(l, (0, 0), 1)])) r =
          (f4_D52 S d1 * f4_D52 S d2) l r := by
      intro d1 d2; rw [f4_row_mul_D_eval h3]
      have h11 : ((1 : ℤ) : S) * (1 : S) ^ 0 * (1 : S) ^ 0 = 1 := by norm_num
      rw [h11, one_mul]
      have h1 : ∀ m : Fin 52, f4_row_eval S (1 : S) (1 : S) (f4_row_mul_D d1 0 0 1 [(l, (0, 0), 1)]) m =
          f4_D52 S d1 l m := by
        intro m; rw [f4_row_mul_D_eval h3]; simp [f4_row_eval]
      simp_rw [h1]; rfl
    rw [hmul2, hmul2] at hev; push_cast at hev; linear_combination hev
  · have hpair : f4_comm_nontriv_ok j im = true := by
      have hch : ∀ lo hi : ℕ, f4_comm_nt_chunk lo hi = true → lo ≤ j.val → j.val < hi →
          f4_comm_nontriv_ok j im = true := by
        intro lo hi hc hlo hhi
        dsimp only [f4_comm_nt_chunk] at hc; rw [List.all_eq_true] at hc
        have hj := hc j (List.mem_finRange j)
        rw [if_pos ⟨hlo, hhi⟩, List.all_eq_true] at hj
        exact hj im (List.mem_finRange im)
      by_cases h0 : j.val < 8; · exact hch 0 8 f4_comm_nt_0a (by omega) h0
      by_cases h1 : j.val < 12; · exact hch 8 12 f4_comm_nt_0b (by omega) h1
      by_cases h2a : j.val < 15; · exact hch 12 15 f4_comm_nt_1a (by omega) h2a
      by_cases h2 : j.val < 17; · exact hch 15 17 f4_comm_nt_1b (by omega) h2
      by_cases h3_lt : j.val < 19
      · exact hch 17 19 f4_comm_nt_2a (by omega) h3_lt
      · by_cases h4_lt : j.val < 20
        · exact hch 19 20 f4_comm_nt_2b1 (by omega) h4_lt
        · by_cases h5_lt : j.val < 21
          · have hj20 : j = ⟨20, by decide⟩ := by ext; dsimp; omega
            subst hj20
            by_cases him5 : im.val < 5
            · have hc := f4_comm_nt_20a1; dsimp only [f4_comm_nt_sub] at hc
              rw [dif_pos (by decide : 20 < 24), List.all_eq_true] at hc
              have hi := hc im (List.mem_finRange im)
              rw [if_pos ⟨Nat.zero_le _, him5⟩] at hi; exact hi
            · by_cases him10 : im.val < 10
              · have hc := f4_comm_nt_20a2; dsimp only [f4_comm_nt_sub] at hc
                rw [dif_pos (by decide : 20 < 24), List.all_eq_true] at hc
                have hi := hc im (List.mem_finRange im)
                rw [if_pos ⟨by omega, him10⟩] at hi; exact hi
              · by_cases him12 : im.val < 12
                · have hc := f4_comm_nt_20b1; dsimp only [f4_comm_nt_sub] at hc
                  rw [dif_pos (by decide : 20 < 24), List.all_eq_true] at hc
                  have hi := hc im (List.mem_finRange im)
                  rw [if_pos ⟨by omega, him12⟩] at hi; exact hi
                · by_cases him15 : im.val < 15
                  · have hc := f4_comm_nt_20b2; dsimp only [f4_comm_nt_sub] at hc
                    rw [dif_pos (by decide : 20 < 24), List.all_eq_true] at hc
                    have hi := hc im (List.mem_finRange im)
                    rw [if_pos ⟨by omega, him15⟩] at hi; exact hi
                  · have hc := f4_comm_nt_20c; dsimp only [f4_comm_nt_sub] at hc
                    rw [dif_pos (by decide : 20 < 24), List.all_eq_true] at hc
                    have hi := hc im (List.mem_finRange im)
                    rw [if_pos ⟨by omega, im.isLt⟩] at hi; exact hi
          · exact hch 21 24 f4_comm_nt_3 (by omega) j.isLt
    dsimp only [f4_comm_nontriv_ok] at hpair
    rw [if_pos ⟨hlt, hp0⟩, List.all_eq_true] at hpair
    ext l r
    have hl := hpair l (List.mem_finRange l); rw [List.isEmpty_iff] at hl
    simp only [f4_row_mul_comm_pos_eq, f4_row_mul_step_pos_eq] at hl
    have hev : f4_row_eval S s t (f4_row_add_scaled (-1)
        (f4_row_mul_comm_list (f4_comm_list j im)
          (f4_row_mul_step ⟨j.val, by omega⟩ 1 0 1 (f4_row_mul_step ⟨im.val, by omega⟩ 0 1 1 [(l, (0, 0), 1)])))
        (f4_row_mul_step ⟨im.val, by omega⟩ 0 1 1 (f4_row_mul_step ⟨j.val, by omega⟩ 1 0 1 [(l, (0, 0), 1)]))) r = 0 := by
      rw [hl]; rfl
    rw [f4_row_add_scaled_eval h3 s t] at hev
    have hlhs : f4_row_eval S s t
        (f4_row_mul_step ⟨im.val, by omega⟩ 0 1 1 (f4_row_mul_step ⟨j.val, by omega⟩ 1 0 1 [(l, (0, 0), 1)])) r =
        (f4_step_pos S j s * f4_step_pos S im t) l r := by
      rw [f4_row_mul_step_eval h3 s t]
      have h1 : ∀ m : Fin 52, f4_row_eval S s t (f4_row_mul_step ⟨j.val, by omega⟩ 1 0 1 [(l, (0, 0), 1)]) m =
          f4_step_pos S j s l m := by
        intro m; rw [f4_row_mul_step_eval h3 s t]; simp [f4_row_eval, f4_step_pos]
      simp_rw [h1]; simp [Matrix.mul_apply, f4_step_pos]
    have hrhs : f4_row_eval S s t
        (f4_row_mul_comm_list (f4_comm_list j im)
          (f4_row_mul_step ⟨j.val, by omega⟩ 1 0 1 (f4_row_mul_step ⟨im.val, by omega⟩ 0 1 1 [(l, (0, 0), 1)]))) r =
        (f4_step_pos S im t * f4_step_pos S j s * f4_comm_prod S s t (f4_comm_list j im)) l r := by
      rw [f4_row_mul_comm_list_eval h3 s t]
      have h2 : ∀ m : Fin 52, f4_row_eval S s t
          (f4_row_mul_step ⟨j.val, by omega⟩ 1 0 1 (f4_row_mul_step ⟨im.val, by omega⟩ 0 1 1 [(l, (0, 0), 1)])) m =
          (f4_step_pos S im t * f4_step_pos S j s) l m := by
        intro m; rw [f4_row_mul_step_eval h3 s t]
        have h1 : ∀ m0 : Fin 52, f4_row_eval S s t (f4_row_mul_step ⟨im.val, by omega⟩ 0 1 1 [(l, (0, 0), 1)]) m0 =
            f4_step_pos S im t l m0 := by
          intro m0; rw [f4_row_mul_step_eval h3 s t]; simp [f4_row_eval, f4_step_pos]
        simp_rw [h1]; simp [Matrix.mul_apply, f4_step_pos]
      simp_rw [h2]; rfl
    rw [hlhs, hrhs] at hev
    push_cast at hev
    linear_combination hev


 

def f4_wt (r : Fin 24) : ℕ := (f4_ht (f4_pos r)).toNat

theorem f4_wt_props : ∀ r : Fin 24,
    1 ≤ f4_wt r ∧ f4_wt r ≤ 11 ∧ (f4_wt r : ℤ) = f4_ht (f4_pos r) := by decide

theorem f4_comm_list_props : ∀ (j im : Fin 24), im.val < j.val →
    ∀ e ∈ f4_comm_list j im,
      j.val < e.1.val ∧ 1 ≤ e.2.1 ∧ 1 ≤ e.2.2.1 ∧
      f4_wt e.1 = e.2.1 * f4_wt j + e.2.2.1 * f4_wt im := by decide

def f4_M_rem (S : Type*) [CommRing S] : ℕ → (Fin 24 → S) → Matrix (Fin 52) (Fin 52) S
  | 0, _ => 1
  | rem + 1, u =>
      if h : rem < 24 then
        let im : Fin 24 := ⟨23 - rem, by omega⟩
        f4_step_pos S im (u im) * f4_M_rem S rem u
      else 1

def f4_M0 (S : Type*) [CommRing S] (u : Fin 24 → S) : Matrix (Fin 52) (Fin 52) S :=
  f4_M_rem S 24 u

theorem f4_M_rem_zero (S : Type*) [CommRing S] :
    ∀ rem : ℕ, f4_M_rem S rem (fun _ => 0) = 1
  | 0 => rfl
  | rem + 1 => by
      dsimp [f4_M_rem]
      split_ifs with h
      · rw [f4_M_rem_zero S rem]; dsimp [f4_step_pos]; rw [f4_step52_zero, Matrix.mul_one]
      · rfl

theorem f4_M_rem_congr {S : Type*} [CommRing S] :
    ∀ (rem : ℕ) (u1 u2 : Fin 24 → S),
      (∀ r : Fin 24, 24 - rem ≤ r.val → u1 r = u2 r) →
      f4_M_rem S rem u1 = f4_M_rem S rem u2
  | 0, _, _, _ => rfl
  | rem + 1, u1, u2, h => by
      dsimp [f4_M_rem]
      split_ifs with hlt
      · rw [h ⟨23 - rem, by omega⟩ (by dsimp; omega),
            f4_M_rem_congr rem u1 u2 (fun r hr => h r (by omega))]
      · rfl

def f4_left_mul_aux {A : Type*} [CommRing A] :
    ℕ → Fin 24 → A → (Fin 24 → A) → (Fin 24 → A)
  | 0, _, _, u => u
  | rem + 1, j, s, u =>
      if h : rem < 24 then
        let im : Fin 24 := ⟨23 - rem, by omega⟩
        if j.val ≤ im.val then
          fun r => if r = im then s + u r else u r
        else
          let t := u im
          let u_c := (f4_comm_list j im).foldr
            (fun e acc => f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * s ^ e.2.1 * t ^ e.2.2.1) acc) u
          f4_left_mul_aux rem j s u_c
      else u

def f4_left_mul {A : Type*} [CommRing A] (j : Fin 24) (s : A) (u : Fin 24 → A) : Fin 24 → A :=
  f4_left_mul_aux 24 j s u

theorem f4_left_mul_aux_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    ∀ (rem : ℕ) (j : Fin 24) (s : A) (u : Fin 24 → A) (r : Fin 24),
      φ (f4_left_mul_aux rem j s u r) = f4_left_mul_aux rem j (φ s) (fun i => φ (u i)) r
  | 0, _, _, _, _ => rfl
  | rem + 1, j, s, u, r => by
      dsimp only [f4_left_mul_aux]
      split_ifs with hlt hjle
      · dsimp only; split_ifs
        · exact map_add φ _ _
        · rfl
      · rw [f4_left_mul_aux_map φ rem j s]
        congr 1; ext i
        generalize (f4_comm_list j ⟨23 - rem, _⟩) = cs
        induction cs generalizing i with
        | nil => rfl
        | cons e rest ih =>
            dsimp only [List.foldr_cons]
            rw [f4_left_mul_aux_map φ rem e.1]
            simp only [map_mul, map_pow, map_intCast]
            congr 2; ext i'; exact ih i'
      · rfl

theorem f4_left_mul_aux_pres_lt {A : Type*} [CommRing A] :
    ∀ (rem : ℕ) (j : Fin 24) (s : A) (u : Fin 24 → A) (r : Fin 24),
      r.val < 24 - rem → f4_left_mul_aux rem j s u r = u r
  | 0, _, _, _, _, _ => rfl
  | rem + 1, j, s, u, r, hr => by
      dsimp only [f4_left_mul_aux]
      split_ifs with hlt hjle
      · dsimp only
        have hne : r ≠ ⟨23 - rem, by omega⟩ := fun heq => by
          have := congr_arg Fin.val heq; dsimp at this; omega
        exact if_neg hne
      · rw [f4_left_mul_aux_pres_lt rem j s _ r (by omega)]
        generalize (f4_comm_list j ⟨23 - rem, _⟩) = cs
        induction cs with
        | nil => rfl
        | cons e rest ih =>
            dsimp only [List.foldr_cons]
            rw [f4_left_mul_aux_pres_lt rem e.1 _ _ r (by omega), ih]
      · rfl

theorem f4_left_mul_aux_matrix {S : Type*} [CommRing S] (h3 : (3 : S) = 0) :
    ∀ (rem : ℕ), rem ≤ 24 → ∀ (j : Fin 24), 24 - rem ≤ j.val → ∀ (s : S) (u : Fin 24 → S),
      f4_step_pos S j s * f4_M_rem S rem u = f4_M_rem S rem (f4_left_mul_aux rem j s u) := by
  intro rem; induction rem with
  | zero => intro _ j hj _ _; exact absurd j.isLt (by omega)
  | succ rem ih_rem =>
      intro hrem j hj s u
      have hlt : rem < 24 := by omega
      let im : Fin 24 := ⟨23 - rem, by omega⟩
      have hM_lhs : f4_M_rem S (rem + 1) u = f4_step_pos S im (u im) * f4_M_rem S rem u := by
        dsimp [f4_M_rem]; exact dif_pos hlt
      rw [hM_lhs]
      by_cases hjle : j.val ≤ 23 - rem
      · have haux : f4_left_mul_aux (rem + 1) j s u = fun r => if r = im then s + u r else u r := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_pos hjle
        rw [haux]
        have hM_rhs : f4_M_rem S (rem + 1) (fun r => if r = im then s + u r else u r) =
            f4_step_pos S im (s + u im) * f4_M_rem S rem (fun r => if r = im then s + u r else u r) := by
          dsimp [f4_M_rem]; rw [dif_pos hlt]; rw [if_pos (rfl : im = im)]
        rw [hM_rhs]
        have hjeq : j = im := Fin.ext (by dsimp [im]; omega)
        rw [hjeq, ← Matrix.mul_assoc]
        dsimp only [f4_step_pos]; rw [f4_step52_add h3]
        congr 1
        apply f4_M_rem_congr rem u
        intro r hr
        have hne : r ≠ im := fun heq => by have := congr_arg Fin.val heq; dsimp [im] at this; omega
        exact (if_neg hne).symm
      · have haux : f4_left_mul_aux (rem + 1) j s u =
            f4_left_mul_aux rem j s ((f4_comm_list j im).foldr
              (fun e acc => f4_left_mul_aux rem e.1 ((e.2.2.2 : S) * s ^ e.2.1 * (u im) ^ e.2.2.1) acc) u) := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_neg hjle
        rw [haux]
        set u' := f4_left_mul_aux rem j s ((f4_comm_list j im).foldr
          (fun e acc => f4_left_mul_aux rem e.1 ((e.2.2.2 : S) * s ^ e.2.1 * (u im) ^ e.2.2.1) acc) u)
        have hu'_im : u' im = u im := by
          dsimp only [u']
          rw [f4_left_mul_aux_pres_lt rem j s _ im (by dsimp [im]; omega)]
          generalize (f4_comm_list j im) = cs
          induction cs with
          | nil => rfl
          | cons e rest ih =>
              dsimp only [List.foldr_cons]
              rw [f4_left_mul_aux_pres_lt rem e.1 _ _ im (by dsimp [im]; omega), ih]
        have hM_rhs : f4_M_rem S (rem + 1) u' = f4_step_pos S im (u im) * f4_M_rem S rem u' := by
          dsimp [f4_M_rem]; rw [dif_pos hlt, hu'_im]
        rw [hM_rhs]
        have him_lt : im.val < j.val := by dsimp [im]; omega
        rw [← Matrix.mul_assoc, f4_comm_pos_eq h3 j im him_lt s (u im),
            Matrix.mul_assoc, Matrix.mul_assoc]
        have hcomm_fold : ∀ cs : List (Fin 24 × ℕ × ℕ × ℤ),
            (∀ e ∈ cs, 24 - rem ≤ e.1.val) →
            f4_comm_prod S s (u im) cs * f4_M_rem S rem u =
              f4_M_rem S rem (cs.foldr (fun e acc =>
                f4_left_mul_aux rem e.1 ((e.2.2.2 : S) * s ^ e.2.1 * (u im) ^ e.2.2.1) acc) u) := by
          intro cs hcs
          induction cs with
          | nil => dsimp [f4_comm_prod]; exact Matrix.one_mul _
          | cons e rest ih =>
              dsimp only [f4_comm_prod, List.foldr_cons]
              rw [Matrix.mul_assoc, ih (fun e' he' => hcs e' (List.mem_cons_of_mem _ he')),
                  ih_rem (by omega) e.1 (hcs e List.mem_cons_self)]
        have hcs_ge : ∀ e ∈ f4_comm_list j im, 24 - rem ≤ e.1.val := by
          intro e he; have hp := (f4_comm_list_props j im him_lt e he).1; omega
        rw [hcomm_fold (f4_comm_list j im) hcs_ge, ih_rem (by omega) j (by omega)]

theorem f4_left_mul_aux_scale {A : Type*} [CommRing A] (c : A) :
    ∀ (rem : ℕ), rem ≤ 24 → ∀ (j : Fin 24), 24 - rem ≤ j.val → ∀ (s : A) (u : Fin 24 → A),
      f4_left_mul_aux rem j (c ^ f4_wt j * s) (fun i => c ^ f4_wt i * u i) =
        fun r => c ^ f4_wt r * f4_left_mul_aux rem j s u r := by
  intro rem; induction rem with
  | zero => intro _ j hj _ _; exact absurd j.isLt (by omega)
  | succ rem ih_rem =>
      intro hrem j hj s u
      have hlt : rem < 24 := by omega
      let im : Fin 24 := ⟨23 - rem, by omega⟩
      by_cases hjle : j.val ≤ 23 - rem
      · have haux1 : f4_left_mul_aux (rem + 1) j (c ^ f4_wt j * s) (fun i => c ^ f4_wt i * u i) =
            fun r => if r = im then c ^ f4_wt j * s + c ^ f4_wt r * u r else c ^ f4_wt r * u r := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_pos hjle
        have haux2 : f4_left_mul_aux (rem + 1) j s u = fun r => if r = im then s + u r else u r := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_pos hjle
        rw [haux1, haux2]
        have hjeq : j = im := Fin.ext (by dsimp [im]; omega)
        ext r; dsimp only
        by_cases hrim : r = im
        · simp only [hrim, ↓reduceIte, hjeq]; ring
        · simp only [hrim, ↓reduceIte]
      · have haux1 : f4_left_mul_aux (rem + 1) j (c ^ f4_wt j * s) (fun i => c ^ f4_wt i * u i) =
            f4_left_mul_aux rem j (c ^ f4_wt j * s) ((f4_comm_list j im).foldr
              (fun e acc => f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * (c ^ f4_wt j * s) ^ e.2.1 *
                (c ^ f4_wt im * u im) ^ e.2.2.1) acc) (fun i => c ^ f4_wt i * u i)) := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_neg hjle
        have haux2 : f4_left_mul_aux (rem + 1) j s u =
            f4_left_mul_aux rem j s ((f4_comm_list j im).foldr
              (fun e acc => f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * s ^ e.2.1 * (u im) ^ e.2.2.1) acc) u) := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_neg hjle
        rw [haux1, haux2]
        have him_lt : im.val < j.val := by dsimp [im]; omega
        have hfold_sc : ∀ cs : List (Fin 24 × ℕ × ℕ × ℤ),
            (∀ e ∈ cs, 24 - rem ≤ e.1.val ∧ f4_wt e.1 = e.2.1 * f4_wt j + e.2.2.1 * f4_wt im) →
            cs.foldr (fun e acc =>
              f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * (c ^ f4_wt j * s) ^ e.2.1 *
                (c ^ f4_wt im * u im) ^ e.2.2.1) acc) (fun i => c ^ f4_wt i * u i) =
            fun r => c ^ f4_wt r * cs.foldr (fun e acc =>
              f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * s ^ e.2.1 * (u im) ^ e.2.2.1) acc) u r := by
          intro cs hcs
          induction cs with
          | nil => rfl
          | cons e rest ih =>
              dsimp only [List.foldr_cons]
              have ⟨he_ge, he_wt⟩ := hcs e List.mem_cons_self
              rw [ih (fun e' he' => hcs e' (List.mem_cons_of_mem _ he'))]
              have hval : (e.2.2.2 : A) * (c ^ f4_wt j * s) ^ e.2.1 * (c ^ f4_wt im * u im) ^ e.2.2.1 =
                  c ^ f4_wt e.1 * ((e.2.2.2 : A) * s ^ e.2.1 * (u im) ^ e.2.2.1) := by
                rw [he_wt, pow_add, pow_mul, pow_mul, mul_pow, mul_pow]; ring
              rw [hval, ih_rem (by omega) e.1 he_ge]
        have hcs_p : ∀ e ∈ f4_comm_list j im,
            24 - rem ≤ e.1.val ∧ f4_wt e.1 = e.2.1 * f4_wt j + e.2.2.1 * f4_wt im := by
          intro e he; have hp := f4_comm_list_props j im him_lt e he
          exact ⟨by omega, hp.2.2.2⟩
        rw [hfold_sc (f4_comm_list j im) hcs_p, ih_rem (by omega) j (by omega)]

theorem f4_left_mul_aux_ge_wt {A : Type*} [CommRing A] :
    ∀ (rem : ℕ), rem ≤ 24 → ∀ (H : ℕ) (j : Fin 24), 24 - rem ≤ j.val → H ≤ f4_wt j →
      ∀ (s : A) (u : Fin 24 → A),
        (∀ r : Fin 24, f4_wt r < H → f4_left_mul_aux rem j s u r = u r) ∧
        (∀ r : Fin 24, f4_wt r = H → f4_left_mul_aux rem j s u r = u r + (if r = j then s else 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ j hj _ _ _; exact absurd j.isLt (by omega)
  | succ rem ih_rem =>
      intro hrem H j hj hHj s u
      have hlt : rem < 24 := by omega
      let im : Fin 24 := ⟨23 - rem, by omega⟩
      by_cases hjle : j.val ≤ 23 - rem
      · have haux : f4_left_mul_aux (rem + 1) j s u = fun r => if r = im then s + u r else u r := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_pos hjle
        rw [haux]
        have hjeq : j = im := Fin.ext (by dsimp [im]; omega)
        refine ⟨fun r hr => ?_, fun r hr => ?_⟩
        · dsimp only
          have hne : r ≠ im := fun heq => by rw [hjeq, ← heq] at hHj; omega
          exact if_neg hne
        · dsimp only; rw [hjeq]
          by_cases hrim : r = im
          · rw [if_pos hrim, if_pos hrim, add_comm]
          · rw [if_neg hrim, if_neg hrim, add_zero]
      · set uc := (f4_comm_list j im).foldr
          (fun e acc => f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * s ^ e.2.1 * (u im) ^ e.2.2.1) acc) u
        have haux : f4_left_mul_aux (rem + 1) j s u = f4_left_mul_aux rem j s uc := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_neg hjle
        rw [haux]
        have him_lt : im.val < j.val := by dsimp [im]; omega
        have hfold_uc : ∀ cs : List (Fin 24 × ℕ × ℕ × ℤ),
            (∀ e ∈ cs, 24 - rem ≤ e.1.val ∧ H + 1 ≤ f4_wt e.1) →
            ∀ r : Fin 24, f4_wt r < H + 1 →
              cs.foldr (fun e acc =>
                f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * s ^ e.2.1 * (u im) ^ e.2.2.1) acc) u r = u r := by
          intro cs hcs r hr
          induction cs with
          | nil => rfl
          | cons e rest ih =>
              dsimp only [List.foldr_cons]
              have ⟨he_ge, he_wt⟩ := hcs e List.mem_cons_self
              let u_rest := rest.foldr (fun e acc =>
                f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * s ^ e.2.1 * (u im) ^ e.2.2.1) acc) u
              rw [(ih_rem (by omega) (H + 1) e.1 he_ge he_wt ((e.2.2.2 : A) * s ^ e.2.1 * (u im) ^ e.2.2.1) u_rest).1 r hr]
              exact ih (fun e' he' => hcs e' (List.mem_cons_of_mem _ he'))
        have hcs_ge : ∀ e ∈ f4_comm_list j im, 24 - rem ≤ e.1.val ∧ H + 1 ≤ f4_wt e.1 := by
          intro e he
          have ⟨h1, h2, h3_p, h4⟩ := f4_comm_list_props j im him_lt e he
          have him_wt : 1 ≤ f4_wt im := (f4_wt_props im).1
          have hge1 : H ≤ e.2.1 * f4_wt j := le_trans hHj (Nat.le_mul_of_pos_left _ h2)
          have hge2 : 1 ≤ e.2.2.1 * f4_wt im := Nat.mul_pos h3_p him_wt
          exact ⟨by omega, by omega⟩
        have huc_eq : ∀ r : Fin 24, f4_wt r < H + 1 → uc r = u r := hfold_uc (f4_comm_list j im) hcs_ge
        have ih_j := ih_rem (by omega) H j (by omega) hHj s uc
        refine ⟨fun r hr => (ih_j.1 r hr).trans (huc_eq r (by omega)),
                fun r hr => (ih_j.2 r hr).trans (by rw [huc_eq r (by omega)])⟩

theorem f4_sub_trans {A : Type*} [CommRing A] {a b c d x y : A}
    (h1 : a - x = b - y) (h2 : x - c = y - d) : a - c = b - d := by
  calc a - c = (a - x) + (x - c) := by ring
    _ = (b - y) + (y - d) := by rw [h1, h2]
    _ = b - d := by ring

theorem f4_add_same_sub {A : Type*} [CommRing A] {a b x y z : A}
    (h : x - a = y - b) : (x + z) - a = (y + z) - b := by
  calc (x + z) - a = (x - a) + z := by ring
    _ = (y - b) + z := by rw [h]
    _ = (y + z) - b := by ring

def f4_fold_comm {A : Type*} [CommRing A] (rem : ℕ) (s t : A) :
    List (Fin 24 × ℕ × ℕ × ℤ) → (Fin 24 → A) → (Fin 24 → A)
  | [], u => u
  | e :: rest, u =>
      f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * s ^ e.2.1 * t ^ e.2.2.1) (f4_fold_comm rem s t rest u)

theorem f4_foldr_eq_fold_comm {A : Type*} [CommRing A] (rem : ℕ) (s t : A)
    (u : Fin 24 → A) :
    ∀ cs : List (Fin 24 × ℕ × ℕ × ℤ),
      cs.foldr (fun e acc => f4_left_mul_aux rem e.1 ((e.2.2.2 : A) * s ^ e.2.1 * t ^ e.2.2.1) acc) u =
        f4_fold_comm rem s t cs u
  | [] => rfl
  | e :: rest => by
      dsimp only [List.foldr_cons, f4_fold_comm]
      rw [f4_foldr_eq_fold_comm rem s t u rest]

theorem f4_left_mul_aux_succ_gt {A : Type*} [CommRing A] (rem : ℕ) (hlt : rem < 24)
    (j : Fin 24) (hjle : ¬ j.val ≤ 23 - rem) (s : A) (u : Fin 24 → A) :
    f4_left_mul_aux (rem + 1) j s u =
      f4_left_mul_aux rem j s
        (f4_fold_comm rem s (u ⟨23 - rem, by omega⟩) (f4_comm_list j ⟨23 - rem, by omega⟩) u) := by
  dsimp only [f4_left_mul_aux]
  rw [dif_pos hlt, if_neg hjle, f4_foldr_eq_fold_comm]

theorem f4_fold_comm_stay {A : Type*} [CommRing A] (rem : ℕ) (hrem : rem ≤ 24)
    (H : ℕ) (s t : A) (u0 : Fin 24 → A) :
    ∀ (cs : List (Fin 24 × ℕ × ℕ × ℤ)),
      (∀ e ∈ cs, 24 - rem ≤ e.1.val ∧ H + 1 ≤ f4_wt e.1) →
      ∀ r : Fin 24, f4_wt r < H + 1 → f4_fold_comm rem s t cs u0 r = u0 r := by
  intro cs; induction cs with
  | nil => intros; rfl
  | cons e rest ih =>
      intro hcs r hr
      dsimp only [f4_fold_comm]
      have ⟨he_ge, he_wt⟩ := hcs e List.mem_cons_self
      rw [(f4_left_mul_aux_ge_wt rem hrem (H + 1) e.1 he_ge he_wt
        ((e.2.2.2 : A) * s ^ e.2.1 * t ^ e.2.2.1) (f4_fold_comm rem s t rest u0)).1 r hr]
      exact ih (fun e' he' => hcs e' (List.mem_cons_of_mem _ he')) r hr

theorem f4_fold_comm_lt_wt {A : Type*} [CommRing A] (rem : ℕ) (hrem : rem ≤ 24)
    (ih_rem : ∀ (H : ℕ) (j : Fin 24), 24 - rem ≤ j.val → f4_wt j < H →
      ∀ (s : A) (u1 u2 : Fin 24 → A),
        (∀ r : Fin 24, f4_wt r < H → u1 r = u2 r) →
        (∀ r : Fin 24, f4_wt r < H → f4_left_mul_aux rem j s u1 r = f4_left_mul_aux rem j s u2 r) ∧
        (∀ r : Fin 24, f4_wt r = H →
          f4_left_mul_aux rem j s u1 r - u1 r = f4_left_mul_aux rem j s u2 r - u2 r))
    (H : ℕ) (s t : A) (u1 u2 : Fin 24 → A)
    (hu : ∀ r : Fin 24, f4_wt r < H → u1 r = u2 r) :
    ∀ (cs : List (Fin 24 × ℕ × ℕ × ℤ)),
      (∀ e ∈ cs, 24 - rem ≤ e.1.val) →
      (∀ r : Fin 24, f4_wt r < H → f4_fold_comm rem s t cs u1 r = f4_fold_comm rem s t cs u2 r) ∧
      (∀ r : Fin 24, f4_wt r = H →
        f4_fold_comm rem s t cs u1 r - u1 r = f4_fold_comm rem s t cs u2 r - u2 r) := by
  intro cs; induction cs with
  | nil =>
      intro _; exact ⟨hu, fun r _ => by dsimp only [f4_fold_comm]; rw [sub_self, sub_self]⟩
  | cons e rest ih =>
      intro hcs
      have ⟨ih_lt, ih_eq⟩ := ih (fun e' he' => hcs e' (List.mem_cons_of_mem _ he'))
      have he_ge := hcs e List.mem_cons_self
      dsimp only [f4_fold_comm]
      by_cases heH : f4_wt e.1 < H
      · have step_e := ih_rem H e.1 he_ge heH
          ((e.2.2.2 : A) * s ^ e.2.1 * t ^ e.2.2.1)
          (f4_fold_comm rem s t rest u1) (f4_fold_comm rem s t rest u2) ih_lt
        exact ⟨step_e.1, fun r hr => f4_sub_trans (step_e.2 r hr) (ih_eq r hr)⟩
      · have hgeH : H ≤ f4_wt e.1 := by omega
        have g1 := f4_left_mul_aux_ge_wt rem hrem H e.1 he_ge hgeH
          ((e.2.2.2 : A) * s ^ e.2.1 * t ^ e.2.2.1) (f4_fold_comm rem s t rest u1)
        have g2 := f4_left_mul_aux_ge_wt rem hrem H e.1 he_ge hgeH
          ((e.2.2.2 : A) * s ^ e.2.1 * t ^ e.2.2.1) (f4_fold_comm rem s t rest u2)
        refine ⟨fun r hr => (g1.1 r hr).trans ((ih_lt r hr).trans (g2.1 r hr).symm),
                fun r hr => ?_⟩
        rw [g1.2 r hr, g2.2 r hr]
        exact f4_add_same_sub (ih_eq r hr)

theorem f4_left_mul_aux_lt_wt {A : Type*} [CommRing A] :
    ∀ (rem : ℕ), rem ≤ 24 → ∀ (H : ℕ) (j : Fin 24), 24 - rem ≤ j.val → f4_wt j < H →
      ∀ (s : A) (u1 u2 : Fin 24 → A),
        (∀ r : Fin 24, f4_wt r < H → u1 r = u2 r) →
        (∀ r : Fin 24, f4_wt r < H → f4_left_mul_aux rem j s u1 r = f4_left_mul_aux rem j s u2 r) ∧
        (∀ r : Fin 24, f4_wt r = H →
          f4_left_mul_aux rem j s u1 r - u1 r = f4_left_mul_aux rem j s u2 r - u2 r) := by
  intro rem; induction rem with
  | zero => intro _ _ j hj _ _ _ _ _; exact absurd j.isLt (by omega)
  | succ rem ih_rem =>
      intro hrem H j hj hjH s u1 u2 hu
      have hlt : rem < 24 := by omega
      by_cases hjle : j.val ≤ 23 - rem
      · have haux1 : f4_left_mul_aux (rem + 1) j s u1 =
            fun r => if r = ⟨23 - rem, by omega⟩ then s + u1 r else u1 r := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_pos hjle
        have haux2 : f4_left_mul_aux (rem + 1) j s u2 =
            fun r => if r = ⟨23 - rem, by omega⟩ then s + u2 r else u2 r := by
          dsimp [f4_left_mul_aux]; rw [dif_pos hlt]; exact if_pos hjle
        rw [haux1, haux2]
        have hjeq : j = ⟨23 - rem, by omega⟩ := Fin.ext (by dsimp; omega)
        refine ⟨fun r hr => ?_, fun r hr => ?_⟩
        · dsimp only; rw [hu r hr]
        · dsimp only
          have hne : r ≠ ⟨23 - rem, by omega⟩ := fun heq => by
            rw [hjeq, ← heq] at hjH; omega
          rw [if_neg hne, if_neg hne, sub_self, sub_self]
      · rw [f4_left_mul_aux_succ_gt rem hlt j hjle s u1,
            f4_left_mul_aux_succ_gt rem hlt j hjle s u2]
        let im : Fin 24 := ⟨23 - rem, by omega⟩
        have him_lt : im.val < j.val := by dsimp [im]; omega
        have huc_rel :
            (∀ r : Fin 24, f4_wt r < H →
              f4_fold_comm rem s (u1 im) (f4_comm_list j im) u1 r =
              f4_fold_comm rem s (u2 im) (f4_comm_list j im) u2 r) ∧
            (∀ r : Fin 24, f4_wt r = H →
              f4_fold_comm rem s (u1 im) (f4_comm_list j im) u1 r - u1 r =
              f4_fold_comm rem s (u2 im) (f4_comm_list j im) u2 r - u2 r) := by
          by_cases himH : f4_wt im < H
          · rw [hu im himH]
            apply f4_fold_comm_lt_wt rem (by omega) (ih_rem (by omega)) H s (u2 im) u1 u2 hu
            intro e he; have hp := (f4_comm_list_props j im him_lt e he).1; omega
          · have hcs_gt : ∀ e ∈ f4_comm_list j im, 24 - rem ≤ e.1.val ∧ H + 1 ≤ f4_wt e.1 := by
              intro e he
              have ⟨h1, h2, h3_p, h4⟩ := f4_comm_list_props j im him_lt e he
              have hj_wt : 1 ≤ f4_wt j := (f4_wt_props j).1
              have hge1 : 1 ≤ e.2.1 * f4_wt j := Nat.mul_pos h2 hj_wt
              have hge2 : H ≤ e.2.2.1 * f4_wt im :=
                le_trans (Nat.not_lt.mp himH) (Nat.le_mul_of_pos_left _ h3_p)
              exact ⟨by omega, by omega⟩
            refine ⟨fun r hr => by
                      rw [f4_fold_comm_stay rem (by omega) H s (u1 im) u1 (f4_comm_list j im) hcs_gt r (by omega),
                          f4_fold_comm_stay rem (by omega) H s (u2 im) u2 (f4_comm_list j im) hcs_gt r (by omega),
                          hu r hr],
                    fun r hr => by
                      rw [f4_fold_comm_stay rem (by omega) H s (u1 im) u1 (f4_comm_list j im) hcs_gt r (by omega),
                          f4_fold_comm_stay rem (by omega) H s (u2 im) u2 (f4_comm_list j im) hcs_gt r (by omega),
                          sub_self, sub_self]⟩
        have step_j := ih_rem (by omega) H j (by omega) hjH s
          (f4_fold_comm rem s (u1 im) (f4_comm_list j im) u1)
          (f4_fold_comm rem s (u2 im) (f4_comm_list j im) u2) huc_rel.1
        exact ⟨step_j.1, fun r hr => f4_sub_trans (step_j.2 r hr) (huc_rel.2 r hr)⟩

theorem f4_left_mul_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (j : Fin 24) (s : A) (u : Fin 24 → A) (r : Fin 24) :
    φ (f4_left_mul j s u r) = f4_left_mul j (φ s) (fun i => φ (u i)) r :=
  f4_left_mul_aux_map φ 24 j s u r

theorem f4_left_mul_matrix {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (j : Fin 24) (s : S) (u : Fin 24 → S) :
    f4_step_pos S j s * f4_M0 S u = f4_M0 S (f4_left_mul j s u) :=
  f4_left_mul_aux_matrix h3 24 (le_refl 24) j (Nat.zero_le _) s u

theorem f4_left_mul_scale {A : Type*} [CommRing A] (c : A)
    (j : Fin 24) (s : A) (u : Fin 24 → A) :
    f4_left_mul j (c ^ f4_wt j * s) (fun i => c ^ f4_wt i * u i) =
      fun r => c ^ f4_wt r * f4_left_mul j s u r :=
  f4_left_mul_aux_scale c 24 (le_refl 24) j (Nat.zero_le _) s u

theorem f4_left_mul_ge_wt {A : Type*} [CommRing A]
    (H : ℕ) (j : Fin 24) (hHj : H ≤ f4_wt j) (s : A) (u : Fin 24 → A) :
    (∀ r : Fin 24, f4_wt r < H → f4_left_mul j s u r = u r) ∧
    (∀ r : Fin 24, f4_wt r = H → f4_left_mul j s u r = u r + (if r = j then s else 0)) :=
  f4_left_mul_aux_ge_wt 24 (le_refl 24) H j (Nat.zero_le _) hHj s u

theorem f4_left_mul_lt_wt {A : Type*} [CommRing A]
    (H : ℕ) (j : Fin 24) (hjH : f4_wt j < H) (s : A) (u1 u2 : Fin 24 → A)
    (hu : ∀ r : Fin 24, f4_wt r < H → u1 r = u2 r) :
    (∀ r : Fin 24, f4_wt r < H → f4_left_mul j s u1 r = f4_left_mul j s u2 r) ∧
    (∀ r : Fin 24, f4_wt r = H →
      f4_left_mul j s u1 r - u1 r = f4_left_mul j s u2 r - u2 r) :=
  f4_left_mul_aux_lt_wt 24 (le_refl 24) H j (Nat.zero_le _) hjH s u1 u2 hu


 

def f4_P_list {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) :
    List (Fin 24) → (Fin 24 → A) → (Fin 24 → A)
  | [], _ => fun _ => 0
  | i :: is, x => f4_left_mul (σ i) ((eps (σ i) : A) * x i) (f4_P_list σ eps is x)

def f4_P_fun {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (x : Fin 24 → A) : Fin 24 → A :=
  f4_P_list σ eps (List.finRange 24) x

theorem f4_P_list_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → A) :
    ∀ (L : List (Fin 24)) (r : Fin 24),
      φ (f4_P_list σ eps L x r) = f4_P_list σ eps L (fun i => φ (x i)) r := by
  intro L; induction L with
  | nil => intro _; exact map_zero φ
  | cons i is ih =>
      intro r; dsimp only [f4_P_list]
      rw [f4_left_mul_map φ (σ i), map_mul, map_intCast]
      congr 2; ext r'; exact ih r'

theorem f4_P_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → A) (r : Fin 24) :
    φ (f4_P_fun σ eps x r) = f4_P_fun σ eps (fun i => φ (x i)) r :=
  f4_P_list_map φ σ eps x (List.finRange 24) r

theorem f4_P_list_matrix {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → S) :
    ∀ L : List (Fin 24),
      (L.map (fun i => f4_step_pos S (σ i) ((eps (σ i) : S) * x i))).prod =
        f4_M0 S (f4_P_list σ eps L x) := by
  intro L; induction L with
  | nil => dsimp [f4_P_list, f4_M0]; simp [f4_M_rem_zero]
  | cons i is ih =>
      rw [List.map_cons, List.prod_cons, ih]
      dsimp only [f4_P_list]
      exact f4_left_mul_matrix h3 (σ i) _ _

theorem f4_P_fun_matrix {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → S) :
    ((List.finRange 24).map (fun i => f4_step_pos S (σ i) ((eps (σ i) : S) * x i))).prod =
      f4_M0 S (f4_P_fun σ eps x) :=
  f4_P_list_matrix h3 σ eps x (List.finRange 24)

theorem f4_M_eq_Phi_M0 {S : Type*} [CommRing S] (h3 : (3 : S) = 0)
    (br : (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → ℤ)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1)
    (hbr : ∀ x y l, br x y l = f4_sgnJ σ eps x * f4_sgnJ σ eps y * f4_sgnJ σ eps l *
      f4_br52 (f4_to52 σ x) (f4_to52 σ y) (f4_to52 σ l))
    (x : Fin 24 → S) :
    (((List.ofFn (fun i : Fin 24 => (true, i, x i))).map (fun d : Bool × Fin 24 × S =>
      let D := Matrix.of fun i j => (br (Sum.inr (d.1, d.2.1)) j i : S)
      1 + d.2.2 • D - (d.2.2 ^ 2) • (D * D))).prod) =
    f4_Phi S σ eps (f4_M0 S (f4_P_fun σ eps x)) := by
  have hofFn : List.ofFn (fun i : Fin 24 => (true, i, x i)) =
      (List.finRange 24).map (fun i => (true, i, x i)) := List.ofFn_eq_map
  rw [← f4_P_fun_matrix h3 σ eps x, f4_Phi_list_prod S σ eps heps, hofFn, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left; intro i _
  dsimp only [Function.comp]
  exact f4_step_eq_Phi S br σ eps heps hbr (true, i, x i)

theorem f4_P_list_scale {A : Type*} [CommRing A] (c : A)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → A) :
    ∀ L : List (Fin 24),
      f4_P_list σ eps L (fun i => c ^ f4_wt (σ i) * x i) =
        fun r => c ^ f4_wt r * f4_P_list σ eps L x r := by
  intro L; induction L with
  | nil => ext r; dsimp [f4_P_list]; ring
  | cons i is ih =>
      dsimp only [f4_P_list]; rw [ih]
      have hsc : (eps (σ i) : A) * (c ^ f4_wt (σ i) * x i) =
          c ^ f4_wt (σ i) * ((eps (σ i) : A) * x i) := by ring
      rw [hsc, f4_left_mul_scale c (σ i)]

theorem f4_P_fun_scale {A : Type*} [CommRing A] (c : A)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → A) :
    f4_P_fun σ eps (fun i => c ^ f4_wt (σ i) * x i) =
      fun r => c ^ f4_wt r * f4_P_fun σ eps x r :=
  f4_P_list_scale c σ eps x (List.finRange 24)

theorem f4_P_fun_decomp {A : Type*} [CommRing A]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (H : ℕ) (x : Fin 24 → A) :
    let x_lt : Fin 24 → A := fun i => if f4_wt (σ i) < H then x i else 0
    (∀ r : Fin 24, f4_wt r < H → f4_P_fun σ eps x r = f4_P_fun σ eps x_lt r) ∧
    (∀ r : Fin 24, f4_wt r = H →
      f4_P_fun σ eps x r = (eps r : A) * x (σ.symm r) + f4_P_fun σ eps x_lt r) := by
  intro x_lt
  have hgen : ∀ L : List (Fin 24), L.Nodup →
      (∀ r : Fin 24, f4_wt r < H → f4_P_list σ eps L x r = f4_P_list σ eps L x_lt r) ∧
      (∀ r : Fin 24, f4_wt r = H →
        f4_P_list σ eps L x r - f4_P_list σ eps L x_lt r =
          if σ.symm r ∈ L then (eps r : A) * x (σ.symm r) else 0) := by
    intro L hnd
    induction L with
    | nil =>
        refine ⟨fun _ _ => rfl, fun r _ => ?_⟩
        dsimp [f4_P_list]; simp
    | cons i is ih =>
        rw [List.nodup_cons] at hnd
        have ⟨ih_lt, ih_eq⟩ := ih hnd.2
        dsimp only [f4_P_list]
        by_cases hiH : f4_wt (σ i) < H
        · have hx_i : x_lt i = x i := if_pos hiH
          rw [hx_i]
          have step := f4_left_mul_lt_wt H (σ i) hiH ((eps (σ i) : A) * x i)
            (f4_P_list σ eps is x) (f4_P_list σ eps is x_lt) ih_lt
          refine ⟨step.1, fun r hr => ?_⟩
          have hne : σ.symm r ≠ i := fun heq => by
            have : r = σ i := by rw [← heq, Equiv.apply_symm_apply]
            rw [← this, hr] at hiH; omega
          simp only [List.mem_cons, hne, false_or]
          have h1 := step.2 r hr
          have h2 := ih_eq r hr
          calc f4_left_mul (σ i) ((eps (σ i) : A) * x i) (f4_P_list σ eps is x) r -
                f4_left_mul (σ i) ((eps (σ i) : A) * x i) (f4_P_list σ eps is x_lt) r
              = (f4_left_mul (σ i) ((eps (σ i) : A) * x i) (f4_P_list σ eps is x) r - f4_P_list σ eps is x r) -
                (f4_left_mul (σ i) ((eps (σ i) : A) * x i) (f4_P_list σ eps is x_lt) r - f4_P_list σ eps is x_lt r) +
                (f4_P_list σ eps is x r - f4_P_list σ eps is x_lt r) := by ring
            _ = if σ.symm r ∈ is then (eps r : A) * x (σ.symm r) else 0 := by rw [h1, h2]; ring
        · have hgeH : H ≤ f4_wt (σ i) := by omega
          have hx_i : x_lt i = 0 := if_neg hiH
          rw [hx_i, mul_zero]
          have g1 := f4_left_mul_ge_wt H (σ i) hgeH ((eps (σ i) : A) * x i) (f4_P_list σ eps is x)
          have g2 := f4_left_mul_ge_wt H (σ i) hgeH (0 : A) (f4_P_list σ eps is x_lt)
          refine ⟨fun r hr => (g1.1 r hr).trans ((ih_lt r hr).trans (g2.1 r hr).symm),
                  fun r hr => ?_⟩
          rw [g1.2 r hr, g2.2 r hr, ite_self, add_zero]
          have h2 := ih_eq r hr
          simp only [List.mem_cons]
          by_cases hri : σ.symm r = i
          · have hnot_is : σ.symm r ∉ is := by rw [hri]; exact hnd.1
            have hrs : r = σ i := by rw [← hri, Equiv.apply_symm_apply]
            rw [if_pos (Or.inl hri), if_pos hrs]
            rw [if_neg hnot_is] at h2
            rw [← hrs, ← hri]
            calc (f4_P_list σ eps is x r + (eps r : A) * x (σ.symm r)) - f4_P_list σ eps is x_lt r
                = (f4_P_list σ eps is x r - f4_P_list σ eps is x_lt r) + (eps r : A) * x (σ.symm r) := by ring
              _ = (eps r : A) * x (σ.symm r) := by rw [h2, zero_add]
          · have hrs : r ≠ σ i := fun heq => hri (by rw [heq, Equiv.symm_apply_apply])
            rw [if_neg hrs, add_zero]
            have hor : (σ.symm r = i ∨ σ.symm r ∈ is) ↔ (σ.symm r ∈ is) :=
              ⟨fun h => h.resolve_left hri, Or.inr⟩
            simp only [hor]; exact h2
  have ⟨h1, h2⟩ := hgen (List.finRange 24) (List.nodup_finRange 24)
  refine ⟨h1, fun r hr => ?_⟩
  have heq := h2 r hr
  rw [if_pos (List.mem_finRange (σ.symm r))] at heq
  exact eq_add_of_sub_eq heq


def f4_Q_step {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) :
    ℕ → (Fin 24 → A) → (Fin 24 → A)
  | 0, _ => fun _ => 0
  | H + 1, u =>
      let prev := f4_Q_step σ eps H u
      fun i =>
        if f4_wt (σ i) < H + 1 then prev i
        else if f4_wt (σ i) = H + 1 then (eps (σ i) : A) * (u (σ i) - f4_P_fun σ eps prev (σ i))
        else 0

def f4_Q_fun {A : Type*} [CommRing A] (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (u : Fin 24 → A) : Fin 24 → A :=
  f4_Q_step σ eps 11 u

theorem f4_Q_step_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) :
    ∀ (H : ℕ) (u : Fin 24 → A) (i : Fin 24),
      φ (f4_Q_step σ eps H u i) = f4_Q_step σ eps H (fun r => φ (u r)) i := by
  intro H; induction H with
  | zero => intros; exact map_zero φ
  | succ H ih =>
      intro u i; dsimp only [f4_Q_step]
      split_ifs
      · exact ih u i
      · simp only [map_mul, map_sub, map_intCast, f4_P_fun_map φ]
        congr 3; ext j; exact ih u j
      · exact map_zero φ

theorem f4_Q_fun_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (u : Fin 24 → A) (i : Fin 24) :
    φ (f4_Q_fun σ eps u i) = f4_Q_fun σ eps (fun r => φ (u r)) i :=
  f4_Q_step_map φ σ eps 11 u i

theorem f4_Q_step_support {A : Type*} [CommRing A]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) :
    ∀ (H : ℕ) (u : Fin 24 → A) (i : Fin 24), H < f4_wt (σ i) → f4_Q_step σ eps H u i = 0 := by
  intro H; induction H with
  | zero => intros; rfl
  | succ H _ => intro u i hgt; dsimp only [f4_Q_step]; rw [if_neg (by omega), if_neg (by omega)]

theorem f4_P_Q_step_inv {A : Type*} [CommRing A]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (heps : ∀ r, eps r = 1 ∨ eps r = -1)
    (u : Fin 24 → A) :
    ∀ (H : ℕ) (r : Fin 24), f4_wt r ≤ H → f4_P_fun σ eps (f4_Q_step σ eps H u) r = u r := by
  intro H; induction H with
  | zero => intro r hr; exact absurd hr (by have := (f4_wt_props r).1; omega)
  | succ H ih =>
      intro r hr
      set qH := f4_Q_step σ eps H u
      set qH1 := f4_Q_step σ eps (H + 1) u
      have htrunc : (fun i : Fin 24 => if f4_wt (σ i) < H + 1 then qH1 i else 0) = qH := by
        ext i
        by_cases hlt : f4_wt (σ i) < H + 1
        · rw [if_pos hlt]; dsimp [qH1, f4_Q_step]; exact if_pos hlt
        · rw [if_neg hlt]; exact (f4_Q_step_support σ eps H u i (by omega)).symm
      have ⟨hdec_lt, hdec_eq⟩ := f4_P_fun_decomp σ eps (H + 1) qH1
      rw [htrunc] at hdec_lt hdec_eq
      by_cases hlt : f4_wt r < H + 1
      · rw [hdec_lt r hlt]; exact ih r (by omega)
      · have heqH : f4_wt r = H + 1 := by omega
        rw [hdec_eq r heqH]
        have hq_at : qH1 (σ.symm r) = (eps r : A) * (u r - f4_P_fun σ eps qH r) := by
          dsimp [qH1, f4_Q_step]
          rw [Equiv.apply_symm_apply, if_neg (by omega), if_pos heqH]
        rw [hq_at]
        have hsq : (eps r : A) * (eps r : A) = 1 := by
          rcases heps r with h1 | h1 <;> rw [h1] <;> norm_num
        calc (eps r : A) * ((eps r : A) * (u r - f4_P_fun σ eps qH r)) + f4_P_fun σ eps qH r
            = ((eps r : A) * (eps r : A)) * (u r - f4_P_fun σ eps qH r) + f4_P_fun σ eps qH r := by ring
          _ = u r := by rw [hsq]; ring

theorem f4_P_Q_inv {A : Type*} [CommRing A]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (heps : ∀ r, eps r = 1 ∨ eps r = -1)
    (u : Fin 24 → A) : f4_P_fun σ eps (f4_Q_fun σ eps u) = u := by
  ext r; exact f4_P_Q_step_inv σ eps heps u 11 r (f4_wt_props r).2.1

theorem f4_Q_P_step_inv {A : Type*} [CommRing A]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (heps : ∀ r, eps r = 1 ∨ eps r = -1)
    (x : Fin 24 → A) :
    ∀ (H : ℕ) (i : Fin 24), f4_wt (σ i) ≤ H → f4_Q_step σ eps H (f4_P_fun σ eps x) i = x i := by
  intro H; induction H with
  | zero => intro i hi; exact absurd hi (by have := (f4_wt_props (σ i)).1; omega)
  | succ H ih =>
      intro i hi
      dsimp only [f4_Q_step]
      by_cases hlt : f4_wt (σ i) < H + 1
      · rw [if_pos hlt]; exact ih i (by omega)
      · have heqH : f4_wt (σ i) = H + 1 := by omega
        rw [if_neg hlt, if_pos heqH]
        set qH := f4_Q_step σ eps H (f4_P_fun σ eps x)
        have hqH_eq : qH = (fun j : Fin 24 => if f4_wt (σ j) < H + 1 then x j else 0) := by
          ext j
          by_cases hj : f4_wt (σ j) < H + 1
          · rw [if_pos hj]; exact ih j (by omega)
          · rw [if_neg hj]; exact f4_Q_step_support σ eps H _ j (by omega)
        have hdec := (f4_P_fun_decomp σ eps (H + 1) x).2 (σ i) heqH
        rw [Equiv.symm_apply_apply, ← hqH_eq] at hdec
        rw [hdec]
        have hsq : (eps (σ i) : A) * (eps (σ i) : A) = 1 := by
          rcases heps (σ i) with h1 | h1 <;> rw [h1] <;> norm_num
        calc (eps (σ i) : A) * ((eps (σ i) : A) * x i + f4_P_fun σ eps qH (σ i) - f4_P_fun σ eps qH (σ i))
            = ((eps (σ i) : A) * (eps (σ i) : A)) * x i := by ring
          _ = x i := by rw [hsq, one_mul]

theorem f4_Q_P_inv {A : Type*} [CommRing A]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (heps : ∀ r, eps r = 1 ∨ eps r = -1)
    (x : Fin 24 → A) : f4_Q_fun σ eps (f4_P_fun σ eps x) = x := by
  ext i; exact f4_Q_P_step_inv σ eps heps x 11 i (f4_wt_props (σ i)).2.1


noncomputable def f4_evHom {ι k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (x : ι → S) : MvPolynomial ι k →+* S where
  toFun := MvPolynomial.eval₂ (algebraMap k S) x
  map_one' := MvPolynomial.eval₂_one _ _
  map_mul' _ _ := MvPolynomial.eval₂_mul _ _
  map_zero' := MvPolynomial.eval₂_zero _ _
  map_add' _ _ := MvPolynomial.eval₂_add _ _

theorem f4_evHom_eq {ι k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (x : ι → S) (p : MvPolynomial ι k) :
    f4_evHom x p = MvPolynomial.eval₂Hom (algebraMap k S) x p := rfl

theorem f4_evHom_X {ι k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (x : ι → S) : (fun i => f4_evHom (k := k) x (MvPolynomial.X i)) = x := by
  ext i; exact MvPolynomial.eval₂_X (algebraMap k S) x i

noncomputable def f4_P_poly (k : Type*) [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) : Fin 24 → MvPolynomial (Fin 24) k :=
  f4_P_fun σ eps MvPolynomial.X

noncomputable def f4_Q_poly (k : Type*) [CommRing k]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) : Fin 24 → MvPolynomial (Fin 24) k :=
  f4_Q_fun σ eps MvPolynomial.X

theorem f4_P_poly_eval₂ {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (x : Fin 24 → S) (r : Fin 24) :
    MvPolynomial.eval₂Hom (algebraMap k S) x (f4_P_poly k σ eps r) = f4_P_fun σ eps x r := by
  rw [← f4_evHom_eq (k := k)]
  unfold f4_P_poly
  rw [f4_P_fun_map (f4_evHom (k := k) x), f4_evHom_X]

theorem f4_Q_poly_eval₂ {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) (u : Fin 24 → S) (i : Fin 24) :
    MvPolynomial.eval₂Hom (algebraMap k S) u (f4_Q_poly k σ eps i) = f4_Q_fun σ eps u i := by
  rw [← f4_evHom_eq (k := k)]
  unfold f4_Q_poly
  rw [f4_Q_fun_map (f4_evHom (k := k) u), f4_evHom_X]

end F4CubicOrbit
