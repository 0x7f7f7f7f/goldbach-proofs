import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Base

section
namespace BernsteinCert

def intNonneg : ℤ → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

theorem intNonneg_spec {c : ℤ} (h : intNonneg c = true) : (0 : ℝ) ≤ (c : ℝ) := by
  cases c with
  | ofNat n => exact Nat.cast_nonneg n
  | negSucc _ => simp [intNonneg] at h

def allNonneg1D (xs : List ℤ) : Bool := xs.all intNonneg

def allNonneg2D (m : List (List ℤ)) : Bool := m.all allNonneg1D

def eval1D : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * eval1D cs x

def evalHom1D : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, u, v => (c : ℝ) * v ^ cs.length + u * evalHom1D cs u v

theorem evalHom1D_nonneg {cs : List ℤ} {u v : ℝ}
    (hcs : allNonneg1D cs = true) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ evalHom1D cs u v := by
  induction cs with
  | nil => simp [evalHom1D]
  | cons c cs ih =>
    simp only [allNonneg1D, List.all_cons, Bool.and_eq_true] at hcs
    simp only [evalHom1D]
    have hc : (0 : ℝ) ≤ (c : ℝ) := intNonneg_spec hcs.1
    have hrest : 0 ≤ evalHom1D cs u v := ih hcs.2
    positivity

def addList : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x + y) :: addList xs ys
  | [], ys => ys
  | xs, [] => xs

theorem addList_length {xs ys : List ℤ} (h : xs.length = ys.length) :
    (addList xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [addList, ih h]

theorem evalHom1D_addList {xs ys : List ℤ} (h : xs.length = ys.length) (u v : ℝ) :
    evalHom1D (addList xs ys) u v = evalHom1D xs u v + evalHom1D ys u v := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [addList, evalHom1D]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [addList, evalHom1D, addList_length h, ih h, Int.cast_add, h]
      ring

def scaleList (k : ℤ) (xs : List ℤ) : List ℤ := xs.map (k * ·)

@[simp]
theorem scaleList_length (k : ℤ) (xs : List ℤ) : (scaleList k xs).length = xs.length := by
  simp [scaleList]

theorem evalHom1D_scaleList (k : ℤ) (xs : List ℤ) (u v : ℝ) :
    evalHom1D (scaleList k xs) u v = (k : ℝ) * evalHom1D xs u v := by
  induction xs with
  | nil => simp [scaleList, evalHom1D]
  | cons x xs ih =>
    simp only [scaleList, List.map_cons, evalHom1D, List.length_map, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

def mulLin (a b : ℤ) (xs : List ℤ) : List ℤ :=
  addList (scaleList a xs ++ [0]) (0 :: scaleList b xs)

theorem evalHom1D_append_zero (xs : List ℤ) (u v : ℝ) :
    evalHom1D (xs ++ [0]) u v = v * evalHom1D xs u v := by
  induction xs with
  | nil => simp [evalHom1D]
  | cons x xs ih =>
    simp only [List.cons_append, evalHom1D, List.length_append, List.length_singleton, ih]
    ring

theorem evalHom1D_cons_zero (xs : List ℤ) (u v : ℝ) :
    evalHom1D (0 :: xs) u v = u * evalHom1D xs u v := by
  simp [evalHom1D]

theorem mulLin_length (a b : ℤ) (xs : List ℤ) :
    (mulLin a b xs).length = xs.length + 1 := by
  unfold mulLin
  have hlen : (scaleList a xs ++ [0]).length = (0 :: scaleList b xs).length := by simp
  rw [addList_length hlen]
  simp

theorem evalHom1D_mulLin (a b : ℤ) (xs : List ℤ) (u v : ℝ) :
    evalHom1D (mulLin a b xs) u v = ((a : ℝ) * v + (b : ℝ) * u) * evalHom1D xs u v := by
  unfold mulLin
  have hlen : (scaleList a xs ++ [0]).length = (0 :: scaleList b xs).length := by simp
  rw [evalHom1D_addList hlen, evalHom1D_append_zero, evalHom1D_cons_zero,
      evalHom1D_scaleList, evalHom1D_scaleList]
  ring

def powQQ (Q : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulLin Q Q (powQQ Q n)

theorem powQQ_length (Q : ℤ) (n : ℕ) : (powQQ Q n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powQQ, mulLin_length, ih]

theorem evalHom1D_powQQ (Q : ℤ) (n : ℕ) (u v : ℝ) :
    evalHom1D (powQQ Q n) u v = ((Q : ℝ) * (u + v)) ^ n := by
  induction n with
  | zero => simp [powQQ, evalHom1D]
  | succ n ih =>
    simp only [powQQ, evalHom1D_mulLin, ih, pow_succ]
    ring

def hom1D (A B Q : ℤ) : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: c' :: cs =>
      addList (scaleList c (powQQ Q (cs.length + 1))) (mulLin A B (hom1D A B Q (c' :: cs)))

theorem hom1D_length (A B Q : ℤ) (cs : List ℤ) : (hom1D A B Q cs).length = cs.length := by
  match cs with
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs =>
    have ih := hom1D_length A B Q (c' :: cs)
    simp only [hom1D]
    have hlen : (scaleList c (powQQ Q (cs.length + 1))).length =
        (mulLin A B (hom1D A B Q (c' :: cs))).length := by
      simp [powQQ_length, mulLin_length, ih]
    rw [addList_length hlen]
    simp [powQQ_length]

theorem evalHom1D_hom1D (A B Q : ℤ) (cs : List ℤ) (x : ℝ) :
    evalHom1D (hom1D A B Q cs) ((Q : ℝ) * x - (A : ℝ)) ((B : ℝ) - (Q : ℝ) * x) =
      ((Q : ℝ) * ((B : ℝ) - (A : ℝ))) ^ (cs.length - 1) * eval1D cs x := by
  match cs with
  | [] => simp [hom1D, evalHom1D, eval1D]
  | [c] => simp [hom1D, evalHom1D, eval1D]
  | c :: c' :: cs =>
    have ih := evalHom1D_hom1D A B Q (c' :: cs) x
    have hlen : (scaleList c (powQQ Q (cs.length + 1))).length =
        (mulLin A B (hom1D A B Q (c' :: cs))).length := by
      simp [powQQ_length, mulLin_length, hom1D_length]
    simp only [hom1D]
    rw [evalHom1D_addList hlen, evalHom1D_scaleList, evalHom1D_powQQ, evalHom1D_mulLin, ih]
    simp only [List.length_cons, Nat.add_sub_cancel]
    have huv : ((Q : ℝ) * x - (A : ℝ)) + ((B : ℝ) - (Q : ℝ) * x) = (B : ℝ) - (A : ℝ) := by ring
    have hlin : (A : ℝ) * ((B : ℝ) - (Q : ℝ) * x) + (B : ℝ) * ((Q : ℝ) * x - (A : ℝ)) =
        (Q : ℝ) * ((B : ℝ) - (A : ℝ)) * x := by ring
    rw [huv, hlin]
    simp only [eval1D, pow_succ]
    ring

def check1DBox (cs : List ℤ) (A B Q : ℤ) : Bool :=
  allNonneg1D (hom1D A B Q cs)

theorem check1DBox_sound {cs : List ℤ} {A B Q : ℤ} {x : ℝ}
    (hQ : (0 : ℤ) < Q) (hAB : A < B)
    (hchk : check1DBox cs A B Q = true)
    (hx0 : (A : ℝ) / (Q : ℝ) ≤ x) (hx1 : x ≤ (B : ℝ) / (Q : ℝ)) :
    0 ≤ eval1D cs x := by
  have hQr : (0 : ℝ) < (Q : ℝ) := Int.cast_pos.mpr hQ
  have hBr : (A : ℝ) < (B : ℝ) := Int.cast_lt.mpr hAB
  have hu : 0 ≤ (Q : ℝ) * x - (A : ℝ) := by
    have := (div_le_iff₀ hQr).mp hx0; linarith
  have hv : 0 ≤ (B : ℝ) - (Q : ℝ) * x := by
    have := (le_div_iff₀ hQr).mp hx1; linarith
  have hnn : 0 ≤ evalHom1D (hom1D A B Q cs) ((Q : ℝ) * x - (A : ℝ)) ((B : ℝ) - (Q : ℝ) * x) :=
    evalHom1D_nonneg hchk hu hv
  rw [evalHom1D_hom1D] at hnn
  have hS : 0 < ((Q : ℝ) * ((B : ℝ) - (A : ℝ))) ^ (cs.length - 1) := by
    apply pow_pos; nlinarith
  exact nonneg_of_mul_nonneg_right hnn hS

inductive Cert1D where
  | leaf : Cert1D
  | split : Cert1D → Cert1D → Cert1D
  deriving Repr

def check1DCert (cs : List ℤ) : ℤ → ℤ → ℤ → Cert1D → Bool
  | A, B, Q, .leaf => check1DBox cs A B Q
  | A, B, Q, .split l r =>
    if (A + B) % 2 = 0 then
      let M := (A + B) / 2
      check1DCert cs A M Q l && check1DCert cs M B Q r
    else
      check1DCert cs (2 * A) (A + B) (2 * Q) l && check1DCert cs (A + B) (2 * B) (2 * Q) r

theorem check1DCert_sound {cs : List ℤ} {A B Q : ℤ} {cert : Cert1D} {x : ℝ}
    (hQ : (0 : ℤ) < Q) (hAB : A < B)
    (hchk : check1DCert cs A B Q cert = true)
    (hx0 : (A : ℝ) / (Q : ℝ) ≤ x) (hx1 : x ≤ (B : ℝ) / (Q : ℝ)) :
    0 ≤ eval1D cs x := by
  induction cert generalizing A B Q with
  | leaf => exact check1DBox_sound hQ hAB hchk hx0 hx1
  | split l r ihl ihr =>
    unfold check1DCert at hchk
    split at hchk
    · rename_i heven
      simp only [Bool.and_eq_true] at hchk
      set M : ℤ := (A + B) / 2
      have hAM : A < M := by omega
      have hMB : M < B := by omega
      by_cases hxM : x ≤ (M : ℝ) / (Q : ℝ)
      · exact ihl hQ hAM hchk.1 hx0 hxM
      · exact ihr hQ hMB hchk.2 (le_of_not_ge hxM) hx1
    · simp only [Bool.and_eq_true] at hchk
      have hQ2 : (0 : ℤ) < 2 * Q := by omega
      have hAM : 2 * A < A + B := by omega
      have hMB : A + B < 2 * B := by omega
      have hQr : (0 : ℝ) < (Q : ℝ) := Int.cast_pos.mpr hQ
      have hA_eq : ((2 * A : ℤ) : ℝ) / ((2 * Q : ℤ) : ℝ) = (A : ℝ) / (Q : ℝ) := by
        push_cast; field_simp
      have hB_eq : ((2 * B : ℤ) : ℝ) / ((2 * Q : ℤ) : ℝ) = (B : ℝ) / (Q : ℝ) := by
        push_cast; field_simp
      by_cases hxM : x ≤ ((A + B : ℤ) : ℝ) / ((2 * Q : ℤ) : ℝ)
      · exact ihl hQ2 hAM hchk.1 (hA_eq.symm ▸ hx0) hxM
      · exact ihr hQ2 hMB hchk.2 (le_of_not_ge hxM) (hB_eq.symm ▸ hx1)

def eval2D : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | row :: rows, x, y => eval1D row y + x * eval2D rows x y

def evalHom2D : List (List ℤ) → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | row :: rows, ux, vx, uy, vy =>
      evalHom1D row uy vy * vx ^ rows.length + ux * evalHom2D rows ux vx uy vy

theorem evalHom2D_nonneg {m : List (List ℤ)} {ux vx uy vy : ℝ}
    (hm : allNonneg2D m = true) (hux : 0 ≤ ux) (hvx : 0 ≤ vx) (huy : 0 ≤ uy) (hvy : 0 ≤ vy) :
    0 ≤ evalHom2D m ux vx uy vy := by
  induction m with
  | nil => simp [evalHom2D]
  | cons row rows ih =>
    simp only [allNonneg2D, List.all_cons, Bool.and_eq_true] at hm
    simp only [evalHom2D]
    have hrow : 0 ≤ evalHom1D row uy vy := evalHom1D_nonneg hm.1 huy hvy
    have hrest : 0 ≤ evalHom2D rows ux vx uy vy := ih hm.2
    positivity

def addMat : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | r1 :: rs1, r2 :: rs2 => addList r1 r2 :: addMat rs1 rs2
  | [], rs2 => rs2
  | rs1, [] => rs1

def scaleMat (k : ℤ) (m : List (List ℤ)) : List (List ℤ) := m.map (scaleList k)

def tensorRow (row : List ℤ) (cs : List ℤ) : List (List ℤ) :=
  cs.map (fun k => scaleList k row)

def mulLinMat (a b : ℤ) (m : List (List ℤ)) : List (List ℤ) :=
  addMat (scaleMat a m ++ [[]]) ([] :: scaleMat b m)

def AllRowLen (n : ℕ) (m : List (List ℤ)) : Prop :=
  ∀ r ∈ m, r.length = n

theorem AllRowLen_scaleMat {n : ℕ} (k : ℤ) {m : List (List ℤ)} (hm : AllRowLen n m) :
    AllRowLen n (scaleMat k m) := by
  intro r hr
  simp only [scaleMat, List.mem_map] at hr
  rcases hr with ⟨r0, hr0, rfl⟩
  simp [hm r0 hr0]

theorem addMat_length {m1 m2 : List (List ℤ)} (h : m1.length = m2.length) :
    (addMat m1 m2).length = m1.length := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp at h
  | cons r1 rs1 ih =>
    cases m2 with
    | nil => simp at h
    | cons r2 rs2 =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [addMat, ih h]

theorem evalHom2D_addMat {m1 m2 : List (List ℤ)}
    (hlen : m1.length = m2.length)
    (hr : ∀ i (h1 : i < m1.length) (h2 : i < m2.length),
      (m1[i]'h1).length = (m2[i]'h2).length ∨ m1[i]'h1 = [] ∨ m2[i]'h2 = [])
    (ux vx uy vy : ℝ) :
    evalHom2D (addMat m1 m2) ux vx uy vy =
      evalHom2D m1 ux vx uy vy + evalHom2D m2 ux vx uy vy := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => simp [addMat, evalHom2D]
    | cons _ _ => simp at hlen
  | cons r1 rs1 ih =>
    cases m2 with
    | nil => simp at hlen
    | cons r2 rs2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hhead := hr 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at hhead
      have htail : ∀ i (h1 : i < rs1.length) (h2 : i < rs2.length),
          (rs1[i]'h1).length = (rs2[i]'h2).length ∨ rs1[i]'h1 = [] ∨ rs2[i]'h2 = [] := by
        intro i h1 h2
        have := hr (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        simpa using this
      have hrow : evalHom1D (addList r1 r2) uy vy = evalHom1D r1 uy vy + evalHom1D r2 uy vy := by
        rcases hhead with h | rfl | rfl
        · exact evalHom1D_addList h uy vy
        · simp [addList, evalHom1D]
        · cases r1 <;> simp [addList, evalHom1D]
      simp only [addMat, evalHom2D, addMat_length hlen, hrow, ih hlen htail, hlen]
      ring

theorem evalHom2D_scaleMat (k : ℤ) (m : List (List ℤ)) (ux vx uy vy : ℝ) :
    evalHom2D (scaleMat k m) ux vx uy vy = (k : ℝ) * evalHom2D m ux vx uy vy := by
  induction m with
  | nil => simp [scaleMat, evalHom2D]
  | cons r rs ih =>
    simp only [scaleMat, List.map_cons, evalHom2D, List.length_map, evalHom1D_scaleList] at ih ⊢
    rw [ih]
    ring

theorem evalHom2D_tensorRow (row cs : List ℤ) (ux vx uy vy : ℝ) :
    evalHom2D (tensorRow row cs) ux vx uy vy = evalHom1D row uy vy * evalHom1D cs ux vx := by
  induction cs with
  | nil => simp [tensorRow, evalHom2D, evalHom1D]
  | cons c cs ih =>
    simp only [tensorRow, List.map_cons, evalHom2D, evalHom1D, List.length_map,
      evalHom1D_scaleList] at ih ⊢
    rw [ih]
    ring

theorem evalHom2D_append_nil (m : List (List ℤ)) (ux vx uy vy : ℝ) :
    evalHom2D (m ++ [[]]) ux vx uy vy = vx * evalHom2D m ux vx uy vy := by
  induction m with
  | nil => simp [evalHom2D, evalHom1D]
  | cons r rs ih =>
    simp only [List.cons_append, evalHom2D, List.length_append, List.length_singleton, ih]
    ring

theorem evalHom2D_cons_nil (m : List (List ℤ)) (ux vx uy vy : ℝ) :
    evalHom2D ([] :: m) ux vx uy vy = ux * evalHom2D m ux vx uy vy := by
  simp [evalHom2D, evalHom1D]

theorem mulLinMat_length (a b : ℤ) (m : List (List ℤ)) :
    (mulLinMat a b m).length = m.length + 1 := by
  unfold mulLinMat
  have hlen : (scaleMat a m ++ [[]]).length = ([] :: scaleMat b m).length := by
    simp [scaleMat]
  rw [addMat_length hlen]
  simp [scaleMat]

private theorem addMat_shift_allRowLen {n : ℕ}
    (x : List ℤ) (xs : List (List ℤ)) (y : List ℤ) (ys : List (List ℤ))
    (hlen : xs.length = ys.length)
    (hxs : AllRowLen n (x :: xs)) (hys : AllRowLen n (y :: ys)) :
    AllRowLen n (addMat ((x :: xs) ++ [[]]) ([] :: (y :: ys))) := by
  have hx : x.length = n := hxs x (by simp)
  have hxs' : AllRowLen n xs := fun r hr => hxs r (by simp [hr])
  have htail : ∀ (us vs : List (List ℤ)) (v0 : List ℤ),
      us.length = vs.length → AllRowLen n us → AllRowLen n (v0 :: vs) →
      AllRowLen n (addMat (us ++ [[]]) (v0 :: vs)) := by
    intro us
    induction us with
    | nil =>
      intro vs v0 hL _ hv
      cases vs with
      | nil =>
        intro r hr
        simp only [List.nil_append, addMat, addList, List.mem_singleton] at hr
        subst hr
        exact hv r (by simp)
      | cons _ _ => simp at hL
    | cons u us ih =>
      intro vs v0 hL hu hv
      cases vs with
      | nil => simp at hL
      | cons v vs =>
        simp only [List.length_cons, Nat.succ.injEq] at hL
        intro r hr
        simp only [List.cons_append, addMat, List.mem_cons] at hr
        rcases hr with rfl | hr
        · have hu0 : u.length = n := hu u (by simp)
          have hv0 : v0.length = n := hv v0 (by simp)
          rw [addList_length (hu0.trans hv0.symm)]; exact hu0
        · exact ih vs v hL (fun q hq => hu q (by simp [hq]))
            (fun q hq => hv q (by simp [hq])) r hr
  intro r hr
  simp only [List.cons_append, addMat, List.mem_cons] at hr
  rcases hr with rfl | hr
  · cases x <;> simp [addList] at hx ⊢ <;> exact hx
  · exact htail xs ys y hlen hxs' hys r hr

theorem mulLinMat_allRowLen {n : ℕ} (a b : ℤ) {m : List (List ℤ)}
    (hm : AllRowLen n m) (hmne : m ≠ []) :
    AllRowLen n (mulLinMat a b m) := by
  unfold mulLinMat
  cases m with
  | nil => exact absurd rfl hmne
  | cons r0 rs =>
    exact addMat_shift_allRowLen (scaleList a r0) (scaleMat a rs) (scaleList b r0) (scaleMat b rs)
      (by simp [scaleMat]) (AllRowLen_scaleMat a hm) (AllRowLen_scaleMat b hm)

theorem evalHom2D_mulLinMat {n : ℕ} (a b : ℤ) {m : List (List ℤ)} (hm : AllRowLen n m)
    (ux vx uy vy : ℝ) :
    evalHom2D (mulLinMat a b m) ux vx uy vy =
      ((a : ℝ) * vx + (b : ℝ) * ux) * evalHom2D m ux vx uy vy := by
  unfold mulLinMat
  have hlen : (scaleMat a m ++ [[]]).length = ([] :: scaleMat b m).length := by simp [scaleMat]
  rw [evalHom2D_addMat hlen]
  · rw [evalHom2D_append_nil, evalHom2D_cons_nil, evalHom2D_scaleMat, evalHom2D_scaleMat]
    ring
  · intro i hi1 hi2
    by_cases hi0 : i = 0
    · subst hi0; right; right; simp
    · by_cases hilast : i = m.length
      · subst hilast; right; left
        have hL : (scaleMat a m).length = m.length := by simp [scaleMat]
        simp [List.getElem_append_right (le_of_eq hL), hL]
      · left
        have hi_lt : i < m.length := by
          simp only [List.length_append, scaleMat, List.length_map, List.length_singleton] at hi1
          omega
        have hL : i < (scaleMat a m).length := by simpa [scaleMat] using hi_lt
        rw [List.getElem_append_left hL]
        have hr1 : (m[i]'hi_lt).length = n := hm _ (List.getElem_mem _)
        cases i with
        | zero => exact absurd rfl hi0
        | succ k =>
          have hk : k < m.length := by omega
          have hr2 : (m[k]'hk).length = n := hm _ (List.getElem_mem _)
          simp [scaleMat, hr1, hr2]

def homOuter (Ax Bx Qx : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | [row] => [row]
  | row :: row' :: rows =>
      addMat (tensorRow row (powQQ Qx (rows.length + 1)))
        (mulLinMat Ax Bx (homOuter Ax Bx Qx (row' :: rows)))

theorem homOuter_length (Ax Bx Qx : ℤ) (m : List (List ℤ)) :
    (homOuter Ax Bx Qx m).length = m.length := by
  match m with
  | [] => rfl
  | [_] => rfl
  | row :: row' :: rows =>
    have ih := homOuter_length Ax Bx Qx (row' :: rows)
    simp only [homOuter]
    have hlen : (tensorRow row (powQQ Qx (rows.length + 1))).length =
        (mulLinMat Ax Bx (homOuter Ax Bx Qx (row' :: rows))).length := by
      simp [tensorRow, powQQ_length, mulLinMat_length, ih]
    rw [addMat_length hlen]
    simp [tensorRow, powQQ_length]

theorem homOuter_allRowLen {n : ℕ} (Ax Bx Qx : ℤ) (m : List (List ℤ)) (hm : AllRowLen n m) :
    AllRowLen n (homOuter Ax Bx Qx m) := by
  match m with
  | [] => exact hm
  | [row] => exact hm
  | row :: row' :: rows =>
    have hm_tail : AllRowLen n (row' :: rows) := fun r hr => hm r (List.mem_cons_of_mem _ hr)
    have ih := homOuter_allRowLen Ax Bx Qx (row' :: rows) hm_tail
    have hrow : row.length = n := hm row (by simp)
    have hne : homOuter Ax Bx Qx (row' :: rows) ≠ [] := by
      intro h; have := homOuter_length Ax Bx Qx (row' :: rows); rw [h] at this; simp at this
    have hmul : AllRowLen n (mulLinMat Ax Bx (homOuter Ax Bx Qx (row' :: rows))) :=
      mulLinMat_allRowLen Ax Bx ih hne
    have htens : AllRowLen n (tensorRow row (powQQ Qx (rows.length + 1))) := by
      intro r hr
      simp only [tensorRow, List.mem_map] at hr
      rcases hr with ⟨k, _, rfl⟩
      simp [hrow]
    have hlen : (tensorRow row (powQQ Qx (rows.length + 1))).length =
        (mulLinMat Ax Bx (homOuter Ax Bx Qx (row' :: rows))).length := by
      simp [tensorRow, powQQ_length, mulLinMat_length, homOuter_length]
    simp only [homOuter]
    have hadd : ∀ (xs ys : List (List ℤ)),
        xs.length = ys.length → AllRowLen n xs → AllRowLen n ys → AllRowLen n (addMat xs ys) := by
      intro xs
      induction xs with
      | nil =>
        intro ys hL _ _
        cases ys with | nil => intro r hr; simp [addMat] at hr | cons _ _ => simp at hL
      | cons x xs ihA =>
        intro ys hL hAx hAy
        cases ys with
        | nil => simp at hL
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hL
          intro r hr
          simp only [addMat, List.mem_cons] at hr
          rcases hr with rfl | hr
          · have hx : x.length = n := hAx x (by simp)
            have hy : y.length = n := hAy y (by simp)
            rw [addList_length (hx.trans hy.symm)]; exact hx
          · exact ihA ys hL (fun r hr => hAx r (by simp [hr]))
              (fun r hr => hAy r (by simp [hr])) r hr
    exact hadd _ _ hlen htens hmul

theorem evalHom2D_homOuter {n : ℕ} (Ax Bx Qx : ℤ) (m : List (List ℤ))
    (hm : AllRowLen n m) (x uy vy : ℝ) :
    evalHom2D (homOuter Ax Bx Qx m) ((Qx : ℝ) * x - (Ax : ℝ)) ((Bx : ℝ) - (Qx : ℝ) * x) uy vy =
      ((Qx : ℝ) * ((Bx : ℝ) - (Ax : ℝ))) ^ (m.length - 1) *
        (m.foldr (fun row acc => evalHom1D row uy vy + x * acc) 0) := by
  match m with
  | [] => simp [homOuter, evalHom2D]
  | [row] => simp [homOuter, evalHom2D]
  | row :: row' :: rows =>
    have hm_tail : AllRowLen n (row' :: rows) := fun r hr => hm r (List.mem_cons_of_mem _ hr)
    have ih := evalHom2D_homOuter Ax Bx Qx (row' :: rows) hm_tail x uy vy
    have ih_len := homOuter_allRowLen Ax Bx Qx (row' :: rows) hm_tail
    have hrow : row.length = n := hm row (by simp)
    have hne : homOuter Ax Bx Qx (row' :: rows) ≠ [] := by
      intro h; have := homOuter_length Ax Bx Qx (row' :: rows); rw [h] at this; simp at this
    have hmul_len : AllRowLen n (mulLinMat Ax Bx (homOuter Ax Bx Qx (row' :: rows))) :=
      mulLinMat_allRowLen Ax Bx ih_len hne
    have htens_len : AllRowLen n (tensorRow row (powQQ Qx (rows.length + 1))) := by
      intro r hr; simp only [tensorRow, List.mem_map] at hr
      rcases hr with ⟨k, _, rfl⟩; simp [hrow]
    have hlen : (tensorRow row (powQQ Qx (rows.length + 1))).length =
        (mulLinMat Ax Bx (homOuter Ax Bx Qx (row' :: rows))).length := by
      simp [tensorRow, powQQ_length, mulLinMat_length, homOuter_length]
    simp only [homOuter]
    rw [evalHom2D_addMat hlen]
    · rw [evalHom2D_tensorRow, evalHom1D_powQQ, evalHom2D_mulLinMat Ax Bx ih_len, ih]
      simp only [List.length_cons, Nat.add_sub_cancel, List.foldr_cons]
      have huv : ((Qx : ℝ) * x - (Ax : ℝ)) + ((Bx : ℝ) - (Qx : ℝ) * x) = (Bx : ℝ) - (Ax : ℝ) := by
        ring
      have hlin : (Ax : ℝ) * ((Bx : ℝ) - (Qx : ℝ) * x) +
          (Bx : ℝ) * ((Qx : ℝ) * x - (Ax : ℝ)) =
          (Qx : ℝ) * ((Bx : ℝ) - (Ax : ℝ)) * x := by ring
      rw [huv, hlin, pow_succ]
      ring
    · intro i hi1 hi2
      left
      exact (htens_len _ (List.getElem_mem hi1)).trans (hmul_len _ (List.getElem_mem hi2)).symm

def padRow (n : ℕ) (row : List ℤ) : List ℤ :=
  row ++ List.replicate (n - row.length) 0

theorem eval1D_replicate_zero (k : ℕ) (y : ℝ) :
    eval1D (List.replicate k 0) y = 0 := by
  induction k with
  | zero => simp [eval1D]
  | succ k ih => simp [List.replicate_succ, eval1D, ih]

theorem eval1D_append_zeros (row : List ℤ) (k : ℕ) (y : ℝ) :
    eval1D (row ++ List.replicate k 0) y = eval1D row y := by
  induction row with
  | nil => simp [eval1D, eval1D_replicate_zero]
  | cons c cs ih => simp [eval1D, ih]

theorem eval1D_padRow (n : ℕ) (row : List ℤ) (y : ℝ) :
    eval1D (padRow n row) y = eval1D row y :=
  eval1D_append_zeros row (n - row.length) y

def maxRowLen (p : List (List ℤ)) : ℕ :=
  p.foldl (fun acc r => max acc r.length) 0

theorem le_maxRowLen_aux (p : List (List ℤ)) (init : ℕ) :
    init ≤ p.foldl (fun acc r => max acc r.length) init ∧
    ∀ r ∈ p, r.length ≤ p.foldl (fun acc r => max acc r.length) init := by
  induction p generalizing init with
  | nil => simp
  | cons row rows ih =>
    simp only [List.foldl_cons]
    have h1 := ih (max init row.length)
    refine ⟨le_trans (le_max_left _ _) h1.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_trans (le_max_right _ _) h1.1
    · exact h1.2 r hr

def pad2D (p : List (List ℤ)) : List (List ℤ) :=
  let n := maxRowLen p
  p.map (padRow n)

theorem pad2D_allRowLen (p : List (List ℤ)) : AllRowLen (maxRowLen p) (pad2D p) := by
  intro r hr
  simp only [pad2D, List.mem_map] at hr
  rcases hr with ⟨r0, hr0, rfl⟩
  have hle : r0.length ≤ maxRowLen p := (le_maxRowLen_aux p 0).2 r0 hr0
  simp [padRow, hle]

def hom2D (Ax Bx Qx Ay By Qy : ℤ) (p : List (List ℤ)) : List (List ℤ) :=
  homOuter Ax Bx Qx ((pad2D p).map (hom1D Ay By Qy))

def check2DBox (p : List (List ℤ)) (Ax Bx Qx Ay By Qy : ℤ) : Bool :=
  allNonneg2D (hom2D Ax Bx Qx Ay By Qy p)

theorem check2DBox_sound {p : List (List ℤ)} {Ax Bx Qx Ay By Qy : ℤ} {x y : ℝ}
    (hQx : (0 : ℤ) < Qx) (hAxBx : Ax < Bx)
    (hQy : (0 : ℤ) < Qy) (hAyBy : Ay < By)
    (hchk : check2DBox p Ax Bx Qx Ay By Qy = true)
    (hx0 : (Ax : ℝ) / (Qx : ℝ) ≤ x) (hx1 : x ≤ (Bx : ℝ) / (Qx : ℝ))
    (hy0 : (Ay : ℝ) / (Qy : ℝ) ≤ y) (hy1 : y ≤ (By : ℝ) / (Qy : ℝ)) :
    0 ≤ eval2D p x y := by
  have hQxr : (0 : ℝ) < (Qx : ℝ) := Int.cast_pos.mpr hQx
  have hQyr : (0 : ℝ) < (Qy : ℝ) := Int.cast_pos.mpr hQy
  have hBxr : (Ax : ℝ) < (Bx : ℝ) := Int.cast_lt.mpr hAxBx
  have hByr : (Ay : ℝ) < (By : ℝ) := Int.cast_lt.mpr hAyBy
  set ux := (Qx : ℝ) * x - (Ax : ℝ)
  set vx := (Bx : ℝ) - (Qx : ℝ) * x
  set uy := (Qy : ℝ) * y - (Ay : ℝ)
  set vy := (By : ℝ) - (Qy : ℝ) * y
  have hux : 0 ≤ ux := by have := (div_le_iff₀ hQxr).mp hx0; linarith
  have hvx : 0 ≤ vx := by have := (le_div_iff₀ hQxr).mp hx1; linarith
  have huy : 0 ≤ uy := by have := (div_le_iff₀ hQyr).mp hy0; linarith
  have hvy : 0 ≤ vy := by have := (le_div_iff₀ hQyr).mp hy1; linarith
  have hnn : 0 ≤ evalHom2D (hom2D Ax Bx Qx Ay By Qy p) ux vx uy vy :=
    evalHom2D_nonneg hchk hux hvx huy hvy
  set n := maxRowLen p
  have hpad : AllRowLen n (pad2D p) := pad2D_allRowLen p
  have hrowsY : AllRowLen n ((pad2D p).map (hom1D Ay By Qy)) := by
    intro r hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨r0, hr0, rfl⟩
    rw [hom1D_length]
    exact hpad r0 hr0
  unfold hom2D at hnn
  rw [evalHom2D_homOuter Ax Bx Qx _ hrowsY x uy vy] at hnn
  have hfold : ((pad2D p).map (hom1D Ay By Qy)).foldr
      (fun row acc => evalHom1D row uy vy + x * acc) 0 =
      ((Qy : ℝ) * ((By : ℝ) - (Ay : ℝ))) ^ (n - 1) * eval2D p x y := by
    unfold pad2D
    have haux : ∀ (qs : List (List ℤ)), (∀ r ∈ qs, r.length ≤ n) →
        ((qs.map (padRow n)).map (hom1D Ay By Qy)).foldr
          (fun row acc => evalHom1D row uy vy + x * acc) 0 =
        ((Qy : ℝ) * ((By : ℝ) - (Ay : ℝ))) ^ (n - 1) * eval2D qs x y := by
      intro qs hqs
      induction qs with
      | nil => simp [eval2D]
      | cons r rs ih =>
        have hr_le : r.length ≤ n := hqs r (by simp)
        have hpad_len : (padRow n r).length = n := by simp [padRow, hr_le]
        simp only [List.map_cons, List.foldr_cons, eval2D]
        rw [evalHom1D_hom1D, hpad_len, eval1D_padRow,
            ih (fun q hq => hqs q (List.mem_cons_of_mem _ hq))]
        ring
    exact haux p (le_maxRowLen_aux p 0).2
  rw [hfold] at hnn
  have hSx : 0 < ((Qx : ℝ) * ((Bx : ℝ) - (Ax : ℝ))) ^
      (((pad2D p).map (hom1D Ay By Qy)).length - 1) := by apply pow_pos; nlinarith
  have hSy : 0 < ((Qy : ℝ) * ((By : ℝ) - (Ay : ℝ))) ^ (n - 1) := by apply pow_pos; nlinarith
  have hS : 0 < ((Qx : ℝ) * ((Bx : ℝ) - (Ax : ℝ))) ^
      (((pad2D p).map (hom1D Ay By Qy)).length - 1) *
      ((Qy : ℝ) * ((By : ℝ) - (Ay : ℝ))) ^ (n - 1) := mul_pos hSx hSy
  rw [← mul_assoc] at hnn
  exact nonneg_of_mul_nonneg_right hnn hS

inductive Cert2D where
  | leaf : Cert2D
  | splitX : Cert2D → Cert2D → Cert2D
  | splitY : Cert2D → Cert2D → Cert2D
  deriving Repr

def Cert2D.splitXY (ll lh hl hh : Cert2D) : Cert2D :=
  .splitX (.splitY ll lh) (.splitY hl hh)

def check2DCert (p : List (List ℤ)) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Cert2D → Bool
  | Ax, Bx, Qx, Ay, By, Qy, .leaf => check2DBox p Ax Bx Qx Ay By Qy
  | Ax, Bx, Qx, Ay, By, Qy, .splitX l r =>
    if (Ax + Bx) % 2 = 0 then
      let M := (Ax + Bx) / 2
      check2DCert p Ax M Qx Ay By Qy l && check2DCert p M Bx Qx Ay By Qy r
    else
      check2DCert p (2 * Ax) (Ax + Bx) (2 * Qx) Ay By Qy l &&
      check2DCert p (Ax + Bx) (2 * Bx) (2 * Qx) Ay By Qy r
  | Ax, Bx, Qx, Ay, By, Qy, .splitY b t =>
    if (Ay + By) % 2 = 0 then
      let M := (Ay + By) / 2
      check2DCert p Ax Bx Qx Ay M Qy b && check2DCert p Ax Bx Qx M By Qy t
    else
      check2DCert p Ax Bx Qx (2 * Ay) (Ay + By) (2 * Qy) b &&
      check2DCert p Ax Bx Qx (Ay + By) (2 * By) (2 * Qy) t

theorem check2DCert_sound {p : List (List ℤ)} {Ax Bx Qx Ay By Qy : ℤ} {cert : Cert2D} {x y : ℝ}
    (hQx : (0 : ℤ) < Qx) (hAxBx : Ax < Bx)
    (hQy : (0 : ℤ) < Qy) (hAyBy : Ay < By)
    (hchk : check2DCert p Ax Bx Qx Ay By Qy cert = true)
    (hx0 : (Ax : ℝ) / (Qx : ℝ) ≤ x) (hx1 : x ≤ (Bx : ℝ) / (Qx : ℝ))
    (hy0 : (Ay : ℝ) / (Qy : ℝ) ≤ y) (hy1 : y ≤ (By : ℝ) / (Qy : ℝ)) :
    0 ≤ eval2D p x y := by
  induction cert generalizing Ax Bx Qx Ay By Qy with
  | leaf => exact check2DBox_sound hQx hAxBx hQy hAyBy hchk hx0 hx1 hy0 hy1
  | splitX l r ihl ihr =>
    unfold check2DCert at hchk
    split at hchk
    · rename_i heven
      simp only [Bool.and_eq_true] at hchk
      set M : ℤ := (Ax + Bx) / 2
      have hAM : Ax < M := by omega
      have hMB : M < Bx := by omega
      by_cases hxM : x ≤ (M : ℝ) / (Qx : ℝ)
      · exact ihl hQx hAM hQy hAyBy hchk.1 hx0 hxM hy0 hy1
      · exact ihr hQx hMB hQy hAyBy hchk.2 (le_of_not_ge hxM) hx1 hy0 hy1
    · simp only [Bool.and_eq_true] at hchk
      have hQ2 : (0 : ℤ) < 2 * Qx := by omega
      have hAM : 2 * Ax < Ax + Bx := by omega
      have hMB : Ax + Bx < 2 * Bx := by omega
      have hQxr : (0 : ℝ) < (Qx : ℝ) := Int.cast_pos.mpr hQx
      have hA_eq : ((2 * Ax : ℤ) : ℝ) / ((2 * Qx : ℤ) : ℝ) = (Ax : ℝ) / (Qx : ℝ) := by
        push_cast; field_simp
      have hB_eq : ((2 * Bx : ℤ) : ℝ) / ((2 * Qx : ℤ) : ℝ) = (Bx : ℝ) / (Qx : ℝ) := by
        push_cast; field_simp
      by_cases hxM : x ≤ ((Ax + Bx : ℤ) : ℝ) / ((2 * Qx : ℤ) : ℝ)
      · exact ihl hQ2 hAM hQy hAyBy hchk.1 (hA_eq.symm ▸ hx0) hxM hy0 hy1
      · exact ihr hQ2 hMB hQy hAyBy hchk.2 (le_of_not_ge hxM) (hB_eq.symm ▸ hx1) hy0 hy1
  | splitY b t ihb iht =>
    unfold check2DCert at hchk
    split at hchk
    · rename_i heven
      simp only [Bool.and_eq_true] at hchk
      set M : ℤ := (Ay + By) / 2
      have hAM : Ay < M := by omega
      have hMB : M < By := by omega
      by_cases hyM : y ≤ (M : ℝ) / (Qy : ℝ)
      · exact ihb hQx hAxBx hQy hAM hchk.1 hx0 hx1 hy0 hyM
      · exact iht hQx hAxBx hQy hMB hchk.2 hx0 hx1 (le_of_not_ge hyM) hy1
    · simp only [Bool.and_eq_true] at hchk
      have hQ2 : (0 : ℤ) < 2 * Qy := by omega
      have hAM : 2 * Ay < Ay + By := by omega
      have hMB : Ay + By < 2 * By := by omega
      have hQyr : (0 : ℝ) < (Qy : ℝ) := Int.cast_pos.mpr hQy
      have hA_eq : ((2 * Ay : ℤ) : ℝ) / ((2 * Qy : ℤ) : ℝ) = (Ay : ℝ) / (Qy : ℝ) := by
        push_cast; field_simp
      have hB_eq : ((2 * By : ℤ) : ℝ) / ((2 * Qy : ℤ) : ℝ) = (By : ℝ) / (Qy : ℝ) := by
        push_cast; field_simp
      by_cases hyM : y ≤ ((Ay + By : ℤ) : ℝ) / ((2 * Qy : ℤ) : ℝ)
      · exact ihb hQx hAxBx hQ2 hAM hchk.1 hx0 hx1 (hA_eq.symm ▸ hy0) hyM
      · exact iht hQx hAxBx hQ2 hMB hchk.2 hx0 hx1 (le_of_not_ge hyM) (hB_eq.symm ▸ hy1)

def evalTail : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | row :: rows, x, u => eval1D row x + u * evalTail rows x u

def checkTailBox (rows : List (List ℤ)) (Ax Bx Qx : ℤ) : Bool :=
  rows.all (fun row => check1DBox row Ax Bx Qx)

theorem checkTailBox_sound {rows : List (List ℤ)} {Ax Bx Qx : ℤ} {x u : ℝ}
    (hQx : (0 : ℤ) < Qx) (hAxBx : Ax < Bx)
    (hchk : checkTailBox rows Ax Bx Qx = true)
    (hx0 : (Ax : ℝ) / (Qx : ℝ) ≤ x) (hx1 : x ≤ (Bx : ℝ) / (Qx : ℝ))
    (hu : 0 ≤ u) :
    0 ≤ evalTail rows x u := by
  induction rows with
  | nil => simp [evalTail]
  | cons row rows ih =>
    simp only [checkTailBox, List.all_cons, Bool.and_eq_true] at hchk
    simp only [evalTail]
    have hrow : 0 ≤ eval1D row x := check1DBox_sound hQx hAxBx hchk.1 hx0 hx1
    have hrest : 0 ≤ evalTail rows x u := ih hchk.2
    positivity

theorem exists_unit_param {lo hi y : ℝ} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y = lo + s * (hi - lo) := by
  by_cases h : lo = hi
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    linarith
  · have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (le_trans hlo hhi) h)
    refine ⟨(y - lo) / (hi - lo), div_nonneg (by linarith) (le_of_lt hpos),
      (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp [ne_of_gt hpos]
    ring

theorem blowup_unit_square {Q : ℝ → ℝ → ℝ} {k : ℕ} {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h00 : 0 ≤ Q 0 0)
    (hS1 : ∀ u' s : ℝ, 0 ≤ u' → u' ≤ 1 → 0 ≤ s → s ≤ 1 →
      ∃ r : ℝ, 0 ≤ r ∧ Q u' (s * u') = u' ^ k * r)
    (hS2 : ∀ s v' : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ v' → v' ≤ 1 →
      ∃ r : ℝ, 0 ≤ r ∧ Q (s * v') v' = v' ^ k * r) :
    0 ≤ Q u v := by
  by_cases hvu : v ≤ u
  · by_cases hu_eq : u = 0
    · have hv_eq : v = 0 := by linarith
      simpa [hu_eq, hv_eq] using h00
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
      obtain ⟨r, hr, heq⟩ := hS1 u (v / u) hu0 hu1
        (div_nonneg hv0 (le_of_lt hupos)) ((div_le_one hupos).mpr hvu)
      have hv_eq : v / u * u = v := div_mul_cancel₀ v (ne_of_gt hupos)
      rw [hv_eq] at heq
      rw [heq]
      positivity
  · have huv : u ≤ v := le_of_not_ge hvu
    have hvpos : 0 < v := lt_of_le_of_lt hu0 (lt_of_not_ge hvu)
    obtain ⟨r, hr, heq⟩ := hS2 (u / v) v
      (div_nonneg hu0 (le_of_lt hvpos)) ((div_le_one hvpos).mpr huv) hv0 hv1
    have hu_eq : u / v * v = u := div_mul_cancel₀ u (ne_of_gt hvpos)
    rw [hu_eq] at heq
    rw [heq]
    positivity

theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
    exact hnn t (interior_subset ht)

theorem antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Icc a b, f' t ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
    exact hnp t (interior_subset ht)

theorem monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ t ∈ Set.Ici a, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ici a, 0 ≤ f' t) :
    MonotoneOn f (Set.Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
    exact hnn t (interior_subset ht)

theorem antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ t ∈ Set.Ici a, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Ici a, f' t ≤ 0) :
    AntitoneOn f (Set.Ici a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici a)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
    exact hnp t (interior_subset ht)

theorem taylor_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

theorem exp_ge_D2 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := taylor_le_exp hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_ge_D3 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := taylor_le_exp hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_ge_D4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := taylor_le_exp hx 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_ge_D5 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have h := taylor_le_exp hx 6
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_ge_D6 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have h := taylor_le_exp hx 7
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_Ici_of_hasDerivAt_nonneg (f' := fun t => -1 + t + Real.exp (-t))
    · intro t _
      have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        convert this using 1; ring
      have hc : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).fun_neg.exp
      convert (ha.fun_add hb).fun_sub hc using 1; ring
    · intro t _
      have := Real.add_one_le_exp (-t)
      linarith
  have h0x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [g, neg_zero, Real.exp_zero] at h0x
  linarith

theorem exp_le_deg3 {B C x : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B)
    (hC : 1 / 2 ≤ C * (3 - B)) (hC0 : 0 ≤ C) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + C * x ^ 3 := by
  let P : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + C * t ^ 3
  let f : ℝ → ℝ := fun t => Real.exp (-t) * P t
  have hmono : MonotoneOn f (Set.Icc 0 B) := by
    apply monotoneOn_Icc_of_hasDerivAt_nonneg
      (f' := fun t => Real.exp (-t) * (t ^ 2 * (C * (3 - t) - 1 / 2)))
    · intro t _
      have hE : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).fun_neg.exp
      have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const (2 : ℝ); convert this using 1; ring
      have h3 : HasDerivAt (fun s : ℝ => C * s ^ 3) (3 * C * t ^ 2) t := by
        have := (hasDerivAt_pow 3 t).const_mul C; convert this using 1; ring
      have hP : HasDerivAt P (1 + t + 3 * C * t ^ 2) t := (h1.fun_add h2).fun_add h3
      convert hE.fun_mul hP using 1
      simp only [P]; ring
    · intro t ht
      have hlin : 0 ≤ C * (3 - t) - 1 / 2 := by nlinarith [ht.2]
      have hexp : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
      have hsq : 0 ≤ t ^ 2 := sq_nonneg t
      exact mul_nonneg hexp (mul_nonneg hsq hlin)
  have h0B : (0 : ℝ) ≤ B := le_trans hx0 hxB
  have h0x := hmono ⟨le_rfl, h0B⟩ ⟨hx0, hxB⟩ hx0
  simp only [f, P, neg_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0)] at h0x
  have h1 : (1 : ℝ) ≤ Real.exp (-x) * (1 + x + x ^ 2 / 2 + C * x ^ 3) := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have := mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  exact this

theorem exp_le_deg4 {B C x : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B)
    (hC : 1 / 6 ≤ C * (4 - B)) (hC0 : 0 ≤ C) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + C * x ^ 4 := by
  let P : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + C * t ^ 4
  let f : ℝ → ℝ := fun t => Real.exp (-t) * P t
  have hmono : MonotoneOn f (Set.Icc 0 B) := by
    apply monotoneOn_Icc_of_hasDerivAt_nonneg
      (f' := fun t => Real.exp (-t) * (t ^ 3 * (C * (4 - t) - 1 / 6)))
    · intro t _
      have hE : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).fun_neg.exp
      have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const (2 : ℝ); convert this using 1; ring
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
        have := (hasDerivAt_pow 3 t).div_const (6 : ℝ); convert this using 1; ring
      have h4 : HasDerivAt (fun s : ℝ => C * s ^ 4) (4 * C * t ^ 3) t := by
        have := (hasDerivAt_pow 4 t).const_mul C; convert this using 1; ring
      have hP : HasDerivAt P (1 + t + t ^ 2 / 2 + 4 * C * t ^ 3) t :=
        ((h1.fun_add h2).fun_add h3).fun_add h4
      convert hE.fun_mul hP using 1
      simp only [P]; ring
    · intro t ht
      have hlin : 0 ≤ C * (4 - t) - 1 / 6 := by nlinarith [ht.2]
      have hexp : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
      have hcb : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
      exact mul_nonneg hexp (mul_nonneg hcb hlin)
  have h0B : (0 : ℝ) ≤ B := le_trans hx0 hxB
  have h0x := hmono ⟨le_rfl, h0B⟩ ⟨hx0, hxB⟩ hx0
  simp only [f, P, neg_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0)] at h0x
  have h1 : (1 : ℝ) ≤ Real.exp (-x) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + C * x ^ 4) := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have := mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  exact this

theorem exp_le_deg3_on_quarter {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 5 := by
  have := exp_le_deg3 (B := 1 / 4) (C := 1 / 5) hx0 hx1 (by norm_num) (by norm_num)
  linarith

theorem exp_le_deg4_on_quarter {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 22 := by
  have := exp_le_deg4 (B := 1 / 4) (C := 1 / 22) hx0 hx1 (by norm_num) (by norm_num)
  linarith

theorem exp_le_deg4_on_18_25 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 18 / 25) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 18 := by
  have := exp_le_deg4 (B := 18 / 25) (C := 1 / 18) hx0 hx1 (by norm_num) (by norm_num)
  linarith

theorem exp_le_deg4_on_3_10 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 10) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 20 := by
  have := exp_le_deg4 (B := 3 / 10) (C := 1 / 20) hx0 hx1 (by norm_num) (by norm_num)
  linarith

theorem exp_le_deg4_on_third {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 20 := by
  have := exp_le_deg4 (B := 1 / 3) (C := 1 / 20) hx0 hx1 (by norm_num) (by norm_num)
  linarith

end BernsteinCert
end
