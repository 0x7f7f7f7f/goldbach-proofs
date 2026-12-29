import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Ledger

noncomputable section
namespace EMF
namespace Word

variable {A : Type} [CommRing A]

private def coroot (A : Type) [CommRing A] (b : L) : V A := (fun i => (b i : A), 0)

private def decode (f : ℕ → A) (u : Atom) : V A :=
  val f u.2.2 • (if u.1 then coroot A u.2.1 else E A u.2.1)

private def render (f : ℕ → A) (s : List Atom) : V A := (s.map (decode f)).sum

private theorem ad_add (a : L) (u v : V A) : ad a (u + v) = ad a u + ad a v := by
  apply Prod.ext
  · funext i
    simp [ad, mul_add]
  · funext c
    simp only [ad, Prod.snd_add, Pi.add_apply, Prod.fst_add, mul_add, Finset.sum_add_distrib]
    split_ifs <;> ring

private theorem ad_smul (a : L) (s : A) (v : V A) : ad a (s • v) = s • ad a v := by
  apply Prod.ext
  · funext i
    simp [ad, mul_left_comm]
  · funext c
    simp only [ad, Prod.smul_snd, Pi.smul_apply, Prod.smul_fst, smul_eq_mul,
      mul_left_comm _ s, ← Finset.mul_sum]
    split_ifs <;> ring

private theorem step_add (u v : V A) (p : L × A) :
    step (u + v) p = step u p + step v p := by
  simp only [step, ad_add, Prod.snd_add, Pi.add_apply, mul_add, smul_add, add_smul]
  abel

private theorem step_smul (s : A) (u : V A) (p : L × A) :
    step (s • u) p = s • step u p := by
  simp only [step, ad_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  module

private theorem step_zero (p : L × A) : step (0 : V A) p = 0 := by
  simpa using step_smul (0 : A) (0 : V A) p

private theorem ip_expansion (a b : L) :
    ∑ i : I, (D a (e i) + D (e i) a) * b i = ip a b := by
  simp [ip, D, e, Fin.sum_univ_succ]
  ring

private theorem ad_coroot (A : Type) [CommRing A] (a b : L) :
    ad a (coroot A b) = -(ip a b : A) • E A a := by
  have h : (∑ i : I, ((D a (e i) + D (e i) a : ℤ) : A) * (b i : A)) = (ip a b : A) := by
    rw [← ip_expansion a b]
    simp only [Int.cast_sum, Int.cast_mul]
  simp only [Int.cast_add] at h
  apply Prod.ext
  · funext i
    simp [ad, coroot, E]
  · funext c
    by_cases hc : c = a <;> simp [ad, coroot, E, h, hc]

private theorem ad_root (A : Type) [CommRing A] (a b : L) :
    ad a (E A b) =
      if b = -a then -coroot A a
      else if D b b = 1 ∧ D (a+b) (a+b) = 1 then sign A a b • E A (a+b)
      else 0 := by
  apply Prod.ext
  · funext i
    by_cases h : b = -a
    · simp [ad, E, h, coroot]
    · rw [ite_eq_right h]
      split <;> simp [ad, E, Ne.symm h]
  · funext c
    have he : c - a = b ↔ c = a + b := by rw [sub_eq_iff_eq_add, add_comm b]
    by_cases hc : c = a + b
    · rw [hc]
      have hs : a + b - a = b := by abel
      by_cases h : b = -a
      · have hz : D 0 0 ≠ 1 := by simp [D]
        simp [h, ad, E, coroot, hz]
      · rw [ite_eq_right h]
        by_cases hd : D b b = 1 ∧ D (a+b) (a+b) = 1
        · rw [ite_eq_left hd]
          simp [ad, E, hs, hd.1, hd.2, sign]
          split <;> simp
        · have hn : ¬ (D (a+b) (a+b) = 1 ∧ D b b = 1) := fun k => hd k.symm
          rw [ite_eq_right hd]
          simp [ad, E, hs, hn]
    · have hn := mt he.mp hc
      split_ifs <;> simp [ad, E, coroot, hc, hn]

private theorem sign_cast (A : Type) [CommRing A] (a b : L) :
    (sign ℤ a b : A) = sign A a b := by
  unfold sign
  split <;> simp

-- The new atoms give exactly the nonconstant terms of the elementary action.
private theorem grow_eval (f : ℕ → A) (p : L × ℕ) (u : Atom) :
    step (decode f u) (p.1, f p.2) = decode f u + render f (grow p u) := by
  rcases p with ⟨a,n⟩
  rcases u with ⟨tag,b,k,v⟩
  cases tag
  · change step (val f (k,v) • E A b) (a, f n) = _
    rw [step_smul, step, ad_root]
    by_cases h : b = -a
    · rw [ite_eq_left h]
      have hc : (E A b).2 (-a) = 1 := by simp [E, h]
      rw [hc]
      simp [grow, h, render, decode, val]
      module
    · rw [ite_eq_right h]
      have hc : (E A b).2 (-a) = 0 := by simp [E, Ne.symm h]
      by_cases hd : D b b = 1 ∧ D (a+b) (a+b) = 1
      · rw [ite_eq_left hd]
        simp [hc, grow, h, hd.1, hd.2, render, decode, val, sign_cast]
        module
      · rw [ite_eq_right hd]
        simp [hc, grow, h, hd, render, decode]
  · change step (val f (k,v) • coroot A b) (a, f n) = _
    rw [step_smul, step, ad_coroot]
    have hc : (coroot A b).2 (-a) = 0 := rfl
    by_cases h : ip a b = 0
    · simp [hc, grow, h, render, decode]
    · simp [hc, grow, h, render, decode, val]
      module

private theorem render_append (f : ℕ → A) (s t : List Atom) :
    render f (s ++ t) = render f s + render f t := by
  simp [render]

private theorem render_cons (f : ℕ → A) (u : Atom) (s : List Atom) :
    render f (u :: s) = decode f u + render f s := by
  simp [render]

private theorem advance_eval (f : ℕ → A) (s : List Atom) (p : L × ℕ) :
    render f (advance s p) = step (render f s) (p.1, f p.2) := by
  rw [advance, render_append]
  induction s with
  | nil => simp [render, step_zero]
  | cons u s ih =>
    rw [List.flatMap_cons, render_append, render_cons, step_add, ← ih, grow_eval]
    abel

private theorem fold_eval (f : ℕ → A) (s : List Atom) (ps : List (L × ℕ)) :
    render f (ps.foldl advance s) =
      (ps.map fun p => (p.1, f p.2)).foldl step (render f s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih, advance_eval]
    rfl

private theorem render_row (x y : T → A) (s : List Atom) (b : L) :
    (render (input x y) s).2 b = readRow x y (row s b) := by
  induction s with
  | nil => simp [render, readRow, row]
  | cons u s ih =>
    rw [render_cons, Prod.snd_add, Pi.add_apply, ih]
    rcases u with ⟨tag,a,m⟩
    cases tag
    · by_cases h : a = b
      · simp [readRow, row, decode, E, h]
      · simp [readRow, row, decode, E, h, Ne.symm h]
    · simp [readRow, row, decode, coroot]

private theorem chart_map (x y : T → A) :
    ((chartWord (fun i => i.val) (fun i => i.val + 16)).map
      fun p => (p.1, input x y p.2)) = chartWord x y := by
  have hx (i : J) : input x y i.castSucc.val = x i.castSucc := by
    rw [input, dite_eq_left (show i.castSucc.val < 16 from i.isLt)]
  have hy (i : T) : input x y (i.val + 16) = y i := by
    rw [input, dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
  simp only [chartWord, List.map_append, List.map_map, Function.comp_def, hx, hy,
    List.map_cons, List.map_nil]

private theorem eval_of_fold (x y : T → A) (s : List Atom) (ps : List (L × ℕ))
    (r : List (L × A)) (v : V A) (b : L)
    (hr : ps.map (fun p => (p.1, input x y p.2)) = r) (hv : render (input x y) s = v) :
    (r.foldl step v).2 b = readRow x y (row (ps.foldl advance s) b) := by
  rw [← render_row, fold_eval, hr, hv]

theorem eval_tape (x y : T → A) (b : L) :
    ((chartWord x y).foldl step (E A (e 6))).2 b = readRow x y (row tape b) := by
  have h : render (input x y) [(false, e 6, 1, [])] = E A (e 6) := by
    simp [render, decode, val]
  unfold tape
  exact eval_of_fold x y [(false, e 6, 1, [])]
    (chartWord (fun i => i.val) (fun i => i.val + 16)) (chartWord x y) (E A (e 6)) b
    (chart_map x y) h

end Word
end EMF
