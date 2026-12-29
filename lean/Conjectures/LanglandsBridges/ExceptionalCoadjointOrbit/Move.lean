import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Flow
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic

noncomputable section
open scoped Classical
namespace ECO

variable {r n p : ℕ} {a : Fin n → Vec r}
variable {S T : Type} [CommRing S] [CommRing T]

theorem br_wt (ha : Good p a) {i j l : Fin n} (hb : br a p i j l ≠ 0) :
    wt a l = wt a i + wt a j := by
  have he : a l = a i + a j := by
    by_contra h
    exact hb (ite_eq_right h)
  unfold wt
  rw [he, ht_add, Int.toNat_add (ht_pos ha i).le (ht_pos ha j).le]

theorem speed_zero (a : Fin n → Vec r) (p : ℕ) (x : Fin n → S) (L : List (Fin n)) :
    speed a p x 0 L = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    funext l
    simp [speed, ih, move]

theorem speed_map (a : Fin n → Vec r) (p : ℕ) (f : S →+* T)
    (x v : Fin n → S) (L : List (Fin n)) (l : Fin n) :
    f (speed a p x v L l) = speed a p (fun i ↦ f (x i)) (fun i ↦ f (v i)) L l := by
  induction L generalizing l with
  | nil => exact map_zero f
  | cons i L ih =>
    simp only [speed, Pi.add_apply, Pi.single_apply, move, map_add, map_mul, map_sum,
      map_intCast, ih, apply_ite f, map_zero]

private theorem speed_sub_count (ha : Good p a) (x v y u : Fin n → S)
    (L : List (Fin n)) (i : Fin n)
    (hx : ∀ j, wt a j < wt a i → x j = y j)
    (hv : ∀ j, wt a j < wt a i → v j = u j) :
    speed a p x v L i - speed a p y u L i = L.count i • (v i - u i) := by
  induction L generalizing i with
  | nil => simp [speed]
  | cons m L ih =>
    have ht (j : Fin n) (hj : wt a j < wt a i) :
        speed a p x v L j = speed a p y u L j := by
      apply sub_eq_zero.mp
      rw [ih j (fun k hk ↦ hx k (hk.trans hj)) (fun k hk ↦ hv k (hk.trans hj)),
        hv j hj, sub_self, smul_zero]
    have hc : x m * (∑ j, speed a p x v L j * (br a p m j i : S)) =
        y m * (∑ j, speed a p y u L j * (br a p m j i : S)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hb : br a p m j i = 0
      · simp [hb]
      · have hw := br_wt ha hb
        have hm := wt_pos ha m
        have hj := wt_pos ha j
        rw [hx m (by omega), ht j (by omega)]
    rw [speed, speed, Pi.add_apply, Pi.add_apply, move, move, hc]
    by_cases h : m = i
    · subst m
      rw [Pi.single_eq_same, Pi.single_eq_same, List.count_cons_self, succ_nsmul, ← ih i hx hv]
      abel
    · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h), zero_add,
        zero_add, add_sub_add_right_eq_sub, List.count_cons_of_ne h]
      exact ih i hx hv

theorem speed_tall (ha : Good p a) (x : Fin n → S) {v : Fin n → S} (hv : Tall a p v)
    (L : List (Fin n)) : Tall a p (speed a p x v L) := by
  intro i hi
  have h := speed_sub_count ha x v x 0 L i (fun _ _ ↦ rfl) (fun j hj ↦ hv j (hj.trans hi))
  simpa only [speed_zero, Pi.zero_apply, hv i hi, sub_zero, smul_zero] using h

theorem speed_diff (ha : Good p a) (x v y u : Fin n → S) (i : Fin n)
    (hx : ∀ j, wt a j < wt a i → x j = y j)
    (hv : ∀ j, wt a j < wt a i → v j = u j) :
    speed a p x v (order n) i - v i = speed a p y u (order n) i - u i := by
  have hc : (order n).count i = 1 :=
    List.count_eq_one_of_mem (List.nodup_ofFn.mpr Function.injective_id)
      (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have h := speed_sub_count ha x v y u (order n) i hx hv
  rw [hc, one_smul, sub_eq_sub_iff_add_eq_add] at h
  rw [sub_eq_sub_iff_add_eq_add, h, add_comm (v i)]

end ECO
