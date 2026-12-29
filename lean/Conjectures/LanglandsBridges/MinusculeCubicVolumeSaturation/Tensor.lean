import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common

noncomputable section
open scoped Classical
namespace MCV

variable {K : Type} [CommRing K] {a b : ℕ}

theorem liftMat_one (r x : Word a) :
    liftMat (1 : Mat K) r x = if r = x then 1 else 0 := by
  by_cases h : r = x
  · subst x
    simp [liftMat]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem liftMat_mul (A B : Mat K) (r x : Word a) :
    liftMat (A * B) r x = ∑ u, liftMat A r u * liftMat B u x := by
  simp only [liftMat, Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ : Fin a => I) (fun i j => A (r i) j * B j (x i))]
  simp only [Finset.prod_mul_distrib]

theorem act_one (T : Ten K a b) : act 1 1 T = T := by
  funext r s
  simp [act, liftMat_one, mul_ite]

theorem push_one (c : Cub K) : push 1 c = c := by
  funext r
  simp [push, liftMat_one, mul_ite]

private theorem act_entry (A B U V : Mat K) (r x : Word a) (s y : Word b) (t : K) :
    t * liftMat (A * U) r x * liftMat (B * V) s y =
      ∑ u, ∑ v, t * liftMat U u x * liftMat V v y * liftMat A r u * liftMat B s v := by
  rw [mul_assoc, liftMat_mul, liftMat_mul, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ac_rfl

theorem act_mul (A B U V : Mat K) (T : Ten K a b) :
    act (A * U) (B * V) T = act A B (act U V T) := by
  funext r s
  simp only [act, act_entry, Finset.sum_mul]
  let f := fun p q : Word a × Word b =>
    T p.1 p.2 * liftMat U q.1 p.1 * liftMat V q.2 p.2 * liftMat A r q.1 * liftMat B s q.2
  simpa only [Fintype.sum_prod_type, f] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := f))

theorem push_mul (A B : Mat K) (c : Cub K) : push (A * B) c = push A (push B c) := by
  funext r
  simp only [push, liftMat_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  ac_rfl

variable {S : Type} [CommRing S]

theorem liftMat_map (φ : K →+* S) (A : Mat K) (r x : Word a) :
    φ (liftMat A r x) = liftMat (A.map φ) r x := by
  simp only [liftMat, map_prod, Matrix.map_apply]

theorem act_map (φ : K →+* S) (A B : Mat K) (T : Ten K a b) (r : Word a) (s : Word b) :
    φ (act A B T r s) = act (A.map φ) (B.map φ) (fun x y => φ (T x y)) r s := by
  simp only [act, map_sum, map_mul, liftMat_map]

theorem push_map (φ : K →+* S) (A : Mat K) (c : Cub K) (r : Word 3) :
    φ (push A c r) = push (A.map φ) (fun x => φ (c x)) r := by
  simp only [push, map_sum, map_mul, liftMat_map]

private theorem triple_eta (u : Word 3) : ![u 0, u 1, u 2] = u := by
  funext i
  fin_cases i <;> rfl

theorem sum_word3 (f : Word 3 → K) :
    ∑ u, f u = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
  let e : I × I × I ≃ Word 3 :=
    ⟨fun p => ![p.1, p.2.1, p.2.2], fun u => (u 0, u 1, u 2), fun _ => rfl, triple_eta⟩
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

theorem push_apply (g : Mat K) (c : Cub K) (i j k : I) :
    push g c ![i,j,k] = form c (g i) (g j) (g k) := by
  rw [push, sum_word3, form]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun u _ => ?_
  simp only [liftMat, Fin.prod_univ_three, mul_assoc]
  rfl

theorem form_push (g : Mat K) (c : Cub K) (x y z : V K) :
    form (push g c) x y z =
      form c (g.transpose.mulVec x) (g.transpose.mulVec y) (g.transpose.mulVec z) := by
  let U : Mat K := Matrix.of fun i => if i = 0 then x else if i = 1 then y else z
  rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose, Matrix.mulVec_transpose]
  change form (push g c) (U 0) (U 1) (U 2) = form c ((U * g) 0) ((U * g) 1) ((U * g) 2)
  rw [← push_apply, ← push_apply, push_mul]

theorem push_iff_basis (g : Mat K) (c d : Cub K) :
    push g c = d ↔ ∀ i j k, form c (g i) (g j) (g k) = d ![i,j,k] := by
  constructor
  · intro h i j k
    rw [← push_apply, h]
  · intro h
    funext u
    rw [← triple_eta u, push_apply, h]

theorem push_iff (g : Mat K) (c d : Cub K) :
    push g c = d ↔ ∀ x y z,
      form c (g.transpose.mulVec x) (g.transpose.mulVec y) (g.transpose.mulVec z) =
        form d x y z := by
  constructor
  · intro h x y z
    rw [← form_push, h]
  · intro h
    apply (push_iff_basis g c d).mpr
    intro i j k
    have hb := h ((1 : Mat K) i) ((1 : Mat K) j) ((1 : Mat K) k)
    rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose, Matrix.mulVec_transpose] at hb
    change form c ((1 * g) i) ((1 * g) j) ((1 * g) k) = _ at hb
    rwa [Matrix.one_mul, ← push_apply 1, push_one] at hb

end MCV
