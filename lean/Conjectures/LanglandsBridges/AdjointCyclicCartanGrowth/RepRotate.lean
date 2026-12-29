import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Coords

noncomputable section
open scoped Classical
namespace ACG

variable {A K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

private theorem ofFn_rotate_one (u : Fin n → A) :
    (List.ofFn u).rotate 1 = List.ofFn (u ∘ finRotate n) := by
  cases n with
  | zero => simp
  | succ n =>
    have hs (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    rw [List.ofFn_succ (f := u), List.rotate_cons_succ, List.rotate_zero,
      List.ofFn_succ' (u ∘ finRotate (n + 1)), List.concat_eq_append]
    simp only [Function.comp_apply, hs, finRotate_last]

private theorem sign_reverse (n : ℕ) {x y : K} (h : x = sgn K n * y) :
    y = sgn K n * x := by
  rw [h, sgn, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem rep_sing {B : Module.Basis A K V} {f : W K V n} {g : List A → K}
    (h : Rep B f g) :
    (∀ v, f (v ∘ finRotate n) = (-1 : K) ^ (n-1) * f v) ↔ sing n g := by
  constructor
  · intro hf w
    by_cases hw : w.length = n
    · obtain ⟨u, rfl⟩ : ∃ u : Fin n → A, w = List.ofFn u := by
        subst n
        exact ⟨w.get, (List.ofFn_get w).symm⟩
      rw [ofFn_rotate_one, h.2, h.2]
      exact sign_reverse n (hf (B ∘ u))
    · have h₀ : g w = 0 := by
        by_contra hn
        exact hw (h.1 w hn)
      have h₁ : g (w.rotate 1) = 0 := by
        by_contra hn
        exact hw ((List.length_rotate w 1).symm.trans (h.1 _ hn))
      rw [h₀, h₁, mul_zero]
  · intro hg v
    have he : f.domDomCongr (finRotate n) = sgn K n • f := by
      apply Module.Basis.ext_multilinear (ιM := fun _ => A) (fun _ => B)
      intro u
      have hw := hg (List.ofFn u)
      rw [ofFn_rotate_one, h.2, h.2] at hw
      exact sign_reverse n hw
    exact MultilinearMap.congr_fun he v

private theorem adj0_start {X : Set V} {f : W K V (n + 2)} (h : adj0 X f)
    (v : Fin (n + 2) → V) (h₀ : v 0 ∈ X) (he : v 0 = v 1) : f v = 0 := by
  have hv : v 0 = Fin.tail v 0 := by
    change v 0 = v (Fin.succ 0)
    rwa [Fin.succ_zero_eq_one]
  have ht : Fin.cons (v 0) (Fin.tail (Fin.tail v)) = Fin.tail v := by
    rw [hv, Fin.cons_self_tail]
  have hz := h ⟨v 0, h₀⟩ (Fin.tail (Fin.tail v))
  change f (Fin.cons (v 0) (Fin.cons (v 0) (Fin.tail (Fin.tail v)))) = 0 at hz
  rwa [ht, Fin.cons_self_tail] at hz

theorem adj0_iff (X : Set V) {n : ℕ} {f : W K V (n+2)}
    (hf : ∀ v, f (v ∘ finRotate (n+2)) = (-1 : K) ^ (n+1) * f v) :
    adj0 X f ↔ ∀ (v : Fin (n+2) → V) (i : Fin (n+2)), v i ∈ X →
      v i = v (finRotate (n+2) i) → f v = 0 := by
  constructor
  · intro h v i hi he
    have hr := rotate_pow (f := f) hf v i.isLt.le
    rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate] at hr
    have hz : f (v ∘ finCycle i) = 0 := by
      apply adj0_start h
      · simpa only [Function.comp_apply, finCycle_apply, zero_add] using hi
      · rw [Function.comp_apply, Function.comp_apply, finCycle_apply, finCycle_apply,
          zero_add, add_comm, ← finRotate_apply]
        exact he
    exact (mul_eq_zero.mp (hr.symm.trans hz)).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · intro h x u
    apply h _ 0
    · rw [Fin.cons_zero]
      exact x.property
    · rw [finRotate_apply_zero, Fin.cons_zero, Fin.cons_one, Fin.cons_zero]

end ACG
