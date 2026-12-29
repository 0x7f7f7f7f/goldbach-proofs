import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Descent
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EV
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Frob

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {r n p : ℕ} {k : Type} [Field k] {a : Fin n → Vec r} {q : Fin n}
  {F : Slot r n → MvPolynomial (Fin n) k}

private theorem factor_bound (hp : 0 < p) (ha : Good p a)
    (hw : ∀ i, wt a i < p*(p+1)) (j : Slot r n) : ow a j ≤ p*(p+1) := by
  have hpos : 1 ≤ p*(p+1) := Nat.mul_pos hp (Nat.succ_pos p)
  rcases j with b | ⟨s, i⟩
  · rw [ow, root_cart, ht_zero]
    omega
  have hi := hw i
  cases s
  · rw [ow, root_neg, ht_neg, ht_wt ha]
    omega
  · rw [ow, root_pos, ht_wt ha]
    omega

theorem get_descent [Infinite k] [CharP k p] (hp : 0 < p) (ha : Good p a)
    (hq : wt a q = p+1) (hw : ∀ i, wt a i < p*(p+1))
    (hd : ∀ (x : Fin n → k) j, eval x (pderiv q (F j)) = 0)
    (hs : ∀ (s : k) (x : Fin n → k), ev F (sc (wt a) s x) = sc (ow a) s (ev F x)) :
    Descent a p q F := by
  intro x j
  have hscale (s : k) (y : Fin n → k) :
      eval (fun i => s ^ wt a i * y i) (F j) = s ^ ow a j * eval y (F j) :=
    congrFun (hs s y) j
  rw [ev, frob_eval hp (wt_pos ha) hq (factor_bound hp ha hw j) (fun y => hd y j) hscale,
    Exc, ite_mul, zero_mul]
  rfl

theorem ev_emb (a : Fin n → Vec r) (p : ℕ) (q : Fin n)
    (F : Slot r n → MvPolynomial (Fin n) k) (x : Fin n → k) (j : Slot r n) :
    ev (emb a p q F) x j = ev F (zap q x) j + Exc a p q F j * x q := by
  let z := zap q (fun i => (X i : MvPolynomial (Fin n) k))
  have hz : ev z x = zap q x := by
    funext i
    rw [ev]
    unfold z
    rw [zap, zap, apply_ite (eval x), map_zero, eval_X]
  rw [ev, emb, map_add, map_mul, eval_C, eval_X]
  change ev (compP F z) x j + _ = _
  rw [ev_compP, hz]

theorem emb_power (h : Descent a p q F) (x : Fin n → k) :
    ev (emb a p q F) (power p q x) = ev F x := by
  have hz : zap q (power p q x) = zap q x := by
    funext i
    by_cases hi : i = q <;> simp [zap, power, hi]
  funext j
  rw [ev_emb, hz, power, ite_eq_left rfl, h x j]

theorem emb_scale (_hq : wt a q = p+1)
    (hs : ∀ (s : k) (x : Fin n → k), ev F (sc (wt a) s x) = sc (ow a) s (ev F x))
    (s : k) (x : Fin n → k) :
    ev (emb a p q F) (sc (newwt a p q) s x) = sc (ow a) s (ev (emb a p q F) x) := by
  have hz : zap q (sc (newwt a p q) s x) = sc (wt a) s (zap q x) := by
    funext i
    by_cases hi : i = q <;> simp [zap, sc, newwt, hi]
  funext j
  rw [ev_emb, hz, hs, sc, sc, sc, newwt, ite_eq_left rfl, ev_emb, mul_add (s ^ ow a j)]
  unfold Exc
  split
  · rename_i he
    rw [he, mul_left_comm (ev F (line q 1) j)]
  · rw [zero_mul, zero_mul, mul_zero]

end ECO
