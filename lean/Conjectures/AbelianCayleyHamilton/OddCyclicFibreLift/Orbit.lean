import Mathlib

open Equiv
namespace Fibre
theorem orbit {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q] [DecidableEq Q]
    {m : ℕ} (a : A) (π : A → Q) (b : Perm Q) (p : Perm A)
    (hm : 0 < m) (hb : b.IsCycleOn Set.univ)
    (hf : ∀ q, (Finset.univ.filter (fun x => π x = q)).card = m)
    (hs : ∀ x y, π x = π y ↔ ∃ n : ℕ, x + n • a = y)
    (hp : ∀ x, π (p x) = b (π x)) (hc : ∀ x, p x + a = p (x+a)) :
    ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ ∃ z : A → Fin g, ∃ u : Perm (Fin g),
      u.IsCycleOn Set.univ ∧ (∀ x, z (x+a) = u (z x)) ∧
      (∀ x y, z x = z y ↔ p.SameCycle x y) ∧
      ∀ q c, g * (Finset.univ.filter (fun x => π x = q ∧ z x = c)).card = m
    := by
  classical
  have ha (x : A) (n : ℕ) : (p ^ n) (x + a) = (p ^ n) x + a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ih, hc]
  have hrel (x y : A) : p.SameCycle x y ↔ p.SameCycle (x+a) (y+a) := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [← hn, ← ha]
      exact Perm.SameCycle.rfl.pow_right
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [ha] at hn
      rw [← add_right_cancel hn]
      exact Perm.SameCycle.rfl.pow_right
  let s := Perm.SameCycle.setoid p
  let : Fintype (Quotient s) := Fintype.ofFinite _
  let g := Fintype.card (Quotient s)
  let e : Quotient s ≃ Fin g := Fintype.equivFin _
  let z := fun x : A => e (Quotient.mk s x)
  let v : Perm (Quotient s) := Quotient.congr (Equiv.addRight a) hrel
  let u := e.permCongr v
  have hz (x y : A) : z x = z y ↔ p.SameCycle x y :=
    e.injective.eq_iff.trans Quotient.eq
  have hu (x : A) : z (x+a) = u (z x) := by
    unfold u z
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    rfl
  have hzn (x : A) (n : ℕ) : z (x + n • a) = (u ^ n) (z x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, hu, ih, pow_succ', Perm.mul_apply]
  have hpn (x : A) (n : ℕ) : π ((p ^ n) x) = (b ^ n) (π x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ' b, Perm.mul_apply, Perm.mul_apply, hp, ih]
  have hsur : Function.Surjective z := e.surjective.comp Quotient.mk_surjective
  have htrans (c d : Fin g) : ∃ n : ℕ, (u ^ n) c = d := by
    obtain ⟨x, rfl⟩ := hsur c
    obtain ⟨y, rfl⟩ := hsur d
    obtain ⟨n, hn⟩ := (hb.2 (Set.mem_univ (π x)) (Set.mem_univ (π y))).exists_nat_pow_eq
    obtain ⟨k, hk⟩ := (hs _ _).mp ((hpn x n).trans hn)
    have he : z x = z ((p ^ n) x) := (hz _ _).mpr Perm.SameCycle.rfl.pow_right
    exact ⟨k, by rw [he, ← hzn, hk]⟩
  have hcount (q : Q) (c : Fin g) :
      g * (Finset.univ.filter (fun x => π x = q ∧ z x = c)).card = m := by
    let F := Finset.univ.filter (fun x => π x = q)
    have he (d : Fin g) :
        (Finset.univ.filter (fun x => π x = q ∧ z x = c)).card =
          (F.filter (fun x => z x = d)).card := by
      obtain ⟨n, hn⟩ := htrans c d
      refine Finset.card_equiv (Equiv.addRight (n • a)) ?_
      intro x
      have hx := (hs x (x + n • a)).mpr ⟨n, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, show Equiv.addRight (n • a) x = x + n • a from rfl,
        ← hx, hzn, ← hn, (u ^ n).injective.eq_iff]
    calc
      _ = ∑ _d : Fin g, (Finset.univ.filter (fun x => π x = q ∧ z x = c)).card := by simp
      _ = ∑ d : Fin g, (F.filter (fun x => z x = d)).card :=
        Finset.sum_congr rfl (fun d _ => he d)
      _ = m := by rw [Finset.sum_card_fiberwise_eq_card_filter]; simpa using hf q
  have hd : g ∣ m := ⟨_, (hcount (π 0) (z 0)).symm⟩
  refine ⟨g, Nat.pos_of_dvd_of_pos hd hm, hd, z, u, ⟨u.bijective.bijOn_univ, ?_⟩,
    hu, hz, hcount⟩
  intro c _ d _
  obtain ⟨n, hn⟩ := htrans c d
  rw [← hn]
  exact Perm.SameCycle.rfl.pow_right

end Fibre
