import Mathlib

set_option maxHeartbeats 1400000 in
theorem Conjectures.LanglandsBridges.DanusMovingWedgeCongruence : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDomain R] (m n H : ℕ)
      (x : Fin m → R) (r b : Fin n → Polynomial R) (j : Fin n),
      let F := ∏ i, (Polynomial.X - Polynomial.C (x i))
      Function.Injective x →
      (∀ i k, Polynomial.eval (x k) (r i) * Polynomial.eval (x k) (b j) =
        Polynomial.eval (x k) (r j) * Polynomial.eval (x k) (b i)) →
      (∃ a : Fin n → Polynomial R, ∑ i, r i * a i = Polynomial.X ^ H) →
      (∃ p q : Polynomial R, b j * p + F * q = 1) →
      (∀ i, F ∣ r i * b j - r j * b i) ∧
      ∃ u z : Polynomial R, r j * u = Polynomial.X ^ H + F * z) := by
  classical
  intro R _ _ m n H x r b j F hx he ha hb
  have hd (i) : F ∣ r i * b j - r j * b i := by
    by_cases hz : r i * b j - r j * b i = 0
    · rw [hz];exact dvd_zero _
    let s := (Finset.univ : Finset (Fin m)).val.map x
    have hs : s.Nodup := (Multiset.nodup_map_iff_of_injective hx).mpr Finset.univ.nodup
    have hf : F = (s.map fun a => Polynomial.X - Polynomial.C a).prod := by
      unfold s
      rw [Multiset.map_map]
      rfl
    rw [hf,Multiset.prod_X_sub_C_dvd_iff_le_roots hz,Multiset.le_iff_subset hs]
    intro z hz'
    obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hz'
    rw [Polynomial.mem_roots hz,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,he i k,sub_self]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨p,q,hp⟩ := hb
  have hw : F ∣ Polynomial.X ^ H * b j - r j * ∑ i, b i * a i := by
    rw [← ha,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    convert dvd_mul_of_dvd_left (hd i) (a i) using 1
    ring
  obtain ⟨z,hz⟩ := hw
  refine ⟨hd,(∑ i, b i * a i)*p,-(z*p+Polynomial.X^H*q),?_⟩
  linear_combination Polynomial.X^H*hp - p*hz
