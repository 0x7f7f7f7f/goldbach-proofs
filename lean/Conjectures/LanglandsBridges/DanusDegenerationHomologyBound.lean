import Mathlib

open Polynomial

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.DanusDegenerationHomologyBound : (∀ (k : Type) [Field k] [Infinite k] (l m n : ℕ)
    (A : Matrix (Fin m) (Fin l) (Polynomial k)) (B : Matrix (Fin n) (Fin m) (Polynomial k)),
    B * A = 0 →
    (∀ t : k, t ≠ 0 → (A.map (Polynomial.eval t)).rank = (A.map (Polynomial.eval 1)).rank ∧
      (B.map (Polynomial.eval t)).rank = (B.map (Polynomial.eval 1)).rank) →
    m - (A.map (Polynomial.eval 1)).rank - (B.map (Polynomial.eval 1)).rank ≤
    m - (A.map (Polynomial.eval 0)).rank - (B.map (Polynomial.eval 0)).rank) := by
  classical
  intro k _ _ l m n A B _ hyp
  have sandwich {a b : ℕ} (M : Matrix (Fin a) (Fin b) k) :
      ∃ (L : Matrix (Fin M.rank) (Fin a) k) (R : Matrix (Fin b) (Fin M.rank) k),
        L * M * R = 1 := by
    let F := Matrix.toLin' M
    have ht : Module.finrank k (Fin M.rank → k) ≤ Module.finrank k (LinearMap.range F) := by
      rw [Module.finrank_pi,Fintype.card_fin]
      exact le_rfl
    obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp ht
    obtain ⟨s,hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
    let R := s.comp i
    have inj : Function.Injective (F.comp R) := by
      have he (x : Fin M.rank → k) : F (R x) = (i x).val :=
        congrArg Subtype.val (LinearMap.congr_fun hs (i x))
      intro x y e
      exact hi (Subtype.ext ((he x).symm.trans (e.trans (he y))))
    obtain ⟨L,hL⟩ := (F.comp R).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    refine ⟨L.toMatrix',R.toMatrix',?_⟩
    have h := congrArg LinearMap.toMatrix' hL
    rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at h
    rw [Matrix.mul_assoc]
    simpa only [F,LinearMap.toMatrix'_toLin'] using h
  have bound {a b : ℕ} (M : Matrix (Fin a) (Fin b) k[X])
      (h : ∀ t : k, t ≠ 0 → (M.map (eval t)).rank = (M.map (eval 1)).rank) :
      (M.map (eval 0)).rank ≤ (M.map (eval 1)).rank := by
    obtain ⟨L,R,he⟩ := sandwich (M.map (eval 0))
    let P := (L.map C * M * R.map C).det
    have ev (t : k) : eval t P = (L * M.map (eval t) * R).det := by
      have co {p q : Type} (U : Matrix p q k) : (U.map C).map (evalRingHom t) = U := by
        ext i j
        simp
      change (evalRingHom t) _ = _
      rw [RingHom.map_det]
      change ((L.map C * M * R.map C).map (evalRingHom t)).det = _
      rw [Matrix.map_mul,Matrix.map_mul,co,co]
      rfl
    have ne : X * P ≠ 0 := by
      apply mul_ne_zero X_ne_zero
      intro h0
      have eq := ev 0
      rw [h0,eval_zero,he,Matrix.det_one] at eq
      exact zero_ne_one eq
    obtain ⟨t,ht⟩ := not_forall.mp (fun h : ∀ t : k, eval t (X * P) = eval t 0 =>
      ne (Polynomial.funext h))
    rw [eval_mul,eval_X,ev,eval_zero] at ht
    have ht' := left_ne_zero_of_mul ht
    have detne := right_ne_zero_of_mul ht
    have rank := Matrix.rank_of_det_ne_zero detne
    rw [Fintype.card_fin] at rank
    rw [← h t ht',← rank]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hA := bound A (fun t ht => (hyp t ht).1)
  have hB := bound B (fun t ht => (hyp t ht).2)
  omega
