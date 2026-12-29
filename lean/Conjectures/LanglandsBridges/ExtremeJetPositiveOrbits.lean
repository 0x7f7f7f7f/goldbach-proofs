import Mathlib
import Conjectures.LanglandsBridges.ExtremeJetPositiveOrbits.WeightedCoordinates
import Conjectures.LanglandsBridges.ExtremeJetPositiveOrbits.TypeE
import Conjectures.LanglandsBridges.ExtremeJetPositiveOrbits.TypeF

/-!
Graded coordinates for the reduced orbit and its scheme stabilizer.
The finite root models in the problem follow Jihao Liu, Global Langlands
functoriality over function fields, Theorem 11.3(i), pp. 306–308.
The proof works uniformly in every enumeration of the positive roots.
-/

set_option maxHeartbeats 4000000 in
theorem Conjectures.LanglandsBridges.ExtremeJetPositiveOrbits : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p r n : ℕ) [CharP k p],
      ((p = 2 ∧ r = 4 ∧ n = 24) ∨
       (p = 3 ∧ ((r = 7 ∧ n = 63) ∨ (r = 8 ∧ n = 120)))) →
      let h := p + 1
      let I := Fin n
      let V := Fin r → ℤ
      let J := Fin r ⊕ (Bool × I)
      let len := fun i : Fin r => if p = 2 ∧ i.val < 2 then (2 : ℤ) else 1
      let edge := fun i j : Fin r =>
        if p = 2 then i.val + 1 = j.val else
        (i.val = 0 ∧ j.val ∈ ([1, 2, 4] : List ℕ)) ∨
        (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val)
      let B := fun x y : V =>
        (∑ i, len i * x i * y i) -
        (∑ i : Fin r, ∑ j : Fin r, if edge i j then len i * x i * y j else 0)
      let ht := fun x : V => ∑ i, x i
      ∀ a : I → V, Function.Injective a →
        (∀ v : V, (v ∈ Set.range a ↔
          (∀ i, 0 ≤ v i) ∧ (B v v = 1 ∨ (p = 2 ∧ B v v = 2)))) →
        let root : J → V := Sum.elim (fun _ => 0)
          (fun t => if t.1 then a t.2 else -(a t.2))
        let rt := fun v : V => v ∈ Set.range a ∨ -v ∈ Set.range a
        let e := fun (i j : Fin r) => if i = j then (1 : ℤ) else 0
        let lev := fun v : V => ∀ i : Fin r, (if p = 2 then i.val = 0 else 6 ≤ i.val) → v i = 0
        let step : {S : Type} → [CommRing S] → V → S → Matrix J J S := fun {S} [_] u t =>
          Matrix.of fun l j : J =>
            let v := root j
            (if l = j then (1 : S) else 0) +
            match j with
            | Sum.inl q =>
                let z := (B u (e q) + B (e q) u) / len q
                if root l = u then -(z : S) * t else 0
            | Sum.inr _ =>
                if v = -u then
                  (match l with
                  | Sum.inl q =>
                      let z := u q * len q / B u u
                      (-(z : S) * t)
                  | Sum.inr _ => if root l = u then t ^ 2 else 0)
                else
                  let b := ((Finset.range 3).filter (fun i =>
                    rt (v - (i + 1) • u))).card
                  let sign : S := if B u v % 2 = 0 then 1 else -1
                  ∑ d ∈ Finset.Icc (1 : ℕ) 3,
                    if root l = v + d • u then sign * (Nat.choose (b + d) d : S) * t ^ d
                    else 0
        let g : {S : Type} → [CommRing S] → (I → S) → Matrix J J S :=
          fun {S} [_] x => (List.ofFn fun i => step (a i) (x i)).prod
        let ξ : {S : Type} → [CommRing S] → J → S :=
          fun {S} [_] j => if ht (root j) = 1 then 1 else 0
        let F := fun x : I → k => Matrix.vecMul (ξ (S := k)) (g x)
        let X := {f : J → k |
          (∀ j : J, 0 < ht (root j) → f j = ξ j) ∧
          ∃ w : List (V × k), (∀ y ∈ w, rt y.1) ∧
            ∀ j : J, ht (root j) ≤ 0 →
              Matrix.vecMul f (w.map (fun y => step y.1 y.2)).prod j = 0}
        let ev := fun {U W : Type} (f : W → MvPolynomial U k) (x : U → k) =>
          fun i => MvPolynomial.eval x (f i)
        let wt := fun i : I => (ht (a i)).toNat
        ∃ (q l : I) (C D : I → MvPolynomial I k)
          (E : J → MvPolynomial I k) (R : I → MvPolynomial J k) (u v : k),
          wt q = h ∧ (if r = 8 then wt l = 10 else l = q) ∧
          u ≠ 0 ∧ (if r = 8 then v ≠ 0 else v = 0) ∧
          let b := fun (x : I → k) (i : I) => if i = q ∨ i = l then 0 else x i
          let single := fun (x : I → k) (j i : I) => if i = j then x j else 0
          let top := fun (x : I → k) (i : I) => if i = q ∨ i = l then x i ^ p else x i
          Set.range (ev E) = X ∧
          (∀ x : I → k,
            ev C (ev D x) = x ∧ ev D (ev C x) = x ∧ ev R (ev E x) = x ∧
            F (ev D x) = ev E (top x) ∧
            (∀ i, ¬lev (a i) → ev D (single x q) i = 0) ∧
            g (ev D x) =
              (if r = 8 then g (ev D (single x l)) else 1) *
              g (ev D (single x q)) * g (ev D (b x)) ∧
            ev E x = Matrix.vecMul
              (fun j => ξ j +
                (if lev (root j) ∧ ht (root j) = 1 - (↑(p*h) : ℤ) then x q * u else 0) +
                (if ht (root j) = -29 then x l * v else 0))
              (g (ev D (b x)))) ∧
          (∀ (s : k) (x : I → k),
            ev D (fun i => s ^ wt i * x i) = (fun i => s ^ wt i * ev D x i) ∧
            ev E (fun i => s ^ (if i = q ∨ i = l then p * wt i else wt i) * x i) =
              (fun j => s ^ (1 - ht (root j)).toNat * ev E x j)) ∧
          ∀ (S : Type) [CommRing S] [Algebra k S],
            let d := fun (x : I → S) i => MvPolynomial.eval₂Hom (algebraMap k S) x (D i)
            let ker := fun z : I → S =>
              ∀ i : I, if i = q ∨ i = l then z i ^ p = 0 else z i = 0
            (∀ x : I → S, (Matrix.vecMul (ξ (S := S)) (g x) = ξ (S := S) ↔
              ∃! z : (I → S), ker z ∧ d z = x)) ∧
            (∀ z t : I → S, ker z → ker t → g (d (z + t)) = g (d z) * g (d t))) := by
  classical
  intro k _ _ p r n hpchar hcase h I V J len edge B ht a hinj harr
  have hB : B = fun x y => Jet.form p x y := by
    funext x y
    dsimp only [B, Jet.form]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : edge i j
    · rw [ite_eq_left he,ite_eq_left (show Jet.edgeAt p i j from he)]
      rfl
    · rw [ite_eq_right he,ite_eq_right (show ¬ Jet.edgeAt p i j from he)]
  rw [hB] at harr ⊢
  let D : Jet.Data := ⟨p,r,n,hcase,a,hinj,harr⟩
  have : CharP k D.p := hpchar
  obtain ⟨W⟩ := D.spec_exists k
  have H : D.WordLaws k := by
    rcases Jet.Data.Spec.p_cases (D := D) with hp | hp
    · exact D.wordLaws2 hp
    · exact D.wordLaws3 hp
  have certified := D.assemble k H W
  intro root rt e lev step
  have he : @step = @D.step := by
    funext S _ u t
    ext l j
    dsimp only [step, Jet.Data.step,Matrix.of_apply]
    cases j with
    | inl q => rfl
    | inr z =>
      dsimp only
      by_cases ho : root (.inr z) = -u
      · rw [ite_eq_left ho,ite_eq_left (show D.root (.inr z) = -u from ho)]
        cases l <;> rfl
      rw [ite_eq_right ho,ite_eq_right (show D.root (.inr z) ≠ -u from ho)]
      have hfil : ((Finset.range 3).filter (fun i => rt (root (.inr z) - (i+1) • u))) =
          ((Finset.range 3).filter (fun i => D.rt (D.root (.inr z) - (i+1) • u))) := by
        ext d
        rw [Finset.mem_filter,Finset.mem_filter]
        rfl
      rw [hfil]
      rfl
  rw [he]
  intro g ξ F X ev wt
  obtain ⟨q,l,C,P,E,R,u,v,hq,hl,hu,hv,hr,hk,hs,ha⟩ := certified
  refine ⟨q,l,C,P,E,R,u,v,hq,hl,hu,hv,hr,?_,hs,ha⟩
  intro x
  obtain ⟨hc,hp,hR,htop,hlev,hg,ho⟩ := hk x
  refine ⟨hc,hp,hR,htop,hlev,hg,?_⟩
  refine ho.trans ?_
  congr 1
  funext j
  by_cases hlev' : lev (root j) ∧ ht (root j) = 1 - (↑(p*h) : ℤ)
  · rw [ite_eq_left hlev',ite_eq_left (show D.lev (D.root j) ∧
      D.ht (D.root j) = 1 - (↑(D.p*(D.p+1)) : ℤ) from hlev')]
    rfl
  · rw [ite_eq_right hlev',ite_eq_right (show ¬(D.lev (D.root j) ∧
      D.ht (D.root j) = 1 - (↑(D.p*(D.p+1)) : ℤ)) from hlev')]
    rfl
