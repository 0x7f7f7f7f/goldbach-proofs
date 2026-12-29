import Mathlib
import Conjectures.LanglandsBridges.MovingMinusculeFullCriticalChart.Flag
set_option maxRecDepth 7000 in
set_option maxHeartbeats 300000 in

theorem Conjectures.LanglandsBridges.MovingMinusculeFullCriticalChart : (by
  classical
  exact
    let D := Fin 6 → ℤ
    let V := Fin 16
    let I := Fin 36
    let root := fun (u : ℕ) (i : Fin 6) => Int.ofNat (u / 10 ^ (5 - i.val) % 10)
    let e := fun i : Fin 6 => (Pi.single i (1 : ℤ) : D)
    let pair := fun r : D =>
      ![2 * r 0 - r 1 - r 2 - r 4, 2 * r 1 - r 0,
        2 * r 2 - r 0 - r 3, 2 * r 3 - r 2,
        2 * r 4 - r 0 - r 5, 2 * r 5 - r 4]
    let rt := fun r : D => (∑ i, r i * pair r i) = 2
    ∀ (P : I → D) (a : V → D) (j : Fin 7 → I)
      (all : List I) (word : List V),
      P = (fun i => root
        ((![1,10,100,1000,10000,100000,11,1100,100010,101000,110000,100011,
          101010,101100,110010,111000,101011,101110,110011,111010,111100,
          101111,111011,111110,211010,111111,211011,211110,211021,211111,
          212110,211121,212111,212121,312121,322121] : I → ℕ) i)) →
      a = (fun i => root
        ((![100,1100,101100,101110,111100,111110,211110,212110,
            101111,111111,211111,211121,212111,212121,312121,322121] : V → ℕ) i)) →
      j = ![2,9,20,24,30,32,35] →
      all = List.ofFn (fun i : I => i) → word = List.ofFn (fun i : V => i) →
      let rows := fun S : Type => (D → S) × (Fin 6 → S)
      let action := fun {S : Type} [CommRing S] (x : rows S) (r : D) (z : S) =>
        ((fun s => x.1 s + (if rt (s - r) then z * x.1 (s - r) else 0) +
          (if s = r then z * (∑ i, (pair r i : S) * x.2 i) + z ^ 2 * x.1 (-r) else 0)),
         fun i => x.2 i + (r i : S) * z * x.1 (-r))
      let init := fun {S : Type} [CommRing S] (x : Fin 7 → S) =>
        (((fun r => (if ∃ i, r = -e i then 1 else 0) +
          ∑ i, if r = P (j i) then x i else 0), 0) : rows S)
      (∀ (S : Type) [CommRing S] [CharP S 2]
          (b : Fin 6 → S) (m : ℕ) (u : Fin m → S),
        ((∀ l : Fin m → S, (∑ i, l i * u i) = 0) →
          (∀ l : Fin 6 → S, (∑ i, l i * b i) = 0) → u = 0 ∧ b = 0) ∧
        ∀ (c : I → S) (h : Fin 6 → S),
          ∃! p : (I → S) × (Fin 7 → S),
            p.1 12 = 0 ∧
            let y := all.foldl (fun z i => action z (P i) (p.1 i)) (init p.2)
            (∀ i, y.1 (P i) = c i) ∧ y.2 = h) ∧
      ∀ (K S : Type) [CommRing K] [CharP K 2] [CommRing S] [CharP S 2]
        (ι : K →+* S) (t : S)
        (B b σ p : K) (x : Fin 7 → S),
        IsUnit B → t^2 = 0 →
        (∀ z : S, ∃! v : K × K, z = ι v.1 + ι v.2 * t) →
        b^2 - σ*b + p = 0 → B * (2*b-σ) = 0 →
        let read := fun v : V → S =>
          word.foldl (fun z i => action z (a i) (v i)) (init x)
        let crit := fun v : V → S =>
          (∀ i, (read v).1 (a i) = 0) ∧
          ∀ c d : K, ∀ h l : K, ((read v).2 3 * (ι c + ι d * t) = ι h + ι l * t →
            l = B * c)
        let cond := fun u y : S =>
          let R := x 4 + x 3 * x 0 + x 1 * x 2
          x 5 + x 2*y + u*(y^2 + R + x 1*x 2) = 0 ∧
          x 6 + y^3 + R*y + u*x 2*(x 3 + x 0*y) = 0
        let u := ι B * t
        σ = 0 ∧ p = b^2 ∧
        (∀ q : K, q^2 - σ*q + p = (q-b)^2) ∧
        (∀ v, (crit v → v 0 = u ∧ cond u (v 4))) ∧
        (∀ y, (cond u y → ∃! v : V → S, crit v ∧ v 4 = y)) ∧
        ∀ η w : K, (x 0 = 0 → x 1 = 0 → x 2 = 0 → x 4 = 0 → x 5 = 0 → x 6 = 0 →
          x 3 * t = ι (η^2) * t →
          let old : rows S :=
            ((fun s => if s = a 0 then u else
              if s = a 3 ∨ s = a 4 then ι w * t else 0),0)
          let f := [111000,101010,110010].foldl
            (fun z i => action z (root i) (ι η)) old
          let v := fun i => f.1 (a i)
          crit v ∧ v 4 = ι (w + η*B) * t)) := by
  classical
  intro D V I root e pair rt P a j all word hP ha hj hl hw
  change P = NineB.P at hP
  change a = NineB.a at ha
  change j = NineB.j at hj
  change all = NineB.all at hl
  change word = NineB.word at hw
  subst P a j
  intro rows action init
  have hi : @init = @NineB.init := by
    funext S inst x
    refine Prod.ext ?_ rfl
    funext r
    simp only [init,NineB.init]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hh : NineB.simple r
      · have ht : ∃ i, r = -e i := hh
        rw [ite_eq_left hh,ite_eq_left ht]
      · have ht : ¬ ∃ i, r = -e i := hh
        rw [ite_eq_right hh,ite_eq_right ht]
    · rfl
  have hac : @action = @NineB.action := by
    funext S inst x r z
    refine Prod.ext ?_ rfl
    funext s
    simp only [action,NineB.action]
    refine congrArg₂ (· + ·) ?_ rfl
    refine congrArg₂ (· + ·) rfl ?_
    split <;> first | rfl | (split <;> first | rfl | contradiction)
  rw [hi,hac]
  constructor
  · intro S _ _ b m u
    refine ⟨fun hu hb => ⟨NineB.coeff hu,NineB.coeff hb⟩,?_⟩
    intro c h
    obtain ⟨p,hp,huniq⟩ := NineB.uniqueFull (S:=S) (c,h,0)
    unfold NineB.full NineB.run at hp huniq
    rw [← hl] at hp huniq
    obtain ⟨hp1,hp2⟩ := Prod.mk.inj hp
    obtain ⟨hp2,hp3⟩ := Prod.mk.inj hp2
    refine ⟨p,⟨hp3,?_,hp2⟩,?_⟩
    · intro i
      have hc := congrFun hp1 i
      exact hc
    · intro q hq
      apply huniq q
      rw [Prod.mk.injEq,Prod.mk.injEq]
      obtain ⟨hh,hi,hj⟩ := hq
      exact ⟨funext hi,hj,hh⟩
  · intro K S _ _ _ _ ι t B b σ p x hB ht hu he hb read crit cond u
    obtain ⟨hs,hp,hq⟩ := NineB.divisor hB he hb
    have hsolve := NineB.solve_crit ht hu B x
    have hmark := NineB.marked ht hu B x
    have hcrit := NineB.critical_iff ht hu B x
    unfold NineB.crit NineB.test NineB.read at hsolve hmark hcrit
    rw [← hw] at hsolve hmark hcrit
    refine ⟨hs,hp,hq,?_,hsolve,hmark⟩
    intro v hv
    have h := (hcrit v).mp hv
    exact ⟨h.1,h.2.2⟩
