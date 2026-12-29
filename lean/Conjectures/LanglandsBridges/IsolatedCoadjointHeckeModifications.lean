import Conjectures.LanglandsBridges.IsolatedCoadjointHeckeModifications.Isolation

/- The integral word calculus, first variation and extremal coefficient adapt
rtchou67’s WhittakerJetSphericalStratum under Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c336ed267e9c13f3ab0fc7085cb8d9ea80d6b754/lean/Conjectures/LanglandsBridges/WhittakerJetSphericalStratum
The triangular pivot argument uses the ordering in kanfanle233’s CocharacterJetPivots.
The argument for openness uses panels and a resultant on two affine charts.
A formal deformation from a regular toral point supplies the first flag.
For the last assertion, filter the finite collection of incident planes before
using the higher coefficient equations. -/

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

theorem zero_g (M : ℕ) : D.g (0 : Grid M D.I → k) = 1 := by
      have hprod {m : ℕ} (f : Fin m → D.Mat (PowerSeries k)) (hf : ∀ i, f i = 1) :
          (List.ofFn f).prod = 1 := by
        rw [List.ofFn_eq_map]
        induction List.finRange m with
        | nil => rfl
        | cons i l ih => simp [hf,ih]
      apply hprod
      intro j
      apply hprod
      intro i
      simp [step,x_zero]

def passes {M : ℕ} (A : D.J → PowerSeries k) (u : D.V) (x : Grid M D.I → k) :=
  (∀ w : Grid M D.I, (w.1.val : ℤ) ≥ D.deg u (D.a w.2) → x w = 0) ∧
    ∀ i, (X : PowerSeries k) ^ (D.deg u (D.a i)).toNat ∣ D.value A x i

theorem modification (law : D.Jacobi) [IsAlgClosed k] (A : D.J → PowerSeries k)
    (hf : (D.incident (D.reduction A)).Finite)
    (hn : ¬ ∃ w, ∀ j, D.ht (D.root j) ≤ 0 → D.move (D.reduction A) w j = 0) :
    ∃ (g : D.Loop (PowerSeries k)) (u : D.V) (M : ℕ),
      u ≠ 0 ∧ (∀ q, 0 ≤ D.deg u (D.e q)) ∧ (∀ i, D.deg u (D.a i) ≤ (M:ℤ)) ∧
      let B := Matrix.vecMul A (D.loop g)
      D.reading (D.reduction B) u ≠ 0 ∧ D.passes B u (0 : Grid M D.I → k) ∧
      ∃ f : MvPolynomial (Grid M D.I) k, MvPolynomial.eval 0 f ≠ 0 ∧
        ∀ x, D.passes B u x → MvPolynomial.eval x f ≠ 0 → x = 0 := by
  obtain ⟨w,u,M,hne,hu,hm,hk,hr,hp⟩ := D.dominant_pivots law (D.reduction A)
    (D.all_incident law _) hn
  let B := Matrix.vecMul A (D.loop (D.transfer C w))
  have hB : D.reduction B = D.move (D.reduction A) w := D.lift_move A w
  have hsys : D.pivots u (D.move (D.reduction A) w) := by
    intro j hj
    specialize hp j hj
    dsimp only [actives]
    convert hp using 1
    funext z i
    congr 2 <;> exact Subsingleton.elim _ _
  have hP : D.pivots u (D.reduction B) := by rw [hB];exact hsys
  obtain ⟨y,_,hd,he⟩ := D.solve_jet B u hP (by rw [hB];exact hk) hm
  let E := Matrix.vecMul B (D.g y)
  have hE : D.reduction E = D.move (D.reduction A) w := he.trans hB
  have hf' : (D.incident (D.reduction E)).Finite := by
    rw [hE];exact (D.finite_move _ _).mpr hf
  obtain ⟨f,hf0,his⟩ := D.jet_isolation law E hf' u hu (by rw [hE];exact hsys) hd M
  refine ⟨D.transfer C w ++ D.jets y,u,M,hne,hu,hm,?_⟩
  rw [loop_append,jets_eval,← Matrix.vecMul_vecMul]
  change D.reading (D.reduction E) u ≠ 0 ∧ D.passes E u _ ∧ _
  refine ⟨by rw [hE];exact hr,⟨fun _ _ => rfl,?_⟩,f,hf0,?_⟩
  · intro i
    change (X : PowerSeries k)^_ ∣ Matrix.vecMul E (D.g (0 : Grid M D.I → k)) _
    rw [zero_g,Matrix.vecMul_one]
    exact hd i
  · rintro x ⟨hz,hx⟩
    exact his x ⟨fun i hi => hz i (le_of_not_gt hi),hx⟩

end WJS.Data
end

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.IsolatedCoadjointHeckeModifications : (by
  classical
  exact
    ∀ r n : ℕ,
      let I := Fin n
      let V := Fin r → ℤ
      let J := Fin r ⊕ (Bool × I)
      let e := fun i : Fin r => fun j : Fin r => if i = j then (1 : ℤ) else 0
      ∀ (a : I → V) (Q : Matrix (Fin r) (Fin r) ℤ),
        let B := fun u v : V => ∑ i, ∑ j, Q i j * u i * v j
        let ht := fun u : V => ∑ i, u i
        let root : J → V := Sum.elim (fun _ => 0)
          (fun t => if t.1 then a t.2 else -(a t.2))
        let R := fun v : V => v ∈ Set.range a ∨ -v ∈ Set.range a
        let pair := fun u v : V => 2 * B u v / B v v
        Q.IsSymm → (∀ u : V, (u ≠ 0 → 0 < B u u)) → Function.Injective a →
        (∀ i, e i ∈ Set.range a) →
        (∀ i, a i ≠ 0 ∧ ∀ j, 0 ≤ a i j) →
        (∀ u v : V, (R u → R v → B v v ∣ 2 * B u v ∧
          R (u - (pair u v) • v) ∧ (B u v ^ 2 = B u u * B v v → u = v ∨ u = -v))) →
        ∀ N : V → V → ℤ,
          (∀ u v : V, (R u → R v → R (u+v) →
            N u v = -N v u ∧ (N u v).natAbs = 1 +
              ((Finset.range 3).filter (fun d => R (v - (d+1) • u))).card)) →
          let br := fun i j l : J =>
            let u := root i
            let v := root j
            match i, j with
            | Sum.inl _, Sum.inl _ => (0 : ℤ)
            | Sum.inl q, Sum.inr _ => if l = j then pair v (e q) else 0
            | Sum.inr _, Sum.inl q => if l = i then -(pair u (e q)) else 0
            | Sum.inr _, Sum.inr _ =>
                if v = -u then
                  match l with
                  | Sum.inl q => u q * B (e q) (e q) / B u u
                  | Sum.inr _ => 0
                else if root l = u + v then N u v else 0
          (∀ i j l s : J, ∑ b : J,
            (br i j b * br b l s + br j l b * br b i s + br l i b * br b j s) = 0) →
          let step := fun {S : Type} [CommRing S] (z : Bool × I × S) =>
            let E := Matrix.of fun l j : J => br (Sum.inr (z.1,z.2.1)) j l
            Matrix.of fun l j : J => ∑ d ∈ Finset.range 4,
              (((E ^ d) l j / (Nat.factorial d : ℤ) : ℤ) : S) * z.2.2 ^ d
          let act := fun {S : Type} [CommRing S] (x : J → S) (g : List (Bool × I × S)) =>
            fun j : J => ∑ l : J, x l * (g.map step).prod l j
          let flag := fun {F : Type} [Field F] (g : List (Bool × I × F)) =>
            Submodule.span F (Set.range fun j : {j : J // ht (root j) ≤ 0} =>
              fun i : J => (g.map step).prod i j.val)
          let flags := fun {F : Type} [Field F] (x : J → F) =>
            {P : Submodule F (J → F) | ∃ g : List (Bool × I × F), flag g = P ∧
              ∀ j, (ht (root j) < 0 → act x g j = 0)}
          let nil := fun {F : Type} [Field F] (x : J → F) =>
            ∃ g : List (Bool × I × F), ∀ j, (ht (root j) ≤ 0 → act x g j = 0)
          let O := fun {F : Type} [Field F] (x : J → F) => (flags x).Finite
          ∀ (k : Type) [Field k] [IsAlgClosed k],
            let D := PowerSeries k
            let G := List (Bool × I × k)
            let GD := List (Bool × I × D)
            let value := fun (x : J → D) j => PowerSeries.coeff 0 (x j)
            let p := fun (u : V) (v : V) => ∑ j, u j * pair v (e j)
            (∀ x : J → k, (O x →
              ∃ f : MvPolynomial J ℤ, MvPolynomial.eval₂Hom (Int.castRingHom k) x f ≠ 0 ∧
                ∀ (L : Type) [Field L] [IsAlgClosed L] (y : J → L),
                  (MvPolynomial.eval₂Hom (Int.castRingHom L) y f ≠ 0 → O y))) ∧
            (∀ (x : J → k) (g : G) (s : kˣ), (O (fun j => (s : k) * act x g j) ↔ O x)) ∧
            (∀ x : J → k, ((∀ j, (x j ≠ 0 ↔ ht (root j) = 1)) →
              O x ∧ flags x = {flag ([] : G)})) ∧
            ∀ A : J → D, (O (value A) → ¬ nil (value A) →
              ∃ (g : GD) (u : V) (M : ℕ),
                u ≠ 0 ∧ (∀ i, 0 ≤ p u (e i)) ∧
                (∀ i, p u (a i) ≤ (M : ℤ)) ∧
                (∑ i : Fin r, (u i : k) * value (act A g) (Sum.inl i)) ≠ 0 ∧
                let W := Fin M × I
                let word := fun x : W → k =>
                  (List.ofFn (fun j : Fin M => List.ofFn (fun i : I =>
                    (true, i, PowerSeries.C (x (j,i)) * (PowerSeries.X : D) ^ j.val)))).flatten
                let test := fun x : W → k =>
                  (∀ w : W, ((w.1.val : ℤ) ≥ p u (a w.2) → x w = 0)) ∧
                  ∀ i : I, (PowerSeries.X : D) ^ (p u (a i)).toNat ∣
                    act (act A g) (word x) (Sum.inr (false,i))
                test 0 ∧
                ∃ f : MvPolynomial W k, MvPolynomial.eval 0 f ≠ 0 ∧
                  ∀ x : W → k, (test x → MvPolynomial.eval x f ≠ 0 → x = 0))) := by
  classical
  intro r n I V J e a Q B ht root R pair hQ hpos hinj he ha hroot N hN br hJac
    step act flag flags nil O k _ _ D G GD value p
  let d : WJS.Data := ⟨r,n,a,Q,hQ,hpos,hinj,he,ha,hroot,N,by
    intro u v hu hv hh
    have ht' := hN u v hu hv hh
    refine ⟨ht'.1,ht'.2.trans ?_⟩
    apply congrArg (fun n : ℕ => 1+n)
    apply congrArg Finset.card
    ext m
    rw [Finset.mem_filter,Finset.mem_filter]
    rfl⟩
  have hbr : br = d.br := by
    funext i j l
    cases i <;> cases j <;> cases l <;> rfl
  have law : d.Jacobi := by
    unfold WJS.Data.Jacobi
    rw [← hbr]
    exact hJac
  have hw {S : Type} [CommRing S] (w : d.Loop S) : (w.map step).prod = d.loop w := by
    unfold WJS.Data.loop
    apply congrArg List.prod
    apply congrArg (fun z => w.map z)
    funext z
    apply Matrix.ext
    intro i j
    dsimp only [step, Matrix.of_apply]
    rw [hbr, d.x_apply]
    rfl
  have hplane {K : Type} [Field K] (w : d.Word K) : flag w = d.plane w := by
    dsimp only [flag]
    rw [hw]
    rfl
  have hinc {K : Type} [Field K] (x : J → K) : flags x = d.incident x := by
    ext P
    constructor
    · rintro ⟨w,hw',hz⟩
      refine ⟨w,(hplane w).symm.trans hw',fun j hj => ?_⟩
      have h := hz j hj
      dsimp only [act] at h
      rw [hw] at h
      exact h
    · rintro ⟨w,hw',hz⟩
      refine ⟨w,(hplane w).trans hw',fun j hj => ?_⟩
      dsimp only [act]
      rw [hw]
      exact hz j hj
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    change (flags x).Finite at hx
    rw [hinc] at hx
    obtain ⟨f,hf,hh⟩ := d.relative_open law (fun _ _ _ => d.all_flags law) x hx
    refine ⟨f,hf,fun L _ _ y hy => ?_⟩
    change (flags y).Finite
    rw [hinc]
    exact hh L y hy
  · intro x w s
    dsimp only [O,act]
    rw [hw,hinc,hinc]
    exact d.stable x w s
  · intro x hx
    have hz : flags x = {flag ([] : G)} := by
      rw [hinc,hplane]
      exact d.rigid law x hx
    exact ⟨show (flags x).Finite by rw [hz]; exact Set.finite_singleton _,hz⟩
  intro A hf hn
  change (flags (value A)).Finite at hf
  rw [hinc] at hf
  have hn' : ¬ ∃ w, ∀ j, d.ht (d.root j) ≤ 0 → d.move (d.reduction A) w j = 0 := by
    rintro ⟨w,h⟩
    apply hn
    refine ⟨w,fun j hj => ?_⟩
    dsimp only [act]
    rw [hw]
    exact h j hj
  obtain ⟨w,u,M,hne,hu,hm,hr,ht,f,hf0,his⟩ := d.modification law A hf hn'
  refine ⟨w,u,M,hne,hu,hm,?_,?_⟩
  · dsimp only [act]
    rw [hw]
    exact hr
  intro W word test
  have htest (x : W → k) : test x ↔ d.passes (Matrix.vecMul A (d.loop w)) u x := by
    dsimp only [test,act]
    rw [hw,hw]
    change (_ ∧ ∀ i, (PowerSeries.X : D)^_ ∣
      Matrix.vecMul (Matrix.vecMul A (d.loop w)) (d.loop (d.jets x)) (.inr (false,i))) ↔ _
    rw [WJS.Data.jets_eval]
    rfl
  exact ⟨(htest 0).mpr ht,f,hf0,fun x hx => his x ((htest x).mp hx)⟩
