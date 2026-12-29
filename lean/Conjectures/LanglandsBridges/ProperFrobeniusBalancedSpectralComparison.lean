import Mathlib

private theorem pfJoin {X : Type*} [TopologicalSpace X] {x y z : X}
    (s : Path x y) (t : Path x z) (j : unitInterval) :
    (t.symm.trans s) ⟨j.val/2, by constructor <;> linarith [j.property.1,j.property.2]⟩ =
      t ⟨1-j.val, by constructor <;> linarith [j.property.1,j.property.2]⟩ ∧
    (t.symm.trans s) ⟨(1+j.val)/2, by constructor <;> linarith [j.property.1,j.property.2]⟩ =
      s j := by
  constructor
  · rw [← Path.extend_apply,Path.extend_trans_of_le_half _ _ (by linarith [j.property.2]),
      show 2*(j.val/2) = j.val by ring,Path.extend_extends']
    rfl
  · rw [← Path.extend_apply,Path.extend_trans_of_half_le _ _ (by linarith [j.property.1]),
      show 2*((1+j.val)/2)-1 = j.val by ring,Path.extend_extends']


theorem Conjectures.LanglandsBridges.ProperFrobeniusBalancedSpectralComparison : (by
  classical
  exact
    let I := ↥(Set.Icc (0 : ℝ) 1)
    let a : I := ⟨0, by constructor <;> norm_num⟩
    let b : I := ⟨1, by constructor <;> norm_num⟩
    (∀ (C : Type*) (Hom : C → C → Type*)
      (id₀ : ∀ X, Hom X X)
      (c : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
      (Bar Q : C) (u : Hom Bar Q),
      (∀ {X Y} (f : Hom X Y), c (id₀ X) f = f ∧ c f (id₀ Y) = f) →
      (∀ {X Y Z T} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T),
        c (c f g) h = c f (c g h)) →
      (∀ D : C, ∃ (X Y E : Type*) (_ : TopologicalSpace X)
          (_ : TopologicalSpace Y) (_ : TopologicalSpace E)
          (d : Y → X) (p : E → X),
        let R := {x : Y × E // d x.1 = p x.2}
        let path := fun (y : Y) (e : E) (l : I → X) =>
          Continuous l ∧ l a = p e ∧ l b = d y
        let P := {x : Y × E × (I → X) // path x.1 x.2.1 x.2.2}
        let inc := fun r : R =>
          (⟨(r.val.1,r.val.2,fun _ => p r.val.2),
            continuous_const, rfl, r.property.symm⟩ : P)
        let connected := fun (x y : P) =>
          ∃ (v : I → Y) (w : I → E) (H : I × I → X),
            Continuous v ∧ Continuous w ∧ Continuous H ∧
            v a = x.val.1 ∧ v b = y.val.1 ∧
            w a = x.val.2.1 ∧ w b = y.val.2.1 ∧
            (∀ s, H (a,s) = x.val.2.2 s ∧ H (b,s) = y.val.2.2 s) ∧
            ∀ t, H (t,a) = p (w t) ∧ H (t,b) = d (v t)
        Continuous d ∧ Continuous p ∧
        (∀ (w : I → E) (H : I × I → X),
          (Continuous w → Continuous H → (∀ t, H (t,a) = p (w t)) →
            ∃ l : I × I → E, Continuous l ∧
              (∀ t, l (t,a) = w t) ∧ ∀ x, p (l x) = H x)) ∧
        ∃ (f : R → Hom Q D) (g : P → Hom Bar D),
          Function.Surjective f ∧ Function.Surjective g ∧
          (∀ x y : R, ((∃ z : I → R, Continuous z ∧ z a = x ∧ z b = y) ↔ f x = f y)) ∧
          (∀ x y : P, (connected x y ↔ g x = g y)) ∧
          ∀ r, c u (f r) = g (inc r)) →
      (∀ D, Function.Bijective (fun x : Hom Q D => c u x)) ∧
      ∃ v : Hom Q Bar, c u v = id₀ Bar ∧ c v u = id₀ Q) ∧
    (∀ (X : Type*) [TopologicalSpace X] (φ : X → X) (x y : X) (s t : I → X),
      Continuous s → Continuous t → s a = x → s b = y → t a = x → t b = φ y →
      ∃ p : I → X, Continuous p ∧ p a = φ y ∧ p b = y ∧
        ∀ j : I,
          p ⟨j.val/2, by constructor <;> linarith [j.property.1,j.property.2]⟩ =
            t ⟨1-j.val, by constructor <;> linarith [j.property.1,j.property.2]⟩ ∧
          p ⟨(1+j.val)/2, by constructor <;> linarith [j.property.1,j.property.2]⟩ = s j)) := by
  intro I a b
  constructor
  · intro C Hom id₀ c Bar Q u hid hass hdata
    have bij (D : C) : Function.Bijective (fun x : Hom Q D => c u x) := by
      obtain ⟨X,Y,E,_,_,_,d,p,hspace⟩ := hdata D
      let R := {x : Y × E // d x.1 = p x.2}
      let path := fun (y : Y) (e : E) (l : I → X) =>
        Continuous l ∧ l a = p e ∧ l b = d y
      let P := {x : Y × E × (I → X) // path x.1 x.2.1 x.2.2}
      let inc := fun r : R =>
        (⟨(r.val.1,r.val.2,fun _ => p r.val.2),
          continuous_const, rfl, r.property.symm⟩ : P)
      obtain ⟨_,_,lift,f,g,hf,hg,hfr,hgp,hinc⟩ := hspace
      constructor
      · intro x y h
        obtain ⟨r,rfl⟩ := hf x
        obtain ⟨s,rfl⟩ := hf y
        have he : g (inc r) = g (inc s) := (hinc r).symm.trans (h.trans (hinc s))
        obtain ⟨v,w,H,hv,hw,hH,hva,hvb,hwa,hwb,hside,hend⟩ := (hgp _ _).mpr he
        obtain ⟨l,hl,hl0,hlp⟩ := lift w H hw hH (fun t => (hend t).1)
        let l₀ : I → R := fun t =>
          ⟨(r.val.1,l (a,t)),r.property.trans ((hlp (a,t)).trans (hside t).1).symm⟩
        let l₁ : I → R := fun t =>
          ⟨(s.val.1,l (b,t)),s.property.trans ((hlp (b,t)).trans (hside t).2).symm⟩
        let mid : I → R := fun t =>
          ⟨(v t,l (t,b)),((hlp (t,b)).trans (hend t).2).symm⟩
        have e₀ : f r = f (mid a) := by
          refine (hfr _ _).mp ⟨l₀,?_,?_,?_⟩
          · unfold l₀
            fun_prop
          · exact Subtype.ext (Prod.ext rfl ((hl0 a).trans hwa))
          · exact Subtype.ext (Prod.ext hva.symm rfl)
        have e₁ : f s = f (mid b) := by
          refine (hfr _ _).mp ⟨l₁,?_,?_,?_⟩
          · unfold l₁
            fun_prop
          · exact Subtype.ext (Prod.ext rfl ((hl0 b).trans hwb))
          · exact Subtype.ext (Prod.ext hvb.symm rfl)
        have em : f (mid a) = f (mid b) := by
          refine (hfr _ _).mp ⟨mid,?_,rfl,rfl⟩
          unfold mid
          fun_prop
        exact e₀.trans (em.trans e₁.symm)
      · intro y
        obtain ⟨z,rfl⟩ := hg y
        let q : I → X := z.val.2.2
        obtain ⟨hq,hqa,hqb⟩ : path z.val.1 z.val.2.1 q := z.property
        obtain ⟨l,hl,hl0,hlp⟩ := lift (fun _ => z.val.2.1) (fun st => q st.2)
          continuous_const (hq.comp continuous_snd) (fun _ => hqa)
        let r : R := ⟨(z.val.1,l (a,b)),hqb.symm.trans (hlp (a,b)).symm⟩
        refine ⟨f r,(hinc r).trans ?_⟩
        symm
        apply (hgp z (inc r)).mp
        refine ⟨fun _ => z.val.1,fun t => l (a,t),fun st => q (max st.1 st.2),
          continuous_const,?_,?_,rfl,rfl,hl0 a,rfl,?_,?_⟩
        · fun_prop
        · exact hq.comp (continuous_fst.max continuous_snd)
        · intro t
          change q (max a t) = q t ∧ q (max b t) = p (l (a,b))
          rw [max_eq_right (show a ≤ t from t.property.1),
            max_eq_left (show t ≤ b from t.property.2)]
          exact ⟨rfl,(hlp (a,b)).symm⟩
        · intro t
          change q (max t a) = p (l (a,t)) ∧ q (max t b) = d z.val.1
          rw [max_eq_left (show a ≤ t from t.property.1),
            max_eq_right (show t ≤ b from t.property.2)]
          exact ⟨(hlp (a,t)).symm,hqb⟩
    obtain ⟨v,hv⟩ := (bij Bar).2 (id₀ Bar)
    refine ⟨bij,v,hv,(bij Q).1 ?_⟩
    change c u v = id₀ Bar at hv
    change c u (c v u) = c u (id₀ Q)
    rw [← hass,hv,(hid u).1,(hid u).2]
  · intro X _ φ x y s t hs ht hsa hsb hta htb
    let S : Path x y := ⟨⟨s,hs⟩,hsa,hsb⟩
    let T : Path x (φ y) := ⟨⟨t,ht⟩,hta,htb⟩
    exact ⟨T.symm.trans S,(T.symm.trans S).continuous,(T.symm.trans S).source,
      (T.symm.trans S).target,pfJoin S T⟩
