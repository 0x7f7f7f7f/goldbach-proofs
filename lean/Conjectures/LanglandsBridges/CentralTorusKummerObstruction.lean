import Mathlib

theorem Conjectures.LanglandsBridges.CentralTorusKummerObstruction : (by
  classical
  exact
    ∀ (G E Q A T H H' k L : Type) [Group G] [Group E] [Group Q]
      [AddCommGroup A] [AddCommGroup T] [AddCommGroup H] [AddCommGroup H']
      [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E]
      [IsTopologicalGroup E] [TopologicalSpace A] [IsTopologicalAddGroup A]
      (p : ℕ) [Field k] [Fintype k] [CharP k p]
      (e d : ℕ) (aff : Bool) (ι : Multiplicative A →* E)
      (q : E →* Q) (σ : G →* Q) (act : G → (A ≃+ A))
      (b : G → E) (z : G → G → A) (coef : L → Subgroup E)
      (res : T →+ (Fin d → Additive (kˣ)))
      (Y : ℕ → Type) [∀ n, AddCommGroup (Y n)]
      (kum : ∀ n, T →+ Y n) (forget : ∀ n, Y n →+ H)
      (down : ∀ n, Y n →+ Y 0) (pull : H →+ H') (push : H' →+ H),
      (∀ a : A, act 1 a = a) → (∀ g h a, act (g*h) a = act g (act h a)) →
      let D := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
      let j := fun x : A => ι (Multiplicative.ofAdd x)
      let ord := fun n : ℕ => e * (n+1)
      let coc := fun n (f : G → G → A) =>
        Continuous (Function.uncurry f) ∧
        (∀ g h, ord n • f g h = 0) ∧
        (∀ g h t, f g h + f (g*h) t = act g (f h t) + f g (h*t))
      let diff := fun (x : G → A) g h => x (g*h) - x g - act g (x h)
      let lifts := ∃ f : G →* E,
        Continuous f ∧ (∃ l, ∀ g, f g ∈ coef l) ∧ ∀ g, q (f g) = σ g
      ∀ pair : ∀ n : ℕ, (G → G → A) → (Y n →+ D),
        0 < e → p.Prime → Function.Injective res →
        (aff = true → ∀ x : T, x = 0) →
        Continuous b → Continuous j → b 1 = 1 → Function.Injective j →
        (∀ a, q (j a) = 1) →
        (∀ g, q (b g) = σ g) →
        (∀ g a, b g * j a = j (act g a) * b g) →
        (∀ g h, b g * b h = j (z g h) * b (g*h)) →
        coc 0 z →
        (∀ n, Set.Finite {a : A | ord n • a = 0}) →
        (∀ s : Finset A, ∃ l, (∀ g, b g ∈ coef l) ∧ ∀ a ∈ s, j a ∈ coef l) →
        (∀ l (f : G → E), (Continuous f → (∀ g, f g ∈ coef l ∧ q (f g) = σ g) →
          ∃ (x : G → A) (r : A →+ A),
            (∀ g, f g = j (x g) * b g) ∧
            Continuous (r ∘ x) ∧ (∃ m : ℕ, 0 < m ∧ ∀ g, m • r (x g) = 0) ∧
            (∀ a, (e • a = 0 → r a = a)) ∧ (∀ g a, r (act g a) = act g (r a)))) →
        (∀ n x, (forget n x = 0 ↔ ∃ t, kum n t = x)) →
        (∀ n (x : Y n), ord n • x = 0) →
        (∀ n x, forget 0 (down n x) = (n+1) • forget n x) →
        (∀ n t, down n (kum n t) = kum 0 t) →
        (∃ d' : ℕ, 0 < d' ∧ ∀ x, push (pull x) = d' • x) →
        (∃ d' : ℕ, 0 < d' ∧ ∀ x : H',
          ((∃ m : ℕ, 0 < m ∧ m • x = 0) → d' • x = 0)) →
        (∀ n f, (coc n f →
          (pair n f = 0 ↔ (∃ x : G → A, Continuous x ∧
            (∀ g, ord n • x g = 0) ∧ diff x = f)))) →
        (∀ n f, (coc 0 f → ∀ y, pair n f y = pair 0 f (down n y))) →
        let o := (pair 0 z).comp (kum 0)
        Finite T ∧ Nat.Coprime p (Nat.card T) ∧ e • o = 0 ∧
        (aff = true → lifts) ∧ (lifts ↔ o = 0) ∧
        (lifts → ∃ (n : ℕ) (x : G → A), Continuous x ∧
          (∀ g, ord n • x g = 0) ∧ diff x = z ∧
          ∃ f : G →* E, Continuous f ∧ (∃ l, ∀ g, f g ∈ coef l) ∧
            ∀ g, f g = j (x g) * b g ∧ q (f g) = σ g)) := by
  classical
  intro G E Q A T H H' k L _ _ _ _ _ _ _ _ _ _ _ _ _ p _ _ _ e d aff ι q σ act b z coef
    res Y _ kum forget down pull push _ _ D j ord coc diff lifts pair he hp hi ha cb cj _ ji
    qj qb commute defect hz finite level recover exactK kill trans compat transfer torsion
    duality compare o
  have cop : Nat.Coprime p (Nat.card T) := by
    apply Nat.Coprime.of_dvd_right (AddSubgroup.card_dvd_of_injective res hi)
    rw [Nat.card_fun]
    apply Nat.Coprime.pow_right
    rw [Nat.card_eq_fintype_card,Fintype.card_additive,Fintype.card_units]
    obtain ⟨n,_,card⟩ := FiniteField.card k p
    rw [card]
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h1 := Nat.dvd_sub (dvd_pow_self p n.pos.ne') h
    have h2 : 0 < p ^ (n : ℕ) := pow_pos hp.pos _
    rw [show (p : ℕ)^ (n : ℕ) - (p ^ (n : ℕ) - 1) = 1 by omega] at h1
    exact hp.not_dvd_one h1
  have ord0 : ord 0 = e := by simp [ord]
  have ez (g h : G) : e • z g h = 0 := ord0 ▸ hz.2.1 g h
  have cocN (n : ℕ) : coc n z := by
    refine ⟨hz.1, fun g h => ?_,hz.2.2⟩
    rw [show ord n = e * (n+1) from rfl,mul_nsmul,ez,smul_zero]
  have eo : e • o = 0 := by
    apply AddMonoidHom.ext
    intro t
    change e • pair 0 z (kum 0 t) = 0
    rw [←map_nsmul,←ord0,kill,map_zero]
  let sol := ∃ (n : ℕ) (x : G → A), Continuous x ∧ (∀ g, ord n • x g = 0) ∧ diff x = z
  have solzero : sol ↔ o = 0 := by
    constructor
    · rintro ⟨n,x,hx,hn,xd⟩
      have hz' := (duality n z (cocN n)).mpr ⟨x,hx,hn,xd⟩
      apply AddMonoidHom.ext
      intro t
      change pair 0 z (kum 0 t) = 0
      rw [←compat n t,←compare n z hz,hz',AddMonoidHom.zero_apply]
    · intro ho
      obtain ⟨a,ap,hpush⟩ := transfer
      obtain ⟨u,up,ht⟩ := torsion
      let n := a*u-1
      have hn : n+1 = a*u := Nat.sub_add_cancel (Nat.mul_pos ap up)
      have hf (y : Y n) : forget 0 (down n y) = 0 := by
        have hy : ord n • pull (forget n y) = 0 := by
          rw [←map_nsmul,←map_nsmul,kill,map_zero,map_zero]
        have hu := ht _ ⟨ord n,Nat.mul_pos he (Nat.succ_pos _),hy⟩
        rw [trans,hn,mul_nsmul,←hpush,←map_nsmul,hu,map_zero]
      refine ⟨n,(duality n z (cocN n)).mp ?_⟩
      apply AddMonoidHom.ext
      intro y
      obtain ⟨t,et⟩ := (exactK 0 _).mp (hf y)
      rw [compare n z hz,←et]
      exact DFunLike.congr_fun ho t
  have add (x y : A) : j (x+y) = j x * j y := map_mul ι _ _
  have product (x : G → A) (g h : G) :
      (j (x g) * b g) * (j (x h) * b h) =
      j (x g + act g (x h) + z g h) * b (g*h) := by
    rw [mul_assoc,←mul_assoc (b g),commute,mul_assoc _ (b g),defect,add,add]
    simp only [mul_assoc]
  have make (n : ℕ) (x : G → A) (hx : Continuous x) (hn : ∀ g, ord n • x g = 0)
      (hd : diff x = z) : ∃ f : G →* E, Continuous f ∧ (∃ l, ∀ g, f g ∈ coef l) ∧
      ∀ g, f g = j (x g) * b g ∧ q (f g) = σ g := by
    have mult (g h : G) : j (x (g*h)) * b (g*h) = (j (x g) * b g) * (j (x h) * b h) := by
      rw [product,show x g + act g (x h) + z g h = x (g*h) by rw [←hd]; unfold diff; abel]
    refine ⟨MonoidHom.mk' (fun g => j (x g) * b g) mult, (cj.comp hx).mul cb, ?_, ?_⟩
    · obtain ⟨l,hl,hj⟩ := level (finite n).toFinset
      exact ⟨l, fun g => (coef l).mul_mem (hj _ ((finite n).mem_toFinset.mpr (hn g))) (hl g)⟩
    · intro g
      exact ⟨rfl,show q (j (x g) * b g) = σ g by rw [map_mul,qj,qb,one_mul]⟩
  have liftSol : lifts → sol := by
    rintro ⟨f,cf,⟨l,hl⟩,fq⟩
    obtain ⟨x,r,fx,cr,⟨m,hm,hmx⟩,er,ra⟩ := recover l f cf (fun g => ⟨hl g,fq g⟩)
    refine ⟨m-1,r ∘ x,cr,?_,?_⟩
    · intro g
      change (e * (m-1+1)) • r (x g) = 0
      rw [Nat.sub_add_cancel hm,Nat.mul_comm,mul_nsmul,hmx,smul_zero]
    · funext g h
      have eq := map_mul f g h
      rw [fx,fx,fx,product] at eq
      have ex := ji (mul_right_cancel eq)
      change r (x (g*h)) - r (x g) - act g (r (x h)) = z g h
      rw [ex,map_add,map_add,er _ (ez g h),ra]
      abel
  have zeroLift (ho : o = 0) : lifts := by
    obtain ⟨n,x,hx,hn,hd⟩ := solzero.mpr ho
    obtain ⟨f,hf,hl,ef⟩ := make n x hx hn hd
    exact ⟨f,hf,hl,fun g => (ef g).2⟩
  refine ⟨Finite.of_injective res hi,cop,eo,?_,⟨fun h => solzero.mp (liftSol h),zeroLift⟩,?_⟩
  · intro h
    apply zeroLift
    apply AddMonoidHom.ext
    intro t
    rw [ha h t,map_zero,AddMonoidHom.zero_apply]
  · intro h
    obtain ⟨n,x,hx,hn,hd⟩ := liftSol h
    exact ⟨n,x,hx,hn,hd,make n x hx hn hd⟩
