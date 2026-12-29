import Mathlib

namespace CofiberTrace

variable {R : Type} [CommRing R] {X Y Z : Type}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

theorem combine (f : X →ₗ[R] Z) (g : Z →ₗ[R] Y)
    (ex : LinearMap.range f = LinearMap.ker g) {a b : R}
    (ha : ∀ x, a • x = (0 : X)) (hb : ∀ y, b • y = (0 : Y)) :
    ∀ z, (a*b) • z = (0 : Z) := by
  intro z
  have h : b • z ∈ LinearMap.range f := by rw [ex,LinearMap.mem_ker,map_smul,hb]
  obtain ⟨x,hx⟩ := h
  rw [mul_smul,← hx,← map_smul,ha,map_zero]

theorem survivor (f : X →ₗ[R] Y) (r : R) [Nontrivial X]
    (ker : ∀ a, f a = 0 ↔ ∃ x, r • x = a)
    (nil : ∃ n : ℕ, ∀ a, r^n • a = (0 : X)) : Nontrivial Y := by
  by_contra! h
  have sur (n : ℕ) (a : X) : ∃ x : X, r^n • x = a := by
    induction n generalizing a with
    | zero => exact ⟨a,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := (ker a).mp (Subsingleton.elim _ _)
      obtain ⟨x,hx⟩ := ih b
      exact ⟨x,by rw [pow_succ',mul_smul,hx,hb]⟩
  obtain ⟨u,hu⟩ := exists_ne (0 : X)
  obtain ⟨n,hn⟩ := nil
  obtain ⟨x,hx⟩ := sur n u
  exact hu (hx.symm.trans (hn x))

theorem polyNil {E D : Type} [Field E] [Algebra E R] [Ring D] [Algebra E D]
    (I : Ideal R) {m : ℕ} (f : R →ₐ[E] D) (hk : I^m ≤ RingHom.ker f.toRingHom)
    (t : D) (ht : ∀ x, Commute t (f x)) {d : ℕ} (a : Fin (d+1) → R)
    (b : Fin (d+1) → E) (ha : ∀ j, a j - algebraMap E R (b j) ∈ I)
    (h : ∑ j, f (a j) * t ^ j.val = 0) :
    (∑ j, b j • t ^ j.val)^m = 0 := by
  let p := ∑ j, b j • t ^ j.val
  let δ := fun j => algebraMap E R (b j) - a j
  have hδ (j) : δ j ∈ I := by simpa [δ] using I.neg_mem (ha j)
  have ep : p = ∑ j, f (δ j) * t ^ j.val := by
    simp only [δ,map_sub,AlgHom.commutes,sub_mul,← Algebra.smul_def,Finset.sum_sub_distrib,h,sub_zero,p]
  have step (e l : ℕ) (hl : e+l = m) (x : R) (hx : x ∈ I^l) : p^e * f x = 0 := by
    induction e generalizing l x with
    | zero =>
      have hm : l = m := by omega
      subst l
      rw [pow_zero,one_mul]
      exact hk hx
    | succ e ih =>
      rw [pow_succ,mul_assoc]
      conv_lhs =>
        rhs
        lhs
        rw [ep]
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hmem : δ j * x ∈ I^(l+1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul (hδ j) hx
      have he := ih (l+1) (by omega) _ hmem
      rw [map_mul] at he
      rw [mul_assoc (f (δ j)),((ht x).pow_left j.val).eq,← mul_assoc (f (δ j)),← mul_assoc,he,zero_mul]
  simpa [p] using step m 0 (by omega) 1 (by simp)

end CofiberTrace

theorem Conjectures.LanglandsBridges.NilpotentExcursionCofibersAndExtendingLegs : (by
  classical
  exact
    ∀ (E R : Type) [Field E] [CharZero E] [CommRing R] [Algebra E R]
      [IsNoetherianRing R] (Γ G : Type) [Group Γ] [Group G] [TopologicalSpace G]
      (ι : Γ →* G) (N : Subgroup G) [N.Normal] (c : Γ → R) (ℓ : ℕ),
      DenseRange ι → ℓ.Prime →
      let I := Ideal.span (Set.range c)
      ∀ (O W : Type) (K : O) (bounded : Set O) (H : W → O → O) (cof : O → Γ → O)
        (pair : O → O → O → Prop) (retract : O → O → Prop)
        (T Y : O → Type) [∀ P, AddCommGroup (T P)] [∀ P, Module R (T P)]
        [∀ P, AddCommGroup (Y P)] [∀ P, Module R (Y P)],
        let ann := fun P => Module.annihilator R (Y P)
        let cone := fun {A B : Type} [AddCommGroup A] [Module R A]
          [AddCommGroup B] [Module R B] (r : R) (f : A →ₗ[R] B) (g : B →ₗ[R] A) =>
            (∀ a, (f a = 0 ↔ ∃ x, r • x = a)) ∧
            LinearMap.range f = LinearMap.ker g ∧
            (∀ b, r • g b = 0)
        let thick := fun P : O => {Q : O | ∀ s : Set O, (P ∈ s →
          (∀ w, H w P ∈ s) →
          (∀ x y z, (pair x y z → x ∈ s → y ∈ s → z ∈ s)) →
          (∀ x y, (retract x y → x ∈ s → y ∈ s)) → Q ∈ s)}
        K ∈ bounded → (∀ P γ, (P ∈ bounded → cof P γ ∈ bounded)) →
        (∀ w P, (P ∈ bounded → H w P ∈ bounded)) →
        (∀ x y, (retract x y → x ∈ bounded → y ∈ bounded)) →
        (∀ x y z, (pair x y z → x ∈ bounded → y ∈ bounded → z ∈ bounded)) →
        (∀ w v P, ∃ u, H w (H v P) = H u P) →
        (∀ w x y z, (pair x y z → pair (H w x) (H w y) (H w z))) →
        (∀ w x y, (retract x y → retract (H w x) (H w y))) →
        (∀ w P, ann P ≤ ann (H w P)) →
        (∀ x y, (retract x y → ann x ≤ ann y)) →
        (∀ x y z, (pair x y z → ∃ (f : Y x →ₗ[R] Y z) (g : Y z →ₗ[R] Y y),
          LinearMap.range f = LinearMap.ker g)) →
        (∀ P γ, ∃ (f : T P →ₗ[R] T (cof P γ)) (g : T (cof P γ) →ₗ[R] T P),
          cone (c γ) f g) →
        (∀ P γ, ∃ (f : Y P →ₗ[R] Y (cof P γ)) (g : Y (cof P γ) →ₗ[R] Y P),
          cone (c γ) f g) →
        Nontrivial (T K) → (∀ γ, ∃ d : ℕ, ∀ x : T K, c γ ^ d • x = 0) →
        ∃ l : List Γ,
          let P := l.foldl cof K
          Nontrivial (T P) ∧ P ∈ bounded ∧ thick P ⊆ bounded ∧
          (∀ Q ∈ thick P, ∀ w, H w Q ∈ thick P) ∧
          ∀ Q ∈ thick P, (∃ m : ℕ, I ^ m ≤ ann Q) ∧
          ∀ (n d : ℕ) (Z B : Type)
            [AddCommGroup Z] [Module E Z] [AddCommGroup B] [Module E B]
            (f : R →ₐ[E] Module.End E Z) (ρ : Fin n → G →* Module.End E Z)
            (σ : G →* Module.End E B) (u : B →ₗ[E] Z)
            (a : Γ → Fin (d+1) → R) (b : G → Fin (d+1) → E),
            ann Q ≤ RingHom.ker f.toRingHom → Function.Injective u →
            (∀ g x, u (σ g x) = (List.ofFn (fun i => ρ i g)).prod (u x)) →
            (∀ i g r, Commute (ρ i g) (f r)) →
            (∀ γ j, a γ j - algebraMap E R (b (ι γ) j) ∈ I) →
            (∀ i γ, (∑ j, f (a γ j) * (ρ i (ι γ)) ^ j.val) = 0) →
            let eval := fun (i : Fin n) (g : G) =>
              ∑ j, b g j • (ρ i g) ^ j.val
            (∀ i (m : ℕ), IsClosed {g | (eval i g)^m = 0}) →
            (∀ i g, (g ∈ N → eval i g = (ρ i g - 1)^d)) →
            ∀ (J : Type) (A : J → Type) [∀ j, Group (A j)] [∀ j, Finite (A j)]
              (r : Fin n → ∀ j, G →* A j),
              (∀ i g, ((∀ j, r i j g = 1) → ρ i g = 1)) →
              (∀ i g, ((∃ m : ℕ, (ρ i g - 1)^m = 0) →
                ∀ j, ∃ h : ℕ, r i j g ^ (ℓ^h) = 1)) →
              (∀ i j (L : Subgroup (A j)), (N.map (r i j) ≤ L →
                (∀ v ∈ L, ∃ h : ℕ, v ^ (ℓ^h) = 1) → N.map (r i j) = ⊥)) →
              (∀ i g, (g ∈ N → ρ i g = 1)) ∧
                ∃ τ : (G ⧸ N) →* Module.End E B,
                  ∀ g, τ (QuotientGroup.mk g) = σ g) := by
  classical
  intro E R _ _ _ _ _ Γ G _ _ _ ι N _ c ℓ dense prime I O W K bounded H cof pair retract T Y _ _ _ _ ann cone thick hK hcof hH hr hp hcomp hpair hret hHa hra hex hT hY hnt hnil
  have finite : I.FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range c)).mp finite
  have pre (x : ↥s) : ∃ γ, c γ = x.val := hs x.property
  choose pick hpick using pre
  let l := s.attach.toList.map pick
  have fold (t : List Γ) :
      let P := t.foldl cof K
      (Nontrivial (T P) ∧ P ∈ bounded) ∧
        (∀ γ, ∃ d : ℕ, ∀ x : T P, c γ ^ d • x = 0) ∧
        ∀ γ ∈ t, c γ ∈ (ann P).radical := by
    induction t using List.reverseRecOn with
    | nil => exact ⟨⟨hnt,hK⟩,hnil,by simp⟩
    | append_singleton t γ ih =>
      let P := t.foldl cof K
      obtain ⟨⟨hnt',hb⟩,hn',hγ⟩ := ih
      obtain ⟨f,g,hf,hfg,hg⟩ := hT P γ
      obtain ⟨u,v,hu,huv,hv⟩ := hY P γ
      rw [List.foldl_append]
      refine ⟨⟨CofiberTrace.survivor f _ hf (hn' γ),hcof P γ hb⟩,?_,?_⟩
      · intro a
        obtain ⟨d,hd⟩ := hn' a
        exact ⟨d+d,by rw [pow_add];exact CofiberTrace.combine f g hfg hd hd⟩
      · intro a ha
        rcases List.mem_append.mp ha with h|h
        · obtain ⟨d,hd⟩ := hγ a h
          refine ⟨d+d,Module.mem_annihilator.mpr ?_⟩
          rw [pow_add]
          exact CofiberTrace.combine u v huv (Module.mem_annihilator.mp hd) (Module.mem_annihilator.mp hd)
        · obtain rfl := List.mem_singleton.mp h
          refine ⟨2,Module.mem_annihilator.mpr ?_⟩
          change ∀ y : Y (cof P a), c a ^ 2 • y = 0
          intro y
          have hh : c a • y ∈ LinearMap.range u := by rw [huv,LinearMap.mem_ker,map_smul,hv]
          obtain ⟨w,hw⟩ := hh
          rw [sq,mul_smul,← hw,← map_smul]
          exact (hu _).mpr ⟨w,rfl⟩
  let P := l.foldl cof K
  obtain ⟨⟨h₁,h₂⟩,_,h₃⟩ := fold l
  have main : I ≤ (ann P).radical := by
    change Submodule.span R (Set.range c) ≤ _
    rw [hspan]
    apply Submodule.span_le.mpr
    intro x hx
    let y : ↥s := ⟨x,hx⟩
    have h : pick y ∈ l := List.mem_map.mpr ⟨y,by simp,rfl⟩
    have he : c (pick y) = x := hpick y
    rw [← he]
    exact h₃ _ h
  refine ⟨l,h₁,h₂,?_,?_,?_⟩
  · exact fun Q hQ => hQ bounded h₂ (fun w => hH w P h₂) hp hr
  · intro Q hQ w s hs hh hp' hr'
    refine hQ {x | H w x ∈ s} (hh w) ?_ ?_ ?_
    · intro v
      obtain ⟨u,hu⟩ := hcomp w v P
      exact show H w (H v P) ∈ s from hu.symm ▸ hh u
    · exact fun x y z h hx hy => hp' _ _ _ (hpair w x y z h) hx hy
    · exact fun x y h hx => hr' _ _ (hret w x y h) hx
  · intro Q hQ
    have closed : I ≤ (ann Q).radical := by
      refine hQ {x | I ≤ (ann x).radical} main
        (fun w => main.trans (Ideal.radical_mono (hHa w P))) ?_
        (fun x y h hx => le_trans hx (Ideal.radical_mono (hra _ _ h)))
      intro x y z h hx hy a ha
      obtain ⟨f,g,hfg⟩ := hex x y z h
      obtain ⟨m,hm⟩ := hx ha
      obtain ⟨n,hn⟩ := hy ha
      refine ⟨m+n,Module.mem_annihilator.mpr ?_⟩
      rw [pow_add]
      exact CofiberTrace.combine f g hfg (Module.mem_annihilator.mp hm) (Module.mem_annihilator.mp hn)
    obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg closed finite
    refine ⟨⟨m,hm⟩,?_⟩
    intro n d Z B _ _ _ _ f ρ σ u a b hk hi hu hρ ha hb eval hcl hev J A _ _ r sep hn hl
    have nil (i : Fin n) (g : G) : eval i g ^ m = 0 := by
      refine dense.induction_on (p := fun z => eval i z ^ m = 0) g (hcl i m) ?_
      exact fun γ => CofiberTrace.polyNil I f (hm.trans hk) _ (hρ i (ι γ))
        (a γ) (b (ι γ)) (ha γ) (hb i γ)
    have one (i : Fin n) (g : G) (hg : g ∈ N) : ρ i g = 1 := by
      apply sep
      intro j
      have bot := hl i j (N.map (r i j)) le_rfl (by
        rintro v ⟨x,hx,rfl⟩
        apply hn i x
        exact ⟨d*m,by rw [pow_mul,← hev i x hx,nil]⟩)
      have hh : r i j g ∈ N.map (r i j) := ⟨g,hg,rfl⟩
      rw [bot] at hh
      exact hh
    have ker : N ≤ σ.ker := by
      intro g hg
      change σ g = 1
      apply LinearMap.ext
      intro x
      apply hi
      rw [hu,show (fun i => ρ i g) = fun _ => 1 from funext (fun i => one i g hg),
          List.ofFn_const,List.prod_replicate,one_pow]
      rfl
    exact ⟨one,QuotientGroup.lift N σ ker,fun g => rfl⟩
