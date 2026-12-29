import Mathlib


namespace ConstTerm185

private theorem integral {G I J V : Type} [Group G] [AddCommMonoid V]
    (K : Subgroup G) (s : Finset I) (t : Finset J) (a : I → G) (b : J → G)
    (f : G → V)
    (right : ∀ x y, x⁻¹*y ∈ K → f x = f y)
    (ha : ∀ x ∈ s, ∀ y ∈ s, (a x)⁻¹ * a y ∈ K → x = y)
    (hb : ∀ x ∈ t, ∀ y ∈ t, (b x)⁻¹ * b y ∈ K → x = y)
    (hf : ∀ x ∈ s, f (a x) ≠ 0 → ∃ y ∈ t, (b y)⁻¹ * a x ∈ K)
    (hg : ∀ y ∈ t, f (b y) ≠ 0 → ∃ x ∈ s, (a x)⁻¹ * b y ∈ K) :
    ∑ i ∈ s, f (a i) = ∑ j ∈ t, f (b j) := by
  classical
  have row {L : Type} (u : Finset L) (p : L → G) (x : G)
      (hu : ∀ i ∈ u, ∀ j ∈ u, (p i)⁻¹ * p j ∈ K → i = j)
      (h : f x ≠ 0 → ∃ i ∈ u, (p i)⁻¹*x ∈ K) :
      f x = ∑ i ∈ u, if (p i)⁻¹ * x ∈ K then f x else 0 := by
    by_cases hx : f x = 0
    · simp [hx]
    obtain ⟨i,hi,hm⟩ := h hx
    rw [Finset.sum_eq_single_of_mem i hi,ite_eq_left hm]
    intro j hj hj'
    apply ite_eq_right
    intro h'
    exact hj' (hu j hj i hi (by simpa [mul_assoc] using K.mul_mem h' (K.inv_mem hm)))
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, if (b j)⁻¹*a i ∈ K then f (a i) else 0 :=
      Finset.sum_congr rfl fun i hi => row _ _ _ hb (hf _ hi)
    _ = ∑ j ∈ t, ∑ i ∈ s, if (a i)⁻¹*b j ∈ K then f (b j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have iff : (b j)⁻¹*a i ∈ K ↔ (a i)⁻¹*b j ∈ K := by
        rw [← K.inv_mem_iff, mul_inv_rev,inv_inv]
      rw [iff]
      split_ifs with h
      · exact right _ _ h
      · rfl
    _ = _ := Finset.sum_congr rfl fun j hj => (row _ _ _ ha (hg _ hj)).symm

private theorem nest {X : Type} [TopologicalSpace X] {s : Set X} (h : IsCompact s)
    (a : ℕ → Set X) (hc : ∀ i, IsClosed (a i)) (hd : ∀ i, a (i+1) ⊆ a i)
    (h0 : (s ∩ a 0).Nonempty) (hn : ∀ i, (s ∩ a i).Nonempty → (s ∩ a (i+1)).Nonempty) :
    ∃ x ∈ s, ∀ i, x ∈ a i := by
  have hei (i) : (s ∩ a i).Nonempty := Nat.rec h0 hn i
  have hm : Antitone a := antitone_nat_of_succ_le hd
  have H := h.inter_iInter_nonempty a hc (by
    intro u
    obtain ⟨x,hx,hm'⟩ := hei (u.sup id)
    exact ⟨x,hx,Set.mem_iInter₂.mpr fun i hi => hm (Finset.le_sup (f := id) hi) hm'⟩)
  obtain ⟨x,hx,hu⟩ := H
  exact ⟨x,hx,Set.mem_iInter.mp hu⟩
end ConstTerm185


set_option maxHeartbeats 3800000 in
theorem Conjectures.LanglandsBridges.V22Part3HyperspecialConstantTerm : (by
  classical
  exact
    ∀ (G P M : Type) [Group G] [Group P] [Group M]
      [TopologicalSpace G] [TopologicalSpace P]
      (K : Subgroup G) (H : Subgroup M) (e : P →* G)
      (q : P →* M) (l : M →* P)
      (flag : G → ℕ → Set G) (fib : M → ℕ → Set P)
      (std : Bool) (O : Subgroup M),
      let J := K.comap e
      let N := q.ker
      let cover := fun {X : Type} [TopologicalSpace X] (s : Set X)
          (A : ℕ → Set X) =>
        (∀ i, IsClosed (A i)) ∧
        (∀ i, A (i+1) ⊆ A i) ∧
        (s ∩ A 0).Nonempty ∧
        ∀ i, (s ∩ A i).Nonempty → (s ∩ A (i+1)).Nonempty
      Function.Injective e → (∀ m, q (l m) = m) →
      IsCompact (K : Set G) → IsCompact (J : Set P) →
      (∀ g, cover (K : Set G) (flag g) ∧
        ∀ k ∈ K, (∀ i, k ∈ flag g i) → g*k⁻¹ ∈ e.range) →
      (∀ p ∈ J, q p ∈ H) →
      (∀ m ∈ H, cover (J : Set P) (fib m) ∧
        ∀ p ∈ J, (∀ i, p ∈ fib m i) → q p = m) →
      (std = true → (∀ p ∈ J, q p ∈ O) ∧ (∀ m ∈ O, l m ∈ J)) →
      let U := J.map q
      (∀ g : G, ∃ p : P, ∃ k ∈ K, g = e p * k) ∧ U = H ∧
      (std = true → U = O) ∧
      ∀ (d : M →* ℂˣ) (x : G → ℂ) (S : Finset P) (T : Finset M)
        (R : M → Finset P),
        let D := fun m => (d m).val
        let A := fun m => D m * ∑ n ∈ R m, x (e (l m * n))
        let ind := fun {V : Type} [AddCommGroup V] [Module ℂ V]
            (π : M →* Module.End ℂ V) (F : G → V) =>
          (∀ p g, F (e p * g) = D (q p) • π (q p) (F g)) ∧
          ∀ g, ∀ k ∈ K, F (g*k) = F g
        (∀ h ∈ H, d h = 1) →
        (∀ g, ∀ k ∈ K, x (g*k) = x g ∧ x (k*g) = x g) →
        (∀ p ∈ S, ∀ r ∈ S, p⁻¹*r ∈ J → p = r) →
        (∀ p, x (e p) ≠ 0 → ∃ r ∈ S, r⁻¹*p ∈ J) →
        (∀ p ∈ S, ∃ m ∈ T, m⁻¹*q p ∈ H) →
        (∀ m ∈ T, ∀ u ∈ T, m⁻¹*u ∈ H → m = u) →
        (∀ m, (∀ n ∈ R m, n ∈ N) ∧
          (∀ n ∈ R m, ∀ r ∈ R m, n⁻¹*r ∈ J → n = r) ∧
          ∀ n ∈ N, x (e (l m * n)) ≠ 0 → ∃ r ∈ R m, r⁻¹*n ∈ J) →
        (∀ m, ∀ h ∈ H, A (m*h) = A m ∧ A (h*m) = A m) ∧
        (∀ m, A m ≠ 0 → ∃ u ∈ T, u⁻¹*m ∈ H) ∧
        (∀ L : G → ℂ, (∀ g, ∀ k ∈ K, L (g*k) = L g) →
          (∀ n ∈ N, ∀ g, L (e n*g) = L g) →
          let B := fun m => L (e (l m)) / D m
          (∀ m, ∀ h ∈ H, B (m*h) = B m) ∧
          ∀ m, (∑ p ∈ S, x (e p) * L (e (l m * p))) / D m =
            ∑ u ∈ T, A u * B (m*u)) ∧
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : M →* Module.End ℂ V),
          let fixed := {v : V | ∀ h ∈ H, π h v = v}
          let Con := fun v => ∑ m ∈ T, A m • π m v
          let Act := fun (F : G → V) g => ∑ p ∈ S, x (e p) • F (g*e p)
          Set.BijOn (fun F : G → V => F 1) {F | ind π F} fixed ∧
          (∀ F, ind π F → ind π (Act F) ∧ Act F 1 = Con (F 1)) ∧
          (∀ F, ind π F → F ≠ 0 →
            ∀ s t : ℂ, Act F = s • F → Con (F 1) = t • F 1 → s = t) ∧
          (∀ v ∈ fixed, v ≠ 0 → (∀ w ∈ fixed, ∃ z : ℂ, w = z • v) →
            ∃ F, ind π F ∧ F 1 = v ∧
              (∀ Y, ind π Y → ∃ z : ℂ, Y = z • F) ∧
              ∀ t : ℂ, Con v = t • v → Act F = t • F) ∧
          ∀ (χ : M →* ℂˣ) (c : ℂˣ) (j : ℤ) (r : ℕ)
            (Z : M → ℂ) (W : Finset M),
            (∀ h ∈ H, χ h = 1) →
            (∀ m, Z m ≠ 0 → χ m = c ^ ((r:ℤ)*j)) →
            (∀ v, (∀ h ∈ H, (χ h).val • π h v = v) ↔ v ∈ fixed) ∧
            ∀ v t, (∑ m ∈ W, Z m • π m v) = (t : ℂ) • v →
              (∑ m ∈ W, Z m • ((χ m).val • π m v)) =
                (((c^r)^j).val * t) • v) := by
  classical
  intro G P M _ _ _ _ _ K H e q l flag fib std O J N cover he hq hk hj hflag hH hf hstd U
  have dec (g : G) : ∃ p : P, ∃ k ∈ K, g = e p * k := by
    obtain ⟨⟨a,b,c,d⟩,t⟩ := hflag g
    obtain ⟨k,hk',ht⟩ := ConstTerm185.nest hk _ a b c d
    obtain ⟨p,hp⟩ := t k hk' ht
    exact ⟨p,k,hk',by rw [hp,inv_mul_cancel_right]⟩
  have lift (m) (hm : m ∈ H) : ∃ p ∈ J, q p = m := by
    obtain ⟨⟨a,b,c,d⟩,t⟩ := hf m hm
    obtain ⟨p,hp,ht⟩ := ConstTerm185.nest hj _ a b c d
    exact ⟨p,hp,t p hp ht⟩
  refine ⟨dec, le_antisymm (fun _ ⟨p,hp,eq⟩ => eq ▸ hH p hp) (fun m hm => lift m hm), ?_, ?_⟩
  · intro ht
    obtain ⟨h1,h2⟩ := hstd ht
    exact le_antisymm (fun _ ⟨p,hp,eq⟩ => eq ▸ h1 p hp) (fun m hm => ⟨l m,h2 m hm,hq m⟩)
  intro d x S T R D A ind hd hx hS hcov hT hs hR
  have rel (p r : P) (h : p⁻¹*r ∈ J) : (q p)⁻¹ * q r ∈ H := by
    simpa using hH _ h
  have relG (p r : P) : (e p)⁻¹ * e r ∈ K ↔ p⁻¹*r ∈ J := by
    change _ ↔ e (p⁻¹*r) ∈ K
    rw [map_mul,map_inv]
  have xe (g t : G) (h : g⁻¹*t ∈ K) : x g = x t := by
    simpa using ((hx g _ h).1).symm
  have xp (p r : P) (h : p⁻¹*r ∈ J) : x (e p) = x (e r) := xe _ _ ((relG _ _).mpr h)
  have qe (u : M) (n : P) (hn : n ∈ R u) : q (l u*n) = u := by
    rw [map_mul,hq,MonoidHom.mem_ker.mp ((hR u).1 n hn),mul_one]
  have hit (u : M) (p : P) (hp : u⁻¹*q p ∈ H) (hne : x (e p) ≠ 0) :
      ∃ n ∈ R u, (l u*n)⁻¹*p ∈ J := by
    obtain ⟨j,hj',hjv⟩ := lift _ hp
    let r := (l u)⁻¹*p*j⁻¹
    have hr : r ∈ N := by
      change q r = 1
      dsimp only [r]
      rw [map_mul,map_mul,map_inv,map_inv,hq,hjv,mul_inv_cancel]
    have hw : l u*r = p*j⁻¹ := by dsimp [r]; group
    have hne' : x (e (l u*r)) ≠ 0 := by
      rw [xp _ p (by rw [hw]; simpa using hj')]
      exact hne
    obtain ⟨n,hn,he'⟩ := (hR u).2.2 r hr hne'
    refine ⟨n,hn,?_⟩
    have hh := J.mul_mem he' hj'
    dsimp [r] at hh
    simpa [mul_assoc] using hh
  have uni (m : M) (s : P) (n) (hn : n ∈ R m) (r) (hr : r ∈ R m)
      (h : (s*(l m*n))⁻¹ * (s*(l m*r)) ∈ J) : n = r :=
    (hR m).2.1 n hn r hr (by simpa [mul_assoc] using h)
  have changeLift (m u : M) (j : P) (hj' : j ∈ J) (hm : m⁻¹*q j*u ∈ H) :
      (∑ n ∈ R u, x (e (l u*n))) = ∑ n ∈ R m, x (e (l m*n)) := by
    have shift (r : P) : x (e (j*r)) = x (e r) := by rw [map_mul]; exact (hx (e r) _ hj').2
    have aux := ConstTerm185.integral J (R u) (R m)
      (fun n => j*(l u*n)) (fun n => 1*(l m*n)) (fun p => x (e p))
      xp (uni u j) (uni m 1) (by
        intro n hn hw
        simpa only [one_mul] using hit m (j*(l u*n))
          (by rw [map_mul,qe u n hn,← mul_assoc];exact hm) hw) (by
        intro n hn hw
        simp only [one_mul] at hw ⊢
        obtain ⟨r,hr,hr'⟩ := hit u (j⁻¹*(l m*n)) (by
          rw [map_mul,map_inv,qe m n hn]
          simpa [mul_assoc] using H.inv_mem hm) (by
            rw [show x (e (j⁻¹*(l m*n))) = x (e (l m*n)) by
              rw [map_mul]; exact (hx _ _ (J.inv_mem hj')).2]
            exact hw)
        exact ⟨r,hr,by simpa [mul_assoc] using hr'⟩)
    simpa only [one_mul,shift] using aux
  have Dmul (u v : M) : D (u*v) = D u * D v := by simp [D]
  have Dnz (u : M) : D u ≠ 0 := (d u).ne_zero
  have Dh (h : M) (hh : h ∈ H) : D h = 1 := by simp [D,hd h hh]
  have expand {V : Type} [AddCommGroup V] (F : P → V)
      (hz : ∀ p, x (e p) = 0 → F p = 0)
      (heq : ∀ p r, p⁻¹*r ∈ J → F p = F r) :
      ∑ p ∈ S, F p = ∑ m ∈ T, ∑ n ∈ R m, F (l m*n) := by
    rw [Finset.sum_sigma']
    refine ConstTerm185.integral J S (T.sigma R) id
      (fun a : Σ _ : M, P => l a.1*a.2) F heq hS ?_ ?_ ?_
    · rintro ⟨u,n⟩ h1 ⟨v,r⟩ h2 h
      obtain ⟨hu,hn⟩ := Finset.mem_sigma.mp h1
      obtain ⟨hv,hr⟩ := Finset.mem_sigma.mp h2
      change (l u*n)⁻¹*(l v*r) ∈ J at h
      have hh := rel _ _ h
      rw [qe u n hn,qe v r hr] at hh
      have huv : u = v := hs _ hu _ hv hh
      subst v
      have he' : n = r := (hR u).2.1 n hn r hr (by simpa [mul_assoc] using h)
      rw [he']
    · intro p hp hf
      obtain ⟨u,hu,hu'⟩ := hT p hp
      obtain ⟨n,hn,hv⟩ := hit _ _ hu' (fun h' => hf (hz p h'))
      exact ⟨⟨u,n⟩, Finset.mem_sigma.mpr ⟨hu,hn⟩,hv⟩
    · intro y _ hy
      exact hcov _ (fun h' => hy (hz _ h'))
  refine ⟨?_,?_,?_,?_⟩
  · intro m h hh
    constructor
    · have ht := changeLift m (m*h) 1 J.one_mem (by simpa using hh)
      simp only [A,Dmul,Dh h hh,mul_one,ht]
    · obtain ⟨j,hj',hqj⟩ := lift _ hh
      have ht := changeLift (h*m) m j hj' (by rw [hqj];simp [mul_assoc])
      dsimp only [A]
      rw [Dmul,Dh h hh,one_mul,ht]
  · intro m hm
    have hn : ∃ n ∈ R m, x (e (l m*n)) ≠ 0 := by
      by_contra! h
      exact hm (by simp only [A,Finset.sum_eq_zero h,mul_zero])
    obtain ⟨n,hn,hn'⟩ := hn
    obtain ⟨r,hr,hp⟩ := hcov _ hn'
    obtain ⟨u,hu,hu'⟩ := hT _ hr
    have hv := rel _ _ hp
    rw [qe m n hn] at hv
    exact ⟨u,hu,by simpa [mul_assoc] using H.mul_mem hu' hv⟩
  · intro L hK hN B
    have low (p r : P) (h : q p = q r) : L (e p) = L (e r) := by
      have h' : p*r⁻¹ ∈ N := by change q _ = 1; rw [map_mul,map_inv,h,mul_inv_cancel]
      simpa [← map_mul] using hN _ h' (e r)
    constructor
    · intro m h hh
      obtain ⟨j,hj',he'⟩ := lift h hh
      dsimp only [B]
      rw [Dmul,Dh h hh,mul_one,low _ (l m*j) (by rw [hq,map_mul,hq,he']),map_mul,hK _ _ hj']
    · intro m
      have ex := expand (fun p => x (e p) * L (e (l m*p))) (fun p hp => by rw [hp,zero_mul]) (by
        intro p r h
        rw [xp _ _ h]
        have he' : r = p*(p⁻¹*r) := by group
        conv_rhs => arg 2; rw [he', ← mul_assoc,map_mul,hK _ _ h])
      rw [ex,Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => ?_
      have he' (n) (hn : n ∈ R u) : L (e (l m*(l u*n))) = L (e (l (m*u))) :=
        low _ _ (by rw [map_mul,hq,qe u n hn,hq])
      rw [Finset.sum_congr rfl (fun n hn => congrArg (x (e (l u*n)) * ·) (he' n hn)),← Finset.sum_mul]
      dsimp only [A,B]
      rw [Dmul]
      field_simp [Dnz]
  · intro V _ _ π fixed Con Act
    have onH (F : G → V) (h : ind π F) : F 1 ∈ fixed := by
      intro m hm
      obtain ⟨j,hj',hjv⟩ := lift m hm
      have h1 := h.1 j 1
      rw [hjv,Dh _ hm,one_smul,mul_one] at h1
      exact h1.symm.trans (by simpa using h.2 1 (e j) hj')
    have unique {F I : G → V} (hF : ind π F) (hI : ind π I) (heq : F 1 = I 1) : F = I := by
      funext g
      obtain ⟨p,k,hm,rfl⟩ := dec g
      rw [hF.2 _ _ hm,hI.2 _ _ hm]
      simpa only [mul_one] using (hF.1 p 1).trans
        ((congrArg (fun v => D (q p) • π (q p) v) heq).trans (hI.1 p 1).symm)
    have ext (v : V) (hv : v ∈ fixed) : ∃ F : G → V, ind π F ∧ F 1 = v := by
      let f (p : P) := D (q p) • π (q p) v
      choose p k hk₁ eq using dec
      let F := fun g : G => f (p g)
      have fx (u w : P) (h : u⁻¹*w ∈ J) : f u = f w := by
        let t := (q u)⁻¹*q w
        have hm : t ∈ H := rel _ _ h
        have qt : q w = q u*t := by dsimp [t];group
        change D (q u) • π (q u) v = D (q w) • π (q w) v
        rw [qt,Dmul,Dh t hm,mul_one,map_mul,mul_apply_eq_comp,hv t hm]
      have val (u : P) (j : G) (hj' : j ∈ K) : F (e u*j) = f u := by
        apply fx
        rw [← relG]
        have h := eq (e u*j)
        have heq : e u = e (p (e u*j)) * k (e u*j) * j⁻¹ := eq_mul_inv_iff_mul_eq.mpr h
        have hm : (e (p (e u*j)))⁻¹ * e u = k (e u*j) * j⁻¹ :=
          inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc]; exact heq)
        rw [hm]
        exact K.mul_mem (hk₁ (e u*j)) (K.inv_mem hj')
      have vg (g : G) : F g = f (p g) := rfl
      refine ⟨F, ⟨?_,?_⟩, ?_⟩
      · intro u g
        conv_lhs => rw [eq g,← mul_assoc,← map_mul,val _ _ (hk₁ g)]
        rw [vg]
        dsimp only [f]
        rw [map_mul,Dmul,map_mul,mul_apply_eq_comp,map_smul,mul_smul]
      · intro g j hj'
        conv_lhs => rw [eq g,mul_assoc,val _ _ (K.mul_mem (hk₁ g) hj')]
      · simpa [f,D] using val 1 1 K.one_mem
    have scalar (F : G → V) (hF : ind π F) (c : ℂ) : ind π (c • F) := by
      constructor
      · intro p g
        simp only [Pi.smul_apply,hF.1,map_smul,smul_comm c]
      · intro g k hk'
        simp only [Pi.smul_apply,hF.2 g k hk']
    have act (F : G → V) (hF : ind π F) : ind π (Act F) ∧ Act F 1 = Con (F 1) := by
      refine ⟨⟨?_,?_⟩, ?_⟩
      · intro p g
        simp only [Act,mul_assoc,hF.1,map_sum,map_smul,Finset.smul_sum]
        exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _
      · intro g k hk'
        let w := fun t : G => x t • F (g*t)
        have hw (u v : G) (h : u⁻¹*v ∈ K) : w u = w v := by
          have e := hF.2 (g*u) _ h
          rw [mul_assoc,mul_inv_cancel_left] at e
          dsimp [w]
          rw [xe _ _ h,e]
        have hsep (t : G) (p) (hp : p ∈ S) (r) (hr : r ∈ S)
            (h : (t*e p)⁻¹*(t*e r) ∈ K) : p = r := by
          exact hS _ hp _ hr ((relG _ _).mp (by simpa [mul_assoc] using h))
        have hitG (u : G) (hu : x u ≠ 0) : ∃ p ∈ S, (e p)⁻¹*u ∈ K := by
          obtain ⟨p,t,ht,rfl⟩ := dec u
          rw [(hx _ _ ht).1] at hu
          obtain ⟨r,hr,he'⟩ := hcov p hu
          exact ⟨r,hr,by rw [← mul_assoc];exact K.mul_mem ((relG _ _).mpr he') ht⟩
        have h := ConstTerm185.integral K S S (fun p => k*e p) (fun p => 1*e p)
          w hw (hsep k) (hsep 1) (by
            intro p hp hn
            simpa only [one_mul] using hitG (k*e p) (fun hz => hn (by dsimp [w];rw [hz,zero_smul]))) (by
            intro p hp hn
            simp only [one_mul] at hn ⊢
            obtain ⟨r,hr,hh⟩ := hitG (k⁻¹*e p) (by
              rw [(hx _ _ (K.inv_mem hk')).2]
              exact fun hz => hn (by dsimp [w];rw [hz,zero_smul]))
            exact ⟨r,hr,by simpa [mul_assoc] using hh⟩)
        simpa only [Act,w,one_mul,mul_assoc,fun t => (hx t k hk').2] using h
      · have h := expand (fun p => x (e p) • F (e p)) (by
          intro p hp
          rw [hp,zero_smul]) (by
          intro p r h
          have hr := hF.2 (e p) _ ((relG _ _).mpr h)
          rw [mul_inv_cancel_left] at hr
          rw [xp _ _ h,hr])
        simp only [Act,one_mul,h,Con,A,mul_smul,Finset.sum_smul,Finset.smul_sum]
        refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
        have h' := hF.1 (l m*n) 1
        rw [mul_one,qe m n hn] at h'
        rw [h',smul_comm]
    refine ⟨⟨fun F h => onH _ h,fun _ hF _ hG heq => unique hF hG heq,
      fun v hv => ext v hv⟩,act,?_,?_,?_⟩
    · intro F hF hn s t hs' ht
      have hv : F 1 ≠ 0 := by
        intro h
        apply hn
        funext g
        obtain ⟨p,k,hk',rfl⟩ := dec g
        rw [hF.2 _ _ hk']
        simpa [h] using hF.1 p 1
      exact (smul_left_injective ℂ hv) ((congrFun hs'.symm 1).trans ((act F hF).2.trans ht))
    · intro v hv hn hl
      obtain ⟨F,hF,he⟩ := ext _ hv
      refine ⟨F,hF,he,?_,?_⟩
      · intro Y hY
        obtain ⟨z,hz⟩ := hl _ (onH _ hY)
        exact ⟨z,unique hY (scalar F hF z) (by simp only [Pi.smul_apply,he,hz])⟩
      · intro t ht
        apply unique (act F hF).1 (scalar F hF t)
        rw [(act F hF).2,Pi.smul_apply,he,ht]
    · intro χ c j r Z W hχ hz
      constructor
      · intro v
        constructor
        · intro hv h hh
          simpa [hχ h hh] using hv h hh
        · intro hv h hh
          rw [hχ h hh,Units.val_one,one_smul,hv h hh]
      · intro v t ht
        rw [mul_smul,← ht,Finset.smul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        by_cases h : Z m = 0
        · simp [h]
        rw [hz m h,zpow_mul,zpow_natCast,smul_comm]
