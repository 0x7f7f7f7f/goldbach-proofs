import Mathlib

set_option maxHeartbeats 8000000 in
theorem Conjectures.EdgePublic.HcWallsOpenCompactSubgroupAndGenerators : (by
  classical
  exact (∀ (G X V D A Z R : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MulAction G X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [Group D] [TopologicalSpace D] [DiscreteTopology D] [Fintype A] [Fintype Z]
      (N S B : Subgroup G) (ν : G →* D) (p : V → X) (f : G → V →ᵃ[ℝ] V)
      (α : A → V →ₗ[ℝ] ℝ) (C K : Set V) (ch : Set (Set V)) (wall : Set V → Set G)
      (layers : Set G) (U : R → Subgroup G),
    let H := {g ∈ N | ∀ x, f g x=x}
    let I := B ⊓ ν.ker
    let keep := {g ∈ N | f g '' C=C}
    let UC := Subgroup.closure layers
    let W := Subgroup.closure (wall C)
    let step := fun E F : Set V => ∃ n ∈ wall E, F=f n '' E
    let small := fun x => {g : G | g • p x=p x}
    Function.Injective p → Continuous ν → S ≤ N →
    (∀ g ∈ N, ∀ x, g • p x=p (f g x)) →
    (∀ x, (∀ a, α a x=0) → x=0) →
    (∀ g ∈ N, ∃ σ : A → A, ∀ a x, α a ((f g).linear x)=α (σ a) x) →
    C ∈ ch → (interior C).Nonempty → IsClosed C →
    (∀ a, ∃ b : ℝ, ∀ x ∈ C, |α a x| ≤ b) →
    (∀ g ∈ N, ∀ E ∈ ch, f g '' E ∈ ch) →
    (∀ E ∈ ch, Relation.ReflTransGen step C E) →
    (∀ E ∈ ch, wall E ⊆ (N:Set G) ∧ ∀ n ∈ wall E, f n '' E ∈ ch) →
    (wall C).Finite →
    (∀ g ∈ N, ∀ n ∈ wall (f g '' C), ∃ u ∈ wall C, f n=f (g*u*g⁻¹)) →
    (∀ s ∈ S, ∀ x, f s x=x+f s 0) →
    IsCompact K → (∀ x, ∃ s ∈ S, f s x ∈ K) →
    (∀ L : Set V, IsCompact L → {E ∈ ch | (E ∩ L).Nonempty}.Finite) →
    (∀ g, g ∈ B ↔ ∀ x ∈ C, g ∈ small x) →
    (∀ g ∈ B, ∃ n ∈ N, n ∈ B ∧ ∃ u ∈ UC, g=n*u) →
    layers ⊆ (I:Set G) →
    (∃ L : Finset V, (∀ x ∈ L, IsOpen (small x)) ∧
      ∀ g, g ∈ B ↔ ∀ x ∈ L, g ∈ small x) →
    (∃ Y : Finset G, (↑Y:Set G) ⊆ H ∩ (S:Set G) ∧
      (∀ y ∈ Y, ∀ n ∈ N, y*n=n*y) ∧
      ∃ T : Finset G, (↑T:Set G) ⊆ H ∧
      ∀ h ∈ H, ∃ t ∈ T, ∃ y ∈ Subgroup.closure (↑Y:Set G), ν h=ν (y*t)) →
    (∀ a, ∀ u ∈ U a, ∃ s ∈ S, s*u*s⁻¹ ∈ I) →
    Subgroup.closure ((N:Set G) ∪ {u | ∃ a, u ∈ U a})=⊤ →
    ∀ (d : Z → ℕ) (val : G → ∀ z, Fin (d z) → ℝ) (det : G → Z → ℝ)
      (adj : G → ℝ) (low : G → ℝ),
    (∀ g z, ∑ i, val g z i=det g z) →
    (∀ g z i j, adj g ≤ val g z i-val g z j) →
    (∀ g b, 0 ≤ b → (∀ z i, |val g z i| ≤ b) → -b ≤ low g ∧ -b ≤ low g⁻¹) →
    (∀ b, ∃ L : Set G, IsCompact L ∧ ∀ g, b ≤ low g → b ≤ low g⁻¹ → g ∈ L) →
    (∃ b, ∀ g ∈ I, b ≤ adj g) →
    (∃ b, ∀ g ∈ ν.ker, ∀ z, |det g z| ≤ b) →
    IsCompact C ∧ (∀ E ∈ ch, ∃ n ∈ W, f n '' C=E) ∧
    (∀ E ∈ ch, ∀ m ∈ wall E, ∃ n ∈ W, f n=f m) ∧
    Set.Finite ((fun n => (f n).linear) '' (N:Set G)) ∧
    (∃ F : Finset G, (↑F:Set G) ⊆ N ∧
      ∀ n ∈ N, ∃ s ∈ S, ∃ u ∈ F, f n=f (s*u)) ∧
    (∀ g, g ∈ B ↔ ∃ h ∈ H, ∃ u ∈ UC, g=h*u) ∧
    (∀ g, (g ∈ N ∧ g ∈ B) ↔ g ∈ H) ∧
    (∀ g, g ∈ I ↔ ∃ h ∈ H, ν h=1 ∧ ∃ u ∈ UC, g=h*u) ∧
    (∀ n ∈ keep, ∀ g, g ∈ I ↔ n*g*n⁻¹ ∈ I) ∧
    IsOpen (B:Set G) ∧ IsOpen (I:Set G) ∧
    (∃ b, 0 ≤ b ∧ ∀ g ∈ I, (∀ z i, |val g z i| ≤ b) ∧
      -b ≤ low g ∧ -b ≤ low g⁻¹) ∧ IsCompact (I:Set G) ∧
    (∃ F : Finset G, (↑F:Set G) ⊆ N ∧
      ∀ n ∈ N, ∃ s ∈ S, ∃ t ∈ F, ∃ u ∈ I ⊓ N, n=s*t*u) ∧
    ∃ Y : Finset G, (↑Y:Set G) ⊆ keep ∧
      keep ⊆ (Subgroup.closure ((↑Y:Set G) ∪ (↑(I ⊓ N):Set G)):Set G) ∧
      Subgroup.closure (wall C ∪ (↑Y:Set G) ∪ (↑(I ⊓ N):Set G))=N ∧
      Subgroup.closure (wall C ∪ (↑Y:Set G) ∪ (I:Set G))=⊤)) := by
  classical
  intro G X V D A Z R _ _ _ _ _ _ _ _ _ _ _ _ N S B ν p f α C K ch wall layers U
    H I keep UC W step small hp hν hS act sep perm hc hi closed bd stable path walls _ transport trans compactK cover localfin fixB splitB lay opens center roots gen
    d val det adj low sums diff bounds exhaust hadj hdet
  have mul {g h} (hg : g ∈ N) (hh : h ∈ N) (x : V) :
      f (g*h) x = f g (f h x) := by
    apply hp
    rw [← act _ (N.mul_mem hg hh), mul_smul, act _ hh, act _ hg]
  have one (x : V) : f 1 x = x := hp (by rw [← act _ N.one_mem, one_smul])
  have cancel {g} (hg : g ∈ N) (x : V) : f g⁻¹ (f g x) = x := by
    rw [← mul (N.inv_mem hg) hg, inv_mul_cancel, one]
  have img {g h} (hg : g ∈ N) (hh : h ∈ N) (E : Set V) :
      f (g*h) '' E = f g '' (f h '' E) := by
    rw [Set.image_image]
    exact congrArg (fun k : V → V => k '' E) (funext (mul hg hh))
  have inj (x y : V) (e : ∀ a, α a x = α a y) : x = y :=
    sub_eq_zero.mp (sep _ fun a => by rw [map_sub, e a, sub_self])
  have comp : IsCompact C := by
    choose b hb using bd
    let l := LinearMap.pi α
    have emb := LinearMap.isClosedEmbedding_of_injective (f := l)
      (LinearMap.ker_eq_bot.mpr (fun x y e => inj x y fun a => congrFun e a))
    apply (emb.isCompact_preimage (isCompact_Icc (a := -b) (b := b))).of_isClosed_subset closed
    intro x hx
    exact ⟨fun a => (abs_le.mp (hb a x hx)).1, fun a => (abs_le.mp (hb a x hx)).2⟩
  have wn : W ≤ N := (Subgroup.closure_le N).mpr (walls C hc).1
  have lift {g} (hg : g ∈ W) {m} (hm : m ∈ wall (f g '' C)) :
      ∃ n ∈ W, f n = f m := by
    obtain ⟨u,hu,e⟩ := transport g (wn hg) m hm
    exact ⟨_, W.mul_mem (W.mul_mem hg (Subgroup.subset_closure hu)) (W.inv_mem hg), e.symm⟩
  have reach (E) (h : Relation.ReflTransGen step C E) : ∃ n ∈ W, f n '' C = E := by
    induction h with
    | refl => exact ⟨1,W.one_mem, by rw [show ⇑(f 1) = id from funext one, Set.image_id]⟩
    | tail _ edge ih =>
      obtain ⟨g,hg,rfl⟩ := ih
      obtain ⟨m,hm,rfl⟩ := edge
      obtain ⟨n,hn,e⟩ := lift hg hm
      exact ⟨_,W.mul_mem hn hg,by rw [img (wn hn) (wn hg), e]⟩
  have chambers (E) (he : E ∈ ch) := reach E (path E he)
  have wallrep (E) (he : E ∈ ch) (m) (hm : m ∈ wall E) : ∃ n ∈ W, f n = f m := by
    obtain ⟨g,hg,rfl⟩ := chambers E he
    exact lift hg hm
  have lin : Set.Finite ((fun n => (f n).linear) '' (N:Set G)) := by
    let P := fun (l : V →ₗ[ℝ] V) (σ : A → A) => ∀ a x, α a (l x) = α (σ a) x
    have ex : ∀ l ∈ ((fun n => (f n).linear) '' (N:Set G)), ∃ σ, P l σ := by
      rintro _ ⟨g,hg,rfl⟩
      exact perm _ hg
    let instAA : Nonempty (A → A) := ⟨id⟩
    choose! code spec using ex
    apply Set.Finite.of_injOn (f := code) (Set.mapsTo_univ _ _) _ (Set.finite_univ)
    intro l hl k hk e
    apply LinearMap.ext
    intro x
    exact inj _ _ fun a => by rw [spec l hl a x, spec k hk a x, e]
  have same {g h : G} (e : (f g).linear = (f h).linear)
      (eq : f g '' C = f h '' C) : f g = f h := by
    have delta (x : V) : f g x - f h x = f g 0 - f h 0 := by
      have aux (u : G) : f u x = (f u).linear x + f u 0 := by
        simpa using (f u).map_vadd (0 : V) x
      rw [aux g, aux h, e, add_sub_add_left_eq_sub]
    have leq (u v : G) (eq' : f u '' C = f v '' C)
        (de : ∀ x, f u x - f v x = f u 0 - f v 0) (a : A) :
        α a (f u 0) ≤ α a (f v 0) := by
      have cont : Continuous (fun x => α a (f v x)) :=
        (α a).continuous_of_finiteDimensional.comp (f v).continuous_of_finiteDimensional
      obtain ⟨x,hx,mx⟩ := comp.exists_isMaxOn (hi.mono interior_subset) cont.continuousOn
      obtain ⟨y,hy,ey⟩ : f u x ∈ f v '' C := eq' ▸ Set.mem_image_of_mem _ hx
      have h : α a (f v y) ≤ α a (f v x) := mx hy
      rw [ey, ← sub_nonpos, ← map_sub, de, map_sub] at h
      exact sub_nonpos.mp h
    have z := inj (f g 0) (f h 0) fun a => le_antisymm (leq g h eq delta a)
      (leq h g eq.symm (fun x => by rw [← neg_sub, delta, neg_sub]) a)
    apply AffineMap.ext
    intro x
    exact sub_eq_zero.mp (by rw [delta, z, sub_self])
  have reps (D' : Set G) (hn : D' ⊆ (N:Set G)) (L : Set (Set V)) (hl : L.Finite)
      (hm : ∀ g ∈ D', f g '' C ∈ L) :
      ∃ F : Finset G, (↑F:Set G) ⊆ D' ∧ ∀ g ∈ D', ∃ u ∈ F, f g = f u := by
    have fin : (f '' D').Finite := by
      apply Set.Finite.of_injOn (f := fun l : V →ᵃ[ℝ] V => (l.linear,l '' C)) _ _ (lin.prod hl)
      · rintro _ ⟨g,hg,rfl⟩
        exact ⟨⟨g,hn hg,rfl⟩,hm g hg⟩
      · rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩ e
        exact same (congrArg Prod.fst e) (congrArg Prod.snd e)
    have ex : ∀ l ∈ f '' D', ∃ u ∈ D', f u = l := fun _ h => h
    choose! r hr er using ex
    obtain ⟨F,e⟩ := (fin.image r).exists_finset_coe
    refine ⟨F, ?_, fun g hg => ⟨r (f g), ?_, (er _ ⟨g,hg,rfl⟩).symm⟩⟩
    · rw [e]
      rintro _ ⟨l,hl',rfl⟩
      exact hr _ hl'
    · change r (f g) ∈ (↑F:Set G)
      rw [e]
      exact ⟨_,⟨g,hg,rfl⟩,rfl⟩
  obtain ⟨x,hx⟩ := hi.mono interior_subset
  obtain ⟨F,hF,rF⟩ := reps {g ∈ N | f g x ∈ K} (fun _ h => h.1) _
    (localfin K compactK) (fun g h => ⟨stable g h.1 C hc,_,Set.mem_image_of_mem _ hx,h.2⟩)
  have fn : (↑F:Set G) ⊆ N := fun _ h => (hF h).1
  have reduce (n) (hn : n ∈ N) : ∃ s ∈ S, ∃ u ∈ F, f n = f (s*u) := by
    obtain ⟨s,hs,hsx⟩ := cover (f n x)
    obtain ⟨u,hu,e⟩ := rF (s*n) ⟨N.mul_mem (hS hs) hn,by rw [mul (hS hs) hn]; exact hsx⟩
    refine ⟨_, S.inv_mem hs,u,hu,?_⟩
    apply AffineMap.ext
    intro y
    rw [mul (N.inv_mem (hS hs)) (fn hu), ← e, mul (hS hs) hn, cancel (hS hs)]
  have nb (g) : (g ∈ N ∧ g ∈ B) ↔ g ∈ H := by
    constructor
    · rintro ⟨hg,hb⟩
      have e : f g = f 1 := by
        apply AffineMap.ext_on (isOpen_interior.affineSpan_eq_top hi)
        intro y hy
        rw [one]
        exact hp ((act _ hg y).symm.trans ((fixB g).mp hb y (interior_subset hy)))
      exact ⟨hg,fun y => by rw [e,one]⟩
    · exact fun h => ⟨h.1,(fixB g).mpr fun y _ => (act _ h.1 y).trans (congrArg p (h.2 y))⟩
  have ui : UC ≤ I := (Subgroup.closure_le I).mpr lay
  have dec (g) : g ∈ B ↔ ∃ h ∈ H, ∃ u ∈ UC, g=h*u := by
    constructor
    · intro h
      obtain ⟨n,hn,hb,u,hu,e⟩ := splitB g h
      exact ⟨n,(nb n).mp ⟨hn,hb⟩,u,hu,e⟩
    · rintro ⟨h,hh,u,hu,rfl⟩
      exact B.mul_mem ((nb h).mpr hh).2 (ui hu).1
  have idec (g) : g ∈ I ↔ ∃ h ∈ H, ν h=1 ∧ ∃ u ∈ UC, g=h*u := by
    constructor
    · intro hg
      obtain ⟨h,hh,u,hu,rfl⟩ := (dec g).mp hg.1
      have e : ν (h*u) = 1 := hg.2
      rw [map_mul, show ν u = 1 from (ui hu).2, mul_one] at e
      exact ⟨h,hh,e,u,hu,rfl⟩
    · rintro ⟨h,hh,e,u,hu,rfl⟩
      exact I.mul_mem ⟨((nb h).mpr hh).2,e⟩ (ui hu)
  have conj (n) (hn : n ∈ keep) (g : G) : g ∈ I ↔ n*g*n⁻¹ ∈ I := by
    have atx (y : V) : g ∈ small y ↔ n*g*n⁻¹ ∈ small (f n y) := by
      change g • p y = p y ↔ (n*g*n⁻¹) • p (f n y) = p (f n y)
      rw [← act _ hn.1, mul_smul, inv_smul_smul, mul_smul]
      exact (MulAction.injective n).eq_iff.symm
    have bk : g ∈ B ↔ n*g*n⁻¹ ∈ B := by
      rw [fixB,fixB]
      constructor
      · intro h y hy
        obtain ⟨z,hz,rfl⟩ : y ∈ f n '' C := hn.2.symm ▸ hy
        exact (atx z).mp (h z hz)
      · intro h y hy
        exact (atx y).mpr (h _ (hn.2 ▸ Set.mem_image_of_mem _ hy))
    change (g ∈ B ∧ ν g = 1) ↔ n*g*n⁻¹ ∈ B ∧ ν (n*g*n⁻¹) = 1
    rw [bk,map_mul,map_mul,map_inv,mul_inv_eq_one, mul_eq_left]
  obtain ⟨L,ho,hl⟩ := opens
  have ob : IsOpen (B:Set G) := by
    rw [show (B:Set G) = ⋂ y ∈ L, small y by ext g; simpa using hl g]
    exact isOpen_biInter_finset ho
  have oi : IsOpen (I:Set G) :=
    ob.inter (hν.isOpen_preimage {1} (isOpen_discrete _))
  obtain ⟨a,ha⟩ := hadj
  obtain ⟨b,hb⟩ := hdet
  let c := |b| + |a|
  have pos : 0 ≤ c := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have vb (g) (hg : g ∈ I) (z) (i : Fin (d z)) : |val g z i| ≤ c := by
    have h := abs_le.mp (hb g hg.2 z)
    rw [← sums] at h
    have aa := neg_le_abs a
    have bb := le_abs_self b
    have ba := abs_nonneg b
    have ab := abs_nonneg a
    dsimp [c]
    apply abs_le.mpr
    constructor
    · by_contra! bad
      have negs (j) : 0 ≤ -val g z j := by linarith only [bad,ba,aa,ha g hg,diff g z i j]
      have t := Finset.single_le_sum (f := fun j => -val g z j)
        (fun j _ => negs j) (Finset.mem_univ i)
      rw [Finset.sum_neg_distrib] at t
      linarith only [h.1,bad,t,bb,ab]
    · by_contra! bad
      have poss (j) : 0 ≤ val g z j := by linarith only [bad,ba,aa,ha g hg,diff g z j i]
      have t := Finset.single_le_sum (f := val g z) (fun j _ => poss j) (Finset.mem_univ i)
      linarith only [h.2,bad,t,bb,ab]
  have lows (g) (hg : g ∈ I) := bounds g c pos (vb g hg)
  have ci : IsCompact (I:Set G) := by
    obtain ⟨M,hm,sub⟩ := exhaust (-c)
    exact hm.of_isClosed_subset (I.isClosed_of_isOpen oi)
      (fun g hg => sub g (lows g hg).1 (lows g hg).2)
  refine ⟨comp,chambers,wallrep,lin,⟨F,fn,reduce⟩,dec,nb,idec,conj,ob,oi,
    ⟨c,pos,fun g hg => ⟨vb g hg,lows g hg⟩⟩,ci,?_⟩
  obtain ⟨Y,hy,comm,T,ht,fac⟩ := center
  let J := I ⊓ N
  have ys : Subgroup.closure (↑Y:Set G) ≤ S :=
    (Subgroup.closure_le S).mpr fun _ h => (hy h).2
  have yb : Subgroup.closure (↑Y:Set G) ≤ B :=
    (Subgroup.closure_le B).mpr fun _ h => ((nb _).mpr (hy h).1).2
  have yc : Subgroup.closure (↑Y:Set G) ≤ Subgroup.centralizer (N:Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro y h n hn
    exact (comm y h n hn).symm
  have residual {n m} (hn : n ∈ N) (hm : m ∈ N) (e : f n = f m) :
      ∃ y ∈ Subgroup.closure (↑Y:Set G), ∃ t ∈ T, ∃ u ∈ J, n = m*(y*t)*u := by
    have hh : m⁻¹*n ∈ H := ⟨N.mul_mem (N.inv_mem hm) hn,fun v => by
      rw [mul (N.inv_mem hm) hn,e,cancel hm]⟩
    obtain ⟨t,hT,y,hY,eq⟩ := fac _ hh
    have tn := (nb t).mpr (ht hT)
    have mn := (nb _).mpr hh
    refine ⟨y,hY,t,hT,(y*t)⁻¹*(m⁻¹*n),⟨⟨?_,?_⟩,?_⟩,?_⟩
    · exact B.mul_mem (B.inv_mem (B.mul_mem (yb hY) tn.2)) mn.2
    · change ν ((y*t)⁻¹*(m⁻¹*n)) = 1
      rw [map_mul,map_inv,eq,inv_mul_cancel]
    · exact N.mul_mem (N.inv_mem (N.mul_mem (hS (ys hY)) tn.1)) mn.1
    · group
  constructor
  · refine ⟨F.image₂ (· * ·) T, ?_, ?_⟩
    · intro g hg
      obtain ⟨u,hu,t,hT,rfl⟩ := Finset.mem_image₂.mp hg
      exact N.mul_mem (fn hu) (ht hT).1
    · intro n hn
      obtain ⟨s,hs,v,hv,e⟩ := reduce n hn
      obtain ⟨y,hY,t,hT,u,hu,hu'⟩ := residual hn (N.mul_mem (hS hs) (fn hv)) e
      have co : v*y = y*v := yc hY v (fn hv)
      refine ⟨_,S.mul_mem hs (ys hY),_,Finset.mem_image₂.mpr ⟨v,hv,t,hT,rfl⟩,u,hu,?_⟩
      rw [hu', ← mul_assoc, mul_assoc s v y, co]
      group
  have kn : keep ⊆ (N:Set G) := fun _ h => h.1
  obtain ⟨P,hp',rp⟩ := reps keep kn {C} (Set.finite_singleton C) (fun _ h => h.2)
  let Q := Y ∪ T ∪ P
  have hk : H ⊆ keep := by
    intro g hg
    exact ⟨hg.1,by rw [show ⇑(f g) = id from funext hg.2,Set.image_id]⟩
  have qk : (↑Q:Set G) ⊆ keep := by
    simp only [Q,Finset.coe_union]
    exact Set.union_subset (Set.union_subset (fun _ h => hk (hy h).1) (ht.trans hk)) hp'
  have generate (M : Subgroup G) (hq : (↑Q:Set G) ⊆ M) (hj : J ≤ M) :
      keep ⊆ (M:Set G) := by
    intro n hn
    obtain ⟨v,hv,e⟩ := rp n hn
    obtain ⟨y,hY,t,hT,u,hu,eq⟩ := residual hn.1 (hp' hv).1 e
    have ym : Subgroup.closure (↑Y:Set G) ≤ M :=
      (Subgroup.closure_le M).mpr fun g hg => hq (by simp [Q,show g ∈ Y from hg])
    rw [eq]
    exact M.mul_mem (M.mul_mem (hq (by simp [Q,hv]))
      (M.mul_mem (ym hY) (hq (by simp [Q,hT])))) (hj hu)
  have allN (M : Subgroup G) (hw : wall C ⊆ (M:Set G))
      (hq : (↑Q:Set G) ⊆ M) (hj : J ≤ M) : N ≤ M := by
    intro n hn
    obtain ⟨w,hw',e⟩ := chambers _ (stable n hn C hc)
    have k : w⁻¹*n ∈ keep := by
      refine ⟨N.mul_mem (N.inv_mem (wn hw')) hn,?_⟩
      rw [img (N.inv_mem (wn hw')) hn, ← e, ← img (N.inv_mem (wn hw')) (wn hw'),
        inv_mul_cancel,show ⇑(f 1) = id from funext one,Set.image_id]
    have wm : W ≤ M := (Subgroup.closure_le M).mpr hw
    simpa using M.mul_mem (wm hw') (generate M hq hj k)
  refine ⟨Q,qk,generate _ (fun _ h => Subgroup.subset_closure (Or.inl h))
    (fun _ h => Subgroup.subset_closure (Or.inr h)),?_,?_⟩
  · apply le_antisymm
    · apply (Subgroup.closure_le N).mpr
      exact Set.union_subset (Set.union_subset (walls C hc).1 (qk.trans kn)) (fun _ h => h.2)
    · exact allN _ (fun _ h => Subgroup.subset_closure (.inl (.inl h)))
        (fun _ h => Subgroup.subset_closure (.inl (.inr h)))
        (fun _ h => Subgroup.subset_closure (.inr h))
  · let M := Subgroup.closure (wall C ∪ (↑Q:Set G) ∪ (I:Set G))
    have im : I ≤ M := fun _ h => Subgroup.subset_closure (.inr h)
    have nm : N ≤ M := allN M (fun _ h => Subgroup.subset_closure (.inl (.inl h)))
      (fun _ h => Subgroup.subset_closure (.inl (.inr h))) (inf_le_left.trans im)
    apply top_unique
    rw [← gen]
    apply (Subgroup.closure_le M).mpr
    rintro u (hu | ⟨r,hu⟩)
    · exact nm hu
    · obtain ⟨s,hs,e⟩ := roots r u hu
      have sm := nm (hS hs)
      have h := M.mul_mem (M.inv_mem sm) (M.mul_mem (im e) sm)
      simpa [mul_assoc] using h
