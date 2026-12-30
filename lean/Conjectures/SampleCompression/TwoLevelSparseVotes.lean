import Mathlib

-- Our SparseUnionVotes argument, specialized below to the active subclasses.
namespace TwoLevels

theorem pointed_bound (q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    let m := 20 * Nat.clog 2 (q*r+1)
    let N := q*((m+4)*r+r)
    0 < m ∧ 0 < N ∧ N * (N * (m+1) + N + 1) ≤ 2^(m-1) := by
  let t := Nat.clog 2 (q*r+1)
  have ht : 1 ≤ t := Nat.clog_pos (by decide) (by have := Nat.mul_pos hq hr; omega)
  have hqr : q*r ≤ 2^t :=
    (Nat.le_succ _).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  have lin (u : ℕ) (hu : 1 ≤ u) : 20*u+5 ≤ 2^(u+4) := by
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
      rw [show u+1+4 = u+4+1 by omega, pow_succ]
      omega
  intro m N
  have hm : m+5 ≤ 2^(t+4) := lin t ht
  have hn : 0 < N := by unfold N; positivity
  have bound : N ≤ 2^(t+(t+4)) := by
    calc
      N = q*r*(m+5) := by unfold N; ring
      _ ≤ 2^t * 2^(t+4) := Nat.mul_le_mul hqr hm
      _ = _ := (pow_add _ _ _).symm
  have em : m = 20*t := rfl
  refine ⟨by omega, hn, ?_⟩
  calc
    N * (N * (m+1) + N + 1) ≤ N * (N * (m+5)) := by
      apply Nat.mul_le_mul_left
      nlinarith
    _ ≤ 2^(t+(t+4)) * (2^(t+(t+4)) * 2^(t+4)) :=
      Nat.mul_le_mul bound (Nat.mul_le_mul bound hm)
    _ ≤ 2^(m-1) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)



open scoped Classical

theorem pointed_bad {A : Type} [Fintype A] (B : Finset A) (N t : ℕ)
    (hN : 0 < N) (ht : N * t ≤ B.card) (i : Fin N) :
    (Fintype.card {f : A → Fin N // ∀ x ∈ B, f x ≠ i}) * 2 ^ t ≤
      Fintype.card (A → Fin N) := by
  classical
  let enc : {f : A → Fin N // ∀ x ∈ B, f x ≠ i} →
      (↥B → {j : Fin N // j ≠ i}) × (↥(Bᶜ) → Fin N) :=
    fun f => (fun x => ⟨f.val x.val, f.property x.val x.property⟩, fun x => f.val x.val)
  have inj : Function.Injective enc := by
    intro f g e
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ B
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst e) ⟨x,hx⟩)
    · exact congrFun (congrArg Prod.snd e) ⟨x,Finset.mem_compl.mpr hx⟩
  have bound := Fintype.card_le_of_injective enc inj
  have nc : Fintype.card {j : Fin N // j ≠ i} = N - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i)]
    simp
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, nc, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe, Finset.card_compl] at bound
  have step (k : ℕ) : (N + k) * (N-1)^k ≤ N * N^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        _ = ((N + k + 1) * (N-1)) * (N-1)^k := by ring
        _ ≤ ((N + k) * N) * (N-1)^k := by
          apply Nat.mul_le_mul_right
          have he : N - 1 + 1 = N := by omega
          nlinarith
        _ = ((N + k) * (N-1)^k) * N := by ring
        _ ≤ (N * N^k) * N := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  have block : (N-1)^N * 2 ≤ N^N := by
    apply Nat.le_of_mul_le_mul_left _ hN
    convert step N using 1
    ring
  have big : (N-1)^B.card * 2^t ≤ N^B.card := by
    let d := B.card - N*t
    have eq : B.card = N*t + d := (Nat.add_sub_of_le ht).symm
    rw [eq, pow_add, pow_add, pow_mul, pow_mul]
    rw [mul_right_comm, ← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left block t)
      (Nat.pow_le_pow_left (Nat.sub_le N 1) d)
  refine (Nat.mul_le_mul_right _ bound).trans ?_
  rw [mul_right_comm, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ N^B.card * N^(Fintype.card A - B.card) := Nat.mul_le_mul_right _ big
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ B)]

set_option maxHeartbeats 1600000 in

theorem sparse_pointed : (by
  classical
  exact ∀ q r : ℕ, 0 < q → 0 < r →
    let m := 20 * Nat.clog 2 (q*r + 1)
    let N := q * ((m+4)*r + r)
    ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ 2^N →
      ∃ color : Finset Y → Fin N, ∀ D : Finset Y, D.card = m →
        ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color U = i) := by
  classical
  intro q r hq hr m N Y _ hY
  obtain ⟨hm,hN,hnum⟩ := pointed_bound q r hq hr
  let t := N * (m+1) + N + 1
  let I := (↥((Finset.univ : Finset Y).powersetCard m)) × Y × Fin N
  let A := Finset Y → Fin N
  have hi : Fintype.card I < 2^t := by
    dsimp only [I]
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Finset.card_powersetCard,
      Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ (2^N)^m * (2^N * 2^N) := Nat.mul_le_mul
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hY _))
        (Nat.mul_le_mul hY (Nat.lt_pow_self (by decide : 1 < 2)).le)
      _ = 2^(N*m+(N+N)) := by rw [pow_add _ (N*m), pow_mul _ N m, pow_add _ N N]
      _ < 2^t := pow_lt_pow_right₀ (by decide) (by dsimp only [t]; rw [Nat.mul_add,mul_one]; omega)
  let B (a : I) := ((a.1.val.erase a.2.1).powerset).image (insert a.2.1)
  have hb (a : I) : N*t ≤ (B a).card := by
    apply le_trans hnum
    have hs := (Finset.mem_powersetCard.mp a.1.property).2
    dsimp only [B]
    rw [Finset.card_image_of_injOn, Finset.card_powerset]
    · apply Nat.pow_le_pow_right (by decide)
      change m - 1 ≤ _
      refine le_trans (le_of_eq (congrArg (fun l : ℕ => l - 1) hs.symm)) ?_
      exact Finset.pred_card_le_card_erase
    · intro s hs' u hu' he
      have sf := Finset.mem_powerset.mp hs'
      have uf := Finset.mem_powerset.mp hu'
      have hn : a.2.1 ∉ s := fun e => Finset.notMem_erase _ _ (sf e)
      have hn' : a.2.1 ∉ u := fun e => Finset.notMem_erase _ _ (uf e)
      simpa only [Finset.erase_insert hn,Finset.erase_insert hn'] using
        congrArg (fun z : Finset Y => z.erase a.2.1) he
  let bad (a : I) : Finset A := Finset.univ.filter (fun f => ∀ x ∈ B a, f x ≠ a.2.2)
  have count (a : I) : (bad a).card * 2^t ≤ Fintype.card A := by
    have h := pointed_bad (B a) N t hN (hb a) a.2.2
    rw [Fintype.card_subtype] at h
    simpa only [A, bad, Fintype.card_fun] using h
  let P := Finset.univ.biUnion bad
  have hp : 0 < Fintype.card A := by
    let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    exact Fintype.card_pos
  have hlt : P.card < Fintype.card A := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    calc
      P.card * 2^t ≤ (∑ a : I, (bad a).card) * 2^t :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ a : I, (bad a).card * 2^t := Finset.sum_mul ..
      _ ≤ ∑ _a : I, Fintype.card A := Finset.sum_le_sum (fun a _ => count a)
      _ = Fintype.card I * Fintype.card A := by simp
      _ < 2^t * Fintype.card A := Nat.mul_lt_mul_of_pos_right hi hp
      _ = _ := Nat.mul_comm _ _
  obtain ⟨f,hf⟩ : ∃ f : A, f ∉ P := by
    by_contra! hh
    have hfull : P = Finset.univ := Finset.eq_univ_of_forall hh
    rw [hfull,Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  refine ⟨f,?_⟩
  intro D hd p hp' i
  by_contra hn
  let a : I := (⟨D,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hd⟩⟩,p,i)
  apply hf
  refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro x hx he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  exact hn ⟨insert p u,Finset.insert_subset hp' ((Finset.mem_powerset.mp hu).trans
    (Finset.erase_subset _ _)), Finset.mem_insert_self _ _, he⟩

open scoped Classical

theorem sparse_count {P R : Type} (ok : R → P → Prop) (H : Finset R) (m r : ℕ)
    (hs : ∀ p, (H.filter fun f => ok f p).card ≤ r ∨
      (H.filter fun f => ¬ ok f p).card ≤ r) :
    ∃ A ⊆ H, A.card ≤ (m+4)*r ∧ (A = H ∨ ∀ K : Finset P, K.card ≤ m →
      (∀ p ∈ K, r < (H.filter fun f => ok f p).card) →
      4*r ≤ (A.filter fun f => ∀ p ∈ K, ok f p).card) := by
  classical
  by_cases h : H.card ≤ (m+4)*r
  · exact ⟨H,Finset.Subset.refl _,h,Or.inl rfl⟩
  obtain ⟨A,hAH,hA⟩ := Finset.exists_subset_card_eq (le_of_not_ge h)
  refine ⟨A,hAH,hA.le,Or.inr ?_⟩
  intro K hK hok
  let bad (p : P) := H.filter fun f => ¬ ok f p
  have hb : (K.biUnion bad).card ≤ m*r := by
    calc
      _ ≤ ∑ p ∈ K, (bad p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ K, r := Finset.sum_le_sum fun p hp =>
        (hs p).resolve_left (not_le.mpr (hok p hp))
      _ = K.card * r := by simp
      _ ≤ m*r := Nat.mul_le_mul_right _ hK
  have sub : A \ K.biUnion bad ⊆ A.filter (fun f => ∀ p ∈ K, ok f p) := by
    intro f hf
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hf
    refine Finset.mem_filter.mpr ⟨ha,?_⟩
    intro p hp
    by_contra he
    exact hn (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hAH ha,he⟩⟩)
  apply le_trans _ (Finset.card_le_card sub)
  apply le_trans _ (Finset.le_card_sdiff _ _)
  rw [hA,Nat.add_mul]
  omega

open scoped Classical

theorem sparse_core {P Y : Type} [DecidableEq Y] (d : P → Y) :
    ∃ C : Finset P → Finset P, ∀ S, C S ⊆ S ∧ Set.InjOn d (C S : Set P) ∧
      (C S).image d = S.image d ∧ ∀ U, C S ⊆ U → U ⊆ S → C U = C S := by
  classical
  let : LinearOrder P := linearOrderOfSTO WellOrderingRel
  let C : Finset P → Finset P := fun S =>
    S.filter (fun x => ∀ y ∈ S, d y = d x → x ≤ y)
  have sub (S : Finset P) : C S ⊆ S := Finset.filter_subset _ _
  have inj (S : Finset P) : Set.InjOn d (C S : Set P) := by
    intro x hx y hy e
    obtain ⟨hx, mx⟩ := Finset.mem_filter.mp (show x ∈ C S from hx)
    obtain ⟨hy, my⟩ := Finset.mem_filter.mp (show y ∈ C S from hy)
    exact le_antisymm (mx y hy e.symm) (my x hx e)
  refine ⟨C, fun S => ?_⟩
  have rep (x : P) (hx : x ∈ S) : ∃ y ∈ C S, d y = d x := by
    let F := S.filter (fun y => d y = d x)
    have ne : F.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨y,hy,my⟩ := Finset.exists_min_image F id ne
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hy
    exact ⟨y, Finset.mem_filter.mpr ⟨hs,fun z hz e =>
      my z (Finset.mem_filter.mpr ⟨hz,e.trans he⟩)⟩,he⟩
  refine ⟨sub S, inj S, Finset.Subset.antisymm (Finset.image_mono d (sub S)) ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr (rep x hx)
  · intro U hu hs
    have inc : C S ⊆ C U := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hu hx,fun y hy => (Finset.mem_filter.mp hx).2 y (hs hy)⟩
    refine Finset.Subset.antisymm ?_ inc
    intro x hx
    obtain ⟨y,hy,e⟩ := rep x (hs (sub U hx))
    exact (inj U (inc hy) hx e) ▸ hy

open scoped Classical

theorem sparse_small {P R : Type} [Nonempty R] (ok : R → P → Prop) (B : Finset R)
    (m N : ℕ) (hm : 0 < m) (hB : B.card ≤ N)
    (coloring : ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ 2^N →
      ∃ color : Finset Y → Fin N, ∀ D : Finset Y, D.card = m → ∀ p ∈ D,
        ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color U = i) :
    ∃ F : Finset P → R, ∀ S : Finset P, S.Nonempty →
      (∃ f ∈ B, ∀ p ∈ S, ok f p) →
      ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ m ∧ F U ∈ B ∧ ∀ p ∈ S, ok (F U) p := by
  let d (p : P) : Finset ↥B := Finset.univ.filter (fun f => ok f.val p)
  have card : Fintype.card (Finset ↥B) ≤ 2^N := by
    rw [Fintype.card_finset, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hB
  obtain ⟨color, hc⟩ := coloring (Finset ↥B) card
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥B ≤ Fintype.card (Fin N) by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hB)
  let good (U : Finset P) (f : ↥B) := ∀ p ∈ U, ok f.val p
  have pick (U : Finset P) : ∃ r : R,
      ((∃ f, good U f) → r ∈ B ∧ ∀ p ∈ U, ok r p) ∧
      ∀ f, good U f → color (U.image d) = code f → r = f.val := by
    by_cases h : ∃ f, good U f ∧ color (U.image d) = code f
    · obtain ⟨f, hf, he⟩ := h
      exact ⟨f.val, fun _ => ⟨f.property, hf⟩,
        fun g _ hg => congrArg Subtype.val (code.injective (he.symm.trans hg))⟩
    by_cases h' : ∃ f, good U f
    · obtain ⟨f, hf⟩ := h'
      exact ⟨f.val, fun _ => ⟨f.property, hf⟩, fun g hg he => (h ⟨g, hg, he⟩).elim⟩
    exact ⟨Classical.arbitrary R, fun e => (h' e).elim, fun g hg _ => (h' ⟨g, hg⟩).elim⟩
  choose F fallback decoded using pick
  refine ⟨F, ?_⟩
  rintro S hs ⟨r, hr, fit⟩
  let f : ↥B := ⟨r, hr⟩
  have hf (U : Finset P) (hU : U ⊆ S) : good U f := fun p hp => fit p (hU hp)
  have pre (D : Finset (Finset ↥B)) (sub : D ⊆ S.image d) (ne : D.Nonempty) :
      ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ D.card ∧ U.image d = D := by
    have preim : ∀ y ∈ D, ∃ p ∈ S, d p = y :=
      fun y hy => Finset.mem_image.mp (sub hy)
    let _ : Nonempty P := ⟨hs.choose⟩
    choose! rep mem eq using preim
    refine ⟨D.image rep, ?_, ne.image rep, Finset.card_image_le, ?_⟩
    · intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      exact mem y hy
    · ext y
      constructor
      · intro hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
        rwa [eq z hz]
      · intro hy
        exact Finset.mem_image.mpr ⟨rep y, Finset.mem_image_of_mem rep hy, eq y hy⟩
  by_cases enough : m ≤ (S.image d).card
  · obtain ⟨D, ds, size⟩ := Finset.exists_subset_card_eq enough
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    obtain ⟨E, ed, ye, col⟩ := hc D size y hy (code f)
    obtain ⟨U, us, un, bound, eq⟩ := pre E (ed.trans ds) ⟨y, ye⟩
    refine ⟨U, us, un, bound.trans ((Finset.card_le_card ed).trans size.le), ?_⟩
    rw [decoded U f (hf U us) (eq ▸ col)]
    exact ⟨hr, fit⟩
  · obtain ⟨U, us, un, bound, eq⟩ := pre (S.image d) (Finset.Subset.refl _) (hs.image d)
    obtain ⟨hB', ok'⟩ := fallback U ⟨f, hf U us⟩
    refine ⟨U, us, un, bound.trans (le_of_not_ge enough), hB', ?_⟩
    intro p hp
    have mem : d p ∈ U.image d := by rw [eq]; exact Finset.mem_image_of_mem d hp
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp mem
    have own : (⟨F U, hB'⟩ : ↥B) ∈ d x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok' x hx⟩
    rw [ex] at own
    exact (Finset.mem_filter.mp own).2

open scoped Classical

theorem sparse_votes {P R : Type} (ok : R → P → Prop) (L : Finset P → R)
    (S K : Finset P) (T : Finset R) (ht : T.Nonempty)
    (ha : ∀ f ∈ T, ∃ U ⊆ K, L U = f)
    (hc : ∀ p ∈ S, 4 * (T.filter fun f => ¬ ok f p).card ≤ T.card) :
    ∃ w : Finset P → ℝ,
      ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if ok (L U) p then w U else 0 := by
  choose! F hFK hFL using ha
  let w := fun U : Finset P => ∑ f ∈ T, if F f = U then (T.card : ℝ)⁻¹ else 0
  have pos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ht
  have mass (D : Finset (Finset P)) :
      ∑ U ∈ D, w U = ((T.filter fun f => F f ∈ D).card : ℝ) / T.card := by
    unfold w
    rw [Finset.sum_comm, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun f _ =>
      Finset.sum_ite_eq D (F f) (fun _ => (T.card : ℝ)⁻¹)
  refine ⟨w, ⟨fun U _ => Finset.sum_nonneg (fun f _ => ?_), ?_⟩, ?_⟩
  · split <;> positivity
  · have he : (T.filter fun f => F f ∈ K.powerset) = T :=
      Finset.filter_true_of_mem (fun f hf => Finset.mem_powerset.mpr (hFK f hf))
    rw [mass, he, div_self pos.ne']
  · intro p hp
    rw [← Finset.sum_filter, mass]
    have he : (T.filter fun f => F f ∈ K.powerset.filter fun U => ok (L U) p) =
        T.filter fun f => ok f p := by
      apply Finset.filter_congr
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_powerset, hFK f hf, hFL f hf, true_and]
    rw [he, le_div_iff₀ pos]
    have hb := hc p hp
    have hs := Finset.card_filter_add_card_filter_not (s := T) (fun f => ok f p)
    have hnat : 3 * T.card ≤ 4 * (T.filter fun f => ok f p).card := by omega
    have hreal : (3 : ℝ) * T.card ≤ 4 * ((T.filter fun f => ok f p).card : ℝ) := by
      exact_mod_cast hnat
    linarith

open scoped Classical

theorem sparse_transfer {P R : Type} (ok : R → P → Prop) (A : Finset R) (m N : ℕ)
    (hA : A.card ≤ N)
    (coloring : ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ 2^N →
      ∃ color : Finset Y → Fin N, ∀ D : Finset Y, D.card = m →
        ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color U = i) :
    let d := fun p => A.filter (fun f => ok f p)
    ∃ color : Finset (Finset R) → Fin N,
      ∀ D : Finset P, Set.InjOn d (D : Set P) → D.card = m →
        ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color (U.image d) = i := by
  classical
  intro d
  let g : Finset R → ↥A.powerset := fun S =>
    if h : S ∈ A.powerset then ⟨S,h⟩
    else ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let q : P → ↥A.powerset := g ∘ d
  have eq (x : P) : (q x).val = d x := by
    have h : d x ∈ A.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    simp only [q, Function.comp_apply, g, dite_eq_left h]
  have size : Fintype.card (↥A.powerset) ≤ 2^N := by
    rw [Fintype.card_coe, Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) hA
  obtain ⟨color,hc⟩ := coloring (↥A.powerset) size
  refine ⟨fun E => color (E.image g), ?_⟩
  intro D hinj hD p hp i
  have inj : Set.InjOn q (D : Set P) := by
    intro x hx y hy ex
    exact hinj hx hy ((eq x).symm.trans ((congrArg Subtype.val ex).trans (eq y)))
  have card : (D.image q).card = m := (Finset.card_image_of_injOn inj).trans hD
  obtain ⟨T, ts, pt, ct⟩ := hc _ card (q p) (Finset.mem_image_of_mem q hp) i
  let U := D.filter (fun x => q x ∈ T)
  refine ⟨U, Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨hp,pt⟩, ?_⟩
  have img : U.image q = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (ts hy)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  change color ((U.image d).image g) = i
  rw [Finset.image_image]
  exact (congrArg color img).trans ct

open scoped Classical

private theorem sparse_point {P R : Type} (d : P → Finset R) (S : Finset P) (p : P)
    (hp : p ∈ S) (m : ℕ) (hm : 0 < m) (hl : m ≤ (S.image d).card) :
    ∃ K ⊆ S, p ∈ K ∧ K.card = m ∧ Set.InjOn d (K : Set P) := by
  classical
  have hsub : {d p} ⊆ S.image d := Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem d hp)
  obtain ⟨E,hpE,hE,hc⟩ := Finset.exists_subsuperset_card_eq hsub
    (by rw [Finset.card_singleton]; exact hm) hl
  let _ : Nonempty P := ⟨p⟩
  have rep : ∀ e ∈ E, ∃ x ∈ S, d x = e ∧ (e = d p → x = p) := by
    intro e he
    by_cases h : e = d p
    · exact ⟨p,hp,h.symm,fun _ => rfl⟩
    obtain ⟨x,hx,hd⟩ := Finset.mem_image.mp (hE he)
    exact ⟨x,hx,hd,fun eq => (h eq).elim⟩
  choose! g hg hd heq using rep
  have him : (E.image g).image d = E := by
    rw [Finset.image_image]
    exact (Finset.image_congr (show ∀ x ∈ E, (d ∘ g) x = id x from hd)).trans Finset.image_id
  have hcard : (E.image g).card = E.card :=
    le_antisymm Finset.card_image_le ((congrArg Finset.card him).symm.le.trans (Finset.card_image_le (s := E.image g) (f := d)))
  have hdE := Finset.singleton_subset_iff.mp hpE
  refine ⟨E.image g,?_,Finset.mem_image.mpr ⟨d p,hdE,heq _ hdE rfl⟩,hcard.trans hc,
    Finset.injOn_of_card_image_eq ((congrArg Finset.card him).trans hcard.symm)⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact hg y hy

set_option maxHeartbeats 1500000 in
theorem sparse_big {P R : Type} [Finite P] [Nonempty R] (ok : R → P → Prop)
    (q r m N : ℕ) (hr : 0 < r) (hm : 0 < m) (H A : Fin q → Finset R)
    (d : P → Finset R)
    (hA : ∀ i, A i ⊆ H i ∧ (A i = H i ∨ ∀ K : Finset P, K.card ≤ m →
      (∀ p ∈ K, r < ((H i).filter fun f => ok f p).card) →
      4*r ≤ ((A i).filter fun f => ∀ p ∈ K, ok f p).card))
    (hs : ∀ i p, ((H i).filter fun f => ok f p).card ≤ r ∨
      ((H i).filter fun f => ¬ ok f p).card ≤ r)
    (hsize : (Finset.univ.biUnion A).card + q*r ≤ N)
    (color : Finset (Finset R) → Fin N)
    (hc : ∀ D : Finset P, Set.InjOn d (D : Set P) → D.card = m →
      ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color (U.image d) = i) :
    ∃ F : Finset P → R, ∀ S : Finset P, (∃ i, ∃ f ∈ H i, ∀ p ∈ S, ok f p) →
      m ≤ (S.image d).card → ∃ K ⊆ S, K.card ≤ m ∧ Set.InjOn d (K : Set P) ∧
        ∃ T : Finset R, T.Nonempty ∧
          (∀ f ∈ T, ∃ U ⊆ K, F U = f ∧ (∃ i, f ∈ H i) ∧ ∀ p ∈ U, ok f p) ∧
          ∀ p ∈ S, 4 * (T.filter fun f => ¬ ok f p).card ≤ T.card := by
  classical
  let : LinearOrder P := linearOrderOfSTO WellOrderingRel
  let z : R := Classical.arbitrary R
  have codes (D : Finset R) : ∃ g : Fin r → R, D.card ≤ r → ∀ f ∈ D, ∃ k, g k = f := by
    by_cases h : D.card ≤ r
    · obtain ⟨e⟩ : Nonempty (↥D ↪ Fin r) :=
        Function.Embedding.nonempty_of_card_le (by simpa using h)
      refine ⟨Function.extend e Subtype.val (fun _ => z),fun _ f hf => ?_⟩
      exact ⟨e ⟨f,hf⟩,e.injective.extend_apply _ _ ⟨f,hf⟩⟩
    exact ⟨fun _ => z,fun h' => (h h').elim⟩
  choose code hcode using codes
  let good (i : Fin q) (p : P) := (H i).filter fun f => ok f p
  let rare (i : Fin q) (S : Finset P) := S.filter fun p => (good i p).card ≤ r
  let dec (U : Finset P) (w : Fin q × Fin r) :=
    if h : (rare w.1 U).Nonempty then code (good w.1 ((rare w.1 U).min' h)) w.2 else z
  let Slot := (↥(Finset.univ.biUnion A)) ⊕ (Fin q × Fin r)
  obtain ⟨e⟩ : Nonempty (Slot ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Slot] using hsize)
  let readSlot (U : Finset P) : Slot → R := Sum.elim Subtype.val (dec U)
  let F (U : Finset P) := Function.extend e (readSlot U) (fun _ => z) (color (U.image d))
  have readCode (U : Finset P) (a : Slot) (h : color (U.image d) = e a) :
      F U = readSlot U a := by
    unfold F
    rw [h, e.injective.extend_apply]
  refine ⟨F,?_⟩
  rintro S ⟨i,f,hf,hfit⟩ hl
  have anchor : ∃ p ∈ S, ∀ h : (rare i S).Nonempty, p = (rare i S).min' h := by
    by_cases he : (rare i S).Nonempty
    · exact ⟨_,(Finset.mem_filter.mp ((rare i S).min'_mem he)).1,fun _ => rfl⟩
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (hm.trans_le (hl.trans Finset.card_image_le))
    exact ⟨p,hp,fun h => (he h).elim⟩
  obtain ⟨p,hp,hmin⟩ := anchor
  obtain ⟨K,hK,hpK,hcK,hinj⟩ := sparse_point d S p hp m hm hl
  refine ⟨K,hK,hcK.le,hinj,?_⟩
  have main (g : R) (hg : g ∈ A i) : ∃ U ⊆ K, F U = g := by
    let a : Slot := Sum.inl ⟨g,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩⟩
    obtain ⟨U,hu,_,he⟩ := hc K hinj hcK p hpK (e a)
    exact ⟨U,hu,readCode U a he⟩
  by_cases hsing : ∃ U ⊆ K, F U = f
  · obtain ⟨U,hu,he⟩ := hsing
    refine ⟨{f},Finset.singleton_nonempty _,?_,?_⟩
    · intro g hg
      obtain rfl := Finset.mem_singleton.mp hg
      exact ⟨U,hu,he,⟨i,hf⟩,fun x hx => hfit x (hK (hu hx))⟩
    intro x hx
    simp [Finset.filter_singleton,hfit x hx]
  have no : ¬ (rare i S).Nonempty := by
    intro he
    have hp' : p ∈ rare i S := (hmin he).symm ▸ (rare i S).min'_mem he
    have hp'' := (Finset.mem_filter.mp hp').2
    obtain ⟨k,hk⟩ := hcode (good i p) hp'' f (Finset.mem_filter.mpr ⟨hf,hfit p hp⟩)
    let a : Slot := Sum.inr (i,k)
    obtain ⟨U,hu,hpu,hcol⟩ := hc K hinj hcK p hpK (e a)
    have hpu' : p ∈ rare i U := Finset.mem_filter.mpr ⟨hpu,hp''⟩
    have hne : (rare i U).Nonempty := ⟨p,hpu'⟩
    have hin : rare i U ⊆ rare i S := Finset.filter_subset_filter _ (Finset.Subset.trans hu hK)
    have hmu : (rare i U).min' hne = p := by
      refine le_antisymm (Finset.min'_le _ _ hpu') ?_
      exact (hmin he).le.trans (Finset.min'_le _ _ (hin (Finset.min'_mem _ hne)))
    apply hsing
    refine ⟨U,hu,(readCode U a hcol).trans ?_⟩
    change dec U (i,k) = f
    dsimp only [dec]
    rw [dite_eq_left hne,hmu,hk]
  have common (x : P) (hx : x ∈ S) : r < (good i x).card :=
    lt_of_not_ge fun h => no ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩
  let T := (A i).filter fun g => ∀ x ∈ K, ok g x
  have ht : 4*r ≤ T.card := by
    rcases (hA i).2 with h | h
    · exact (hsing (main f (h.symm ▸ hf))).elim
    exact h K hcK.le fun x hx => common x (hK hx)
  refine ⟨T,Finset.card_pos.mp (by omega),?_,?_⟩
  · intro g hg
    obtain ⟨hga,hu⟩ := Finset.mem_filter.mp hg
    obtain ⟨U,hU,he⟩ := main g hga
    exact ⟨U,hU,he,⟨i,(hA i).1 hga⟩,fun x hx => hu x (hU hx)⟩
  intro x hx
  have hsub : T ⊆ H i := Finset.Subset.trans (Finset.filter_subset _ _) (hA i).1
  have hb := (hs i x).resolve_left (not_le.mpr (common x hx))
  exact (Nat.mul_le_mul_left _ ((Finset.card_le_card
    (Finset.filter_subset_filter (fun g => ¬ ok g x) hsub)).trans hb)).trans ht

open scoped Classical
open Finset
set_option maxHeartbeats 2400000 in
theorem sparse_join {P R : Type} [Finite P] [Nonempty R]
    (ok : R → P → Prop) (q r m N : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hN : N = q * ((m+4)*r + r)) (H : Fin q → Finset R)
    (hs : ∀ i p, ((H i).filter fun f => ok f p).card ≤ r ∨
      ((H i).filter fun f => ¬ ok f p).card ≤ r)
    (coloring : ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ 2^N →
      ∃ color : Finset Y → Fin N, ∀ D : Finset Y, D.card = m →
        ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color U = i) :
    let Good := fun (S : Finset P) (f : R) => (∃ i, f ∈ H i) ∧ ∀ p ∈ S, ok f p
    ∃ L : Finset P → R, (∀ S, (∃ f, Good S f) → Good S (L S)) ∧
      ∀ S, (∃ f, Good S f) → ∃ K ⊆ S, K.card ≤ 2*m ∧ ∃ w : Finset P → ℝ,
        ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
        ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if ok (L U) p then w U else 0 := by
  intro Good
  choose A ha has hag using fun i => sparse_count ok (H i) m r (hs i)
  let B := univ.biUnion A
  have hBH (f) (hf : f ∈ B) : ∃ i, f ∈ H i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    exact ⟨i,ha i hi⟩
  have size : B.card + q*r ≤ N := by
    rw [hN,Nat.mul_add q]
    apply Nat.add_le_add_right
    exact card_biUnion_le.trans ((sum_le_sum fun i _ => has i).trans (by simp))
  let d := fun p => B.filter (fun f => ok f p)
  obtain ⟨color,hcolor⟩ := sparse_transfer ok B m N (by omega) coloring
  obtain ⟨F,hF⟩ := sparse_big ok q r m N hr hm H A d (fun i => ⟨ha i,hag i⟩)
    hs size color hcolor
  obtain ⟨C,hC⟩ := sparse_core d
  have fixC (U : Finset P) (hinj : Set.InjOn d (U : Set P)) : C U = U := by
    apply eq_of_subset_of_card_le (hC U).1
    rw [← card_image_of_injOn hinj, ← (hC U).2.2.1]
    exact card_image_le
  let fits := fun (S : Finset P) (f : R) => ∀ p ∈ S, ok f p
  let seen := fun S => B.filter (fits S)
  let rows := fun S => univ.biUnion (fun i => (H i).filter (fits S))
  have rows_iff (S f) : f ∈ rows S ↔ Good S f := by
    simp only [rows,Good,fits,mem_biUnion,mem_univ,true_and,mem_filter,exists_and_right]
  have limit (D : Finset P) (hd : D.card ≤ m) (hb : ¬ (seen D).Nonempty) :
      (rows D).card ≤ N := by
    have each (i : Fin q) : ((H i).filter (fits D)).card ≤ r := by
      have emp : ¬ ((A i).filter (fits D)).Nonempty := by
        rintro ⟨f,hf⟩
        obtain ⟨h1,h2⟩ := mem_filter.mp hf
        exact hb ⟨f,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ i,h1⟩,h2⟩⟩
      have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp emp)
      rcases hag i with eq|many
      · rw [← eq,he]
        exact Nat.zero_le _
      by_contra! bad
      have hh : 4*r ≤ ((A i).filter (fits D)).card := by
        apply many D hd
        intro p hp
        refine lt_of_lt_of_le bad (card_le_card ?_)
        intro f h
        obtain ⟨h1,h2⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨h1,h2 p hp⟩
      omega
    have hsum : (rows D).card ≤ q*r :=
      card_biUnion_le.trans ((sum_le_sum fun i _ => each i).trans (by simp))
    omega
  have getsmall (D : Finset P) : ∃ G : Finset P → R,
      (rows D).card ≤ N → ∀ S : Finset P, S.Nonempty →
        (∃ f ∈ rows D, ∀ p ∈ S, ok f p) →
        ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ m ∧ G U ∈ rows D ∧ ∀ p ∈ S, ok (G U) p := by
    by_cases h : (rows D).card ≤ N
    · obtain ⟨G,hg⟩ := sparse_small ok (rows D) m N hm h coloring
      exact ⟨G,fun _ => hg⟩
    · exact ⟨F,fun h' => (h h').elim⟩
  choose G hG using getsmall
  let raw := fun U => if C U = U then F U else
    if h : (seen (C U)).Nonempty then h.choose else G (C U) (U \ C U)
  let L := fun U => if Good U (raw U) then raw U else
    if h : ∃ f, Good U f then h.choose else raw U
  have keeps (U) (h : Good U (raw U)) : L U = raw U := ite_eq_left h
  have valid (U) (h : ∃ f, Good U f) : Good U (L U) := by
    dsimp only [L]
    split
    · assumption
    · exact h.choose_spec
  refine ⟨L,valid,?_⟩
  intro S hS
  obtain ⟨f,hf⟩ := hS
  by_cases hmany : m ≤ (S.image d).card
  · obtain ⟨i,hfi⟩ := hf.1
    obtain ⟨K,hk,hkc,hinj,T,ht,htF,htok⟩ :=
      hF S ⟨i,f,hfi,hf.2⟩ hmany
    refine ⟨K,hk,by omega,sparse_votes ok L S K T ht ?_ htok⟩
    intro g hg
    obtain ⟨U,hu,he,hg1,hg2⟩ := htF g hg
    have hraw : raw U = g := by
      dsimp only [raw]
      rw [ite_eq_left (fixC U (hinj.mono (show (U : Set P) ⊆ K from hu))), he]
    exact ⟨U,hu,(keeps U (by rw [hraw]; exact ⟨hg1,hg2⟩)).trans hraw⟩
  have hcard : (C S).card ≤ m := by
    rw [← card_image_of_injOn (hC S).2.1,(hC S).2.2.1]
    omega
  have compress : ∃ K ⊆ S, K.card ≤ 2*m ∧ Good S (L K) := by
    by_cases h : C S = S
    · rw [h] at hcard
      exact ⟨S,Subset.refl _,by omega,valid S ⟨f,hf⟩⟩
    have extra : (S \ C S).Nonempty := by
      apply sdiff_nonempty.mpr
      exact fun h' => h (Subset.antisymm (hC S).1 h')
    have pick : ∃ U ⊆ S \ C S, U.Nonempty ∧ U.card ≤ m ∧
        Good S (if h : (seen (C S)).Nonempty then h.choose else G (C S) U) := by
      by_cases hb : (seen (C S)).Nonempty
      · obtain ⟨p,hp⟩ := extra
        refine ⟨{p},singleton_subset_iff.mpr hp,singleton_nonempty _,by rw [card_singleton]; exact hm,?_⟩
        rw [dite_eq_left hb]
        obtain ⟨h1,h2⟩ := mem_filter.mp hb.choose_spec
        refine ⟨hBH _ h1,?_⟩
        intro x hx
        have hx' : d x ∈ (C S).image d := by rw [(hC S).2.2.1]; exact mem_image_of_mem _ hx
        obtain ⟨y,hy,he⟩ := mem_image.mp hx'
        have ha' : hb.choose ∈ d y := mem_filter.mpr ⟨h1,h2 _ hy⟩
        rw [he] at ha'
        exact (mem_filter.mp ha').2
      have hrow : f ∈ rows (C S) :=
        (rows_iff _ _).mpr ⟨hf.1, fun p hp => hf.2 p ((hC S).1 hp)⟩
      obtain ⟨U,hu,hne,huc,hreg,hright⟩ :=
        hG (C S) (limit _ hcard hb) _ extra ⟨f,hrow,fun p hp => hf.2 p (mem_sdiff.mp hp).1⟩
      refine ⟨U,hu,hne,huc,?_⟩
      rw [dite_eq_right hb]
      obtain ⟨h1,h2⟩ := (rows_iff _ _).mp hreg
      refine ⟨h1, fun p hp => ?_⟩
      by_cases he : p ∈ C S
      · exact h2 _ he
      · exact hright p (mem_sdiff.mpr ⟨hp,he⟩)
    obtain ⟨U,hu,hne,huc,hgood⟩ := pick
    let K := C S ∪ U
    have hk : K ⊆ S := union_subset (hC S).1 (hu.trans sdiff_subset)
    have ck := (hC S).2.2.2 K subset_union_left hk
    have ne : C K ≠ K := by
      obtain ⟨p,hp⟩ := hne
      intro e
      exact (mem_sdiff.mp (hu hp)).2 (show p ∈ C S by rw [← ck,e]; exact mem_union_right _ hp)
    have ek : K \ C S = U := by
      ext p
      simp only [K,mem_sdiff,mem_union]
      exact ⟨fun hp => hp.1.resolve_left hp.2,fun hp => ⟨Or.inr hp,(mem_sdiff.mp (hu hp)).2⟩⟩
    have g : Good S (raw K) := by
      dsimp only [raw]
      rw [ite_eq_right ne,ck,ek]
      exact hgood
    refine ⟨K,hk,(card_union_le _ _).trans (by omega),?_⟩
    rw [keeps K ⟨g.1,fun x hx => g.2 x (hk hx)⟩]
    exact g
  obtain ⟨K,hk,hkc,hg⟩ := compress
  refine ⟨K,hk,hkc,sparse_votes ok L S K {L K} (singleton_nonempty _) ?_ ?_⟩
  · intro g h
    exact ⟨K,Subset.refl _,(mem_singleton.mp h).symm⟩
  · intro p hp
    have empty : ({L K} : Finset R).filter (fun f => ¬ ok f p) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro f hf
      rw [mem_singleton.mp hf]
      exact not_not.mpr (hg.2 p hp)
    rw [empty,card_empty,mul_zero]
    exact Nat.zero_le _

set_option maxHeartbeats 1800000 in

theorem lev_union : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let sparse {X : Type} (G : Set (X → Bool)) (x : X) (r : ℕ) : Prop :=
    ∃ b : Bool, {f | f ∈ G ∧ f x = b}.ncard ≤ r
  let solve {X : Type} (G : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ k ∧ ∃ w : Finset (X × Bool) → ℝ,
        ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
        ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  exact ∀ (X : Type) [Finite X] (q r : ℕ) (H : Fin q → Set (X → Bool)),
    0 < q → 0 < r → (∀ i x, sparse (H i) x r) →
      solve (⋃ i, H i) (40 * Nat.clog 2 (q*r + 1))) := by
  classical
  intro _ _ _ _ _ X _ q r H hq hr hs
  let _ : Fintype X := Fintype.ofFinite _
  let m := 20 * Nat.clog 2 (q*r + 1)
  let N := q * ((m+4)*r + r)
  let A := fun i => (H i).toFinset
  let ok := fun (f : X → Bool) (p : X × Bool) => f p.1 = p.2
  have small (i : Fin q) (p : X × Bool) :
      (@Finset.filter _ (fun f => ok f p) (fun _ => Classical.propDecidable _) (A i)).card ≤ r ∨
      (@Finset.filter _ (fun f => ¬ ok f p) (fun _ => Classical.propDecidable _) (A i)).card ≤ r := by
    obtain ⟨b,hb⟩ := hs i p.1
    by_cases e : b = p.2
    · left
      rw [← Set.ncard_coe_finset]
      have he : (↑(@Finset.filter _ (fun f => ok f p) (fun _ => Classical.propDecidable _) (A i)) : Set (X → Bool)) =
          {f | f ∈ H i ∧ f p.1 = b} := by
        ext f
        simp [A,ok,e]
      rw [he]
      exact hb
    · right
      rw [← Set.ncard_coe_finset]
      have he : (↑(@Finset.filter _ (fun f => ¬ ok f p) (fun _ => Classical.propDecidable _) (A i)) : Set (X → Bool)) =
          {f | f ∈ H i ∧ f p.1 = b} := by
        ext f
        simp only [mem_coe,mem_filter,A,Set.mem_toFinset,ok,Set.mem_setOf_eq]
        exact and_congr_right fun _ =>
          ⟨fun h => (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne e).symm,
            fun h => h.symm ▸ e⟩
      rw [he]
      exact hb
  obtain ⟨L,hL,hV⟩ := sparse_join ok q r m N hr (pointed_bound q r hq hr).1
    rfl A (by
      intro i p
      rcases small i p with h|h
      · left
        refine le_trans (le_of_eq (congrArg Finset.card ?_)) h
        ext f
        simp only [Finset.mem_filter]
      · right
        refine le_trans (le_of_eq (congrArg Finset.card ?_)) h
        ext f
        simp only [Finset.mem_filter]) (sparse_pointed q r hq hr)
  have obtain_row (S : Finset (X × Bool)) (hs' : ∃ f ∈ ⋃ i, H i, ∀ x b, (x,b) ∈ S → f x = b) :
      ∃ f, (∃ i, f ∈ A i) ∧ ∀ p ∈ S, ok f p := by
    obtain ⟨f,hf,h⟩ := hs'
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
    exact ⟨f,⟨i,Set.mem_toFinset.mpr hi⟩, fun p hp => h _ _ hp⟩
  refine ⟨L,?_,?_⟩
  · intro S hh
    obtain ⟨⟨i,hi⟩,h⟩ := hL S (obtain_row S hh)
    exact ⟨Set.mem_iUnion.mpr ⟨i,Set.mem_toFinset.mp hi⟩,fun x b hx => h (x,b) hx⟩
  · intro S hh
    obtain ⟨K,hk,hc,w,hw,h⟩ := hV S (obtain_row S hh)
    refine ⟨K,hk,by unfold m at hc; omega,w,hw,?_⟩
    intro p hp
    refine le_trans (h p hp) (le_of_eq (Finset.sum_congr rfl ?_))
    intro U _
    by_cases hx : L U p.1 = p.2 <;> simp [ok,hx]


open scoped Classical

set_option maxHeartbeats 1100000 in
theorem lev_common {P R : Type} [Nonempty R] (ok : R → P → Prop) (r m N : ℕ)
    (hr : 0 < r) (hm : 0 < m) (B : Finset R) (hb : B.card = (m+4)*r) (hn : B.card ≤ N)
    (coloring : ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ 2^N →
      ∃ color : Finset Y → Fin N, ∀ D : Finset Y, D.card = m →
        ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color U = i) :
    ∃ F : Finset P → R, ∀ S : Finset P,
      (∀ p ∈ S, (B.filter fun f => ¬ ok f p).card ≤ r) →
      ∃ K ⊆ S, K.card ≤ m ∧ ∃ T : Finset R, T.Nonempty ∧
        (∀ f ∈ T, ∃ U ⊆ K, F U = f ∧ f ∈ B ∧ ∀ p ∈ U, ok f p) ∧
        ∀ p ∈ S, 4 * (T.filter fun f => ¬ ok f p).card ≤ T.card := by
  classical
  let d (p : P) := B.filter (fun f => ok f p)
  obtain ⟨C,hC⟩ := sparse_core d
  obtain ⟨color,hc⟩ := sparse_transfer ok B m N hn coloring
  obtain ⟨e⟩ : Nonempty (↥B ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let read (U : Finset P) : R := Function.extend e Subtype.val
    (fun _ => Classical.arbitrary R) (color (U.image d))
  let fit (U : Finset P) := B.filter (fun f => ∀ p ∈ U, ok f p)
  let F (U : Finset P) := if read U ∈ fit U then read U
    else if h : (fit U).Nonempty then h.choose else Classical.arbitrary R
  have hF (U : Finset P) (h : (fit U).Nonempty) : F U ∈ fit U := by
    unfold F
    split
    · assumption
    exact h.choose_spec
  refine ⟨F,?_⟩
  intro S hs
  obtain ⟨sub,inj,img,_⟩ := hC S
  have count (K : Finset P) (hK : K ⊆ S) (hk : K.card ≤ m) : 4*r ≤ (fit K).card := by
    let bad (p : P) := B.filter fun f => ¬ ok f p
    have hbad : (K.biUnion bad).card ≤ m*r := by
      calc
        _ ≤ ∑ p ∈ K, (bad p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ K, r := Finset.sum_le_sum fun p hp => hs p (hK hp)
        _ = K.card * r := by simp
        _ ≤ m*r := Nat.mul_le_mul_right _ hk
    have inc : B \ K.biUnion bad ⊆ fit K := by
      intro f hf
      obtain ⟨ha,hno⟩ := Finset.mem_sdiff.mp hf
      refine Finset.mem_filter.mpr ⟨ha,?_⟩
      intro p hp
      by_contra he
      exact hno (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨ha,he⟩⟩)
    apply le_trans _ (Finset.card_le_card inc)
    apply le_trans _ (Finset.le_card_sdiff _ _)
    rw [hb,Nat.add_mul]
    omega
  by_cases hsmall : (C S).card ≤ m
  · have hcnt := count _ sub hsmall
    have he := hF (C S) (Finset.card_pos.mp (by omega))
    obtain ⟨hB,hfit⟩ := Finset.mem_filter.mp he
    refine ⟨C S, sub, hsmall, {F (C S)}, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro f hf
      obtain rfl := Finset.mem_singleton.mp hf
      exact ⟨C S, Finset.Subset.refl _,rfl,hB,hfit⟩
    intro p hp
    have hmem : d p ∈ (C S).image d := by rw [img]; exact Finset.mem_image_of_mem d hp
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp hmem
    have hfp : F (C S) ∈ d p := by
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨hB,hfit x hx⟩
    have hgood : ok (F (C S)) p := (Finset.mem_filter.mp hfp).2
    simp [Finset.filter_singleton,hgood]
  obtain ⟨K,hK,hk⟩ := Finset.exists_subset_card_eq (le_of_not_ge hsmall)
  have hS := Finset.Subset.trans hK sub
  have hcnt := count K hS hk.le
  have hi : Set.InjOn d (K : Set P) := inj.mono (show (K : Set P) ⊆ C S from hK)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  refine ⟨K,hS,hk.le,fit K,Finset.card_pos.mp (by omega),?_,?_⟩
  · intro f hf
    obtain ⟨hB,hfit⟩ := Finset.mem_filter.mp hf
    obtain ⟨U,hU,_,hcol⟩ := hc K hi hk p hp (e ⟨f,hB⟩)
    have hr' : read U = f := by
      change Function.extend e Subtype.val (fun _ => Classical.arbitrary R)
        (color (U.image d)) = f
      rw [show color (U.image d) = e ⟨f,hB⟩ from hcol,e.injective.extend_apply]
    have hfu : ∀ x ∈ U, ok f x := fun x hx => hfit x (hU hx)
    have hmem : read U ∈ fit U := hr'.symm ▸ (show f ∈ fit U from Finset.mem_filter.mpr ⟨hB,hfu⟩)
    refine ⟨U,hU,?_,hB,hfu⟩
    exact (ite_eq_left hmem).trans hr'
  intro x hx
  have hsub : fit K ⊆ B := Finset.filter_subset _ _
  exact (Nat.mul_le_mul_left _ ((Finset.card_le_card
    (Finset.filter_subset_filter (fun g => ¬ ok g x) hsub)).trans (hs x hx))).trans hcnt



open scoped Classical

theorem lev_restrict (X : Type) [Finite X] (n r q : ℕ)
    (H : Fin n → Set (X → Bool)) (G : Set (X → Bool)) (hq : 0 < q) (hr : 0 < r)
    (hs : ∀ i x, ∃ b : Bool, {f | f ∈ H i ∧ f x = b}.ncard ≤ r)
    (hsub : G ⊆ ⋃ i, H i) (hc : {i | ∃ f ∈ G, f ∈ H i}.ncard ≤ q) :
    ∃ L : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
      (∃ f ∈ G, ∀ p ∈ S, f p.1 = p.2) →
      (L S ∈ G ∧ ∀ p ∈ S, L S p.1 = p.2) ∧
      ∃ K ⊆ S, K.card ≤ 40 * Nat.clog 2 (q*r + 1) ∧ ∃ w : Finset (X × Bool) → ℝ,
      ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0 := by
  classical
  let J : Set (Fin n) := {i | ∃ f ∈ G, f ∈ H i}
  have hj : Fintype.card (↥J) ≤ Fintype.card (Fin q) := by
    rw [Set.fintypeCard_eq_ncard, Fintype.card_fin]
    exact hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hj
  let T (j : Fin q) : Set (X → Bool) :=
    {f | f ∈ G ∧ ∃ i : ↥J, e i = j ∧ f ∈ H i.val}
  have eq : (⋃ j, T j) = G := by
    ext f
    constructor
    · intro hf
      obtain ⟨j,hj'⟩ := Set.mem_iUnion.mp hf
      exact hj'.1
    · intro hf
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hsub hf)
      let k : ↥J := ⟨i, f, hf, hi⟩
      exact Set.mem_iUnion.mpr ⟨e k,hf,k,rfl,hi⟩
  have small (j : Fin q) (x : X) : ∃ b : Bool, {f | f ∈ T j ∧ f x = b}.ncard ≤ r := by
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨b,hb⟩ := hs i.val x
      refine ⟨b, (Set.ncard_le_ncard ?_).trans hb⟩
      rintro f ⟨⟨_,k,hk,hf⟩,hx⟩
      obtain rfl := e.injective hk
      exact ⟨hf,hx⟩
    · have ht : T j = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro f ⟨_,i,hi,_⟩
        exact h ⟨i,hi⟩
      exact ⟨false, by simp [ht]⟩
  have prev := lev_union X q r T hq hr small
  rw [eq] at prev
  obtain ⟨L,hL,hV⟩ := prev
  refine ⟨L, ?_⟩
  rintro S ⟨f,hf,fit⟩
  have real : ∃ g ∈ G, ∀ x b, (x,b) ∈ S → g x = b :=
    ⟨f,hf,fun x b h => fit (x,b) h⟩
  obtain ⟨hm,hfit⟩ := hL S real
  exact ⟨⟨hm,fun p h => hfit p.1 p.2 h⟩,hV S real⟩




open scoped Classical

theorem lev_mix {P R : Type} [Nonempty R] (ok : R → P → Prop) (G : Set R)
    (rare : P → Prop) (k : ℕ) (F : Finset P → R) (L : P → Finset P → R)
    (hs : ∀ S : Finset P, (∃ f ∈ G, ∀ p ∈ S, ok f p) → (∀ p ∈ S, ¬ rare p) →
      ∃ K ⊆ S, K.card ≤ k ∧ ∃ T : Finset R, T.Nonempty ∧
        (∀ f ∈ T, ∃ U ⊆ K, F U = f ∧ f ∈ G ∧ ∀ p ∈ U, ok f p) ∧
        ∀ p ∈ S, 4 * (T.filter fun f => ¬ ok f p).card ≤ T.card)
    (hl : ∀ p, rare p → ∀ S : Finset P, (∃ f ∈ G, ok f p ∧ ∀ x ∈ S, ok f x) →
      (L p S ∈ G ∧ ok (L p S) p ∧ ∀ x ∈ S, ok (L p S) x) ∧
      ∃ K ⊆ S, K.card ≤ k ∧ ∃ w : Finset P → ℝ,
        ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
        ∀ x ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if ok (L p U) x then w U else 0) :
    ∃ D : Finset P → R, ∀ S : Finset P, (∃ f ∈ G, ∀ p ∈ S, ok f p) →
      (D S ∈ G ∧ ∀ p ∈ S, ok (D S) p) ∧ ∃ K ⊆ S, K.card ≤ k+1 ∧
      ∃ w : Finset P → ℝ,
        ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
        ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if ok (D U) p then w U else 0 := by
  let Z (S : Finset P) : Set P := {p | p ∈ S ∧ rare p}
  let wf : WellFounded (@WellOrderingRel P) := WellOrderingRel.isWellOrder.wf
  let good (S : Finset P) (r : R) := r ∈ G ∧ ∀ p ∈ S, ok r p
  let D (S : Finset P) : R :=
    if h : (Z S).Nonempty then L (wf.min (Z S) h) (S.erase (wf.min (Z S) h))
    else if good S (F S) then F S
    else if e : ∃ f, good S f then e.choose else Classical.arbitrary R
  refine ⟨D, ?_⟩
  intro S real
  by_cases h : (Z S).Nonempty
  · let p := wf.min (Z S) h
    have hp : p ∈ S ∧ rare p := wf.min_mem (Z S) h
    have step (U : Finset P) (hu : U ⊆ S.erase p) :
        D (insert p U) = L p U := by
      have mem : p ∈ Z (insert p U) := ⟨Finset.mem_insert_self _ _, hp.2⟩
      have ne : (Z (insert p U)).Nonempty := ⟨p, mem⟩
      let q := wf.min (Z (insert p U)) ne
      have hq : q ∈ insert p U ∧ rare q := wf.min_mem (Z (insert p U)) ne
      have sub := Finset.insert_subset hp.1 (hu.trans (Finset.erase_subset p S))
      have eq : q = p := by
        rcases trichotomous_of WellOrderingRel q p with a|a|a
        · exact (wf.not_lt_min (Z S) (show q ∈ Z S from ⟨sub hq.1, hq.2⟩) a).elim
        · exact a
        · exact (wf.not_lt_min (Z (insert p U)) mem a).elim
      have np : p ∉ U := fun e => Finset.notMem_erase p S (hu e)
      unfold D
      rw [dite_eq_left ne]
      change L q ((insert p U).erase q) = _
      rw [eq, Finset.erase_insert np]
    have feasible (U : Finset P) (hu : U ⊆ S.erase p) :
        ∃ f ∈ G, ok f p ∧ ∀ x ∈ U, ok f x := by
      obtain ⟨f, hf, fit⟩ := real
      exact ⟨f, hf, fit p hp.1, fun x hx => fit x (Finset.mem_erase.mp (hu hx)).2⟩
    obtain ⟨⟨hg, hpok, hrest⟩, K, ks, bound, w, ⟨pos, mass⟩, score⟩ :=
      hl p hp.2 (S.erase p) (feasible _ (Finset.Subset.refl _))
    have ds : D S = L p (S.erase p) := by
      simpa only [Finset.insert_erase hp.1] using step (S.erase p) (Finset.Subset.refl _)
    constructor
    · rw [ds]
      exact ⟨hg, fun x hx => by
        by_cases e : x = p
        · subst x; exact hpok
        · exact hrest x (Finset.mem_erase.mpr ⟨e,hx⟩)⟩
    let W (V : Finset P) := ∑ U ∈ K.powerset, if insert p U = V then w U else 0
    have transfer (A : Finset P → Prop) :
        (∑ V ∈ (insert p K).powerset, if A V then W V else 0) =
        ∑ U ∈ K.powerset, if A (insert p U) then w U else 0 := by
      rw [← Finset.sum_filter]
      unfold W
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U hu => ?_
      have ins : insert p U ∈ (insert p K).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert p (Finset.mem_powerset.mp hu))
      simp only [Finset.sum_ite_eq, Finset.mem_filter, ins, true_and]
    refine ⟨insert p K, Finset.insert_subset hp.1 (ks.trans (Finset.erase_subset p S)),
      (Finset.card_insert_le p K).trans (Nat.add_le_add_right bound 1),
      W, ⟨?_, ?_⟩, ?_⟩
    · intro V _
      exact Finset.sum_nonneg fun U hu => by split; exact pos U hu; exact le_rfl
    · simpa only [ite_true, mass] using transfer (fun _ => True)
    · intro x hx
      rw [transfer (fun V => ok (D V) x)]
      have eq : (∑ U ∈ K.powerset, if ok (D (insert p U)) x then w U else 0) =
          ∑ U ∈ K.powerset, if ok (L p U) x then w U else 0 :=
        Finset.sum_congr rfl fun U hu => by rw [step U ((Finset.mem_powerset.mp hu).trans ks)]
      rw [eq]
      by_cases e : x = p
      · subst x
        have mech : (∑ U ∈ K.powerset, if ok (L p U) p then w U else 0) =
            ∑ U ∈ K.powerset, w U := by
          refine Finset.sum_congr rfl fun U hu => ?_
          exact ite_eq_left (hl p hp.2 U (feasible U ((Finset.mem_powerset.mp hu).trans ks))).1.2.1
        rw [mech, mass]
        norm_num
      · exact score x (Finset.mem_erase.mpr ⟨e,hx⟩)
  · constructor
    · have hr : ∃ f, good S f := real
      unfold D
      rw [dite_eq_right h]
      split
      · assumption
      · exact hr.choose_spec
    obtain ⟨K, ks, bound, T, ht, ha, hc⟩ := hs S real (fun p hp e => h ⟨p,hp,e⟩)
    refine ⟨K, ks, Nat.le_succ_of_le bound, sparse_votes ok D S K T ht ?_ hc⟩
    intro f hf
    obtain ⟨U, uk, eq, fg, fit⟩ := ha f hf
    have nu : ¬ (Z U).Nonempty := by
      rintro ⟨p, hp, e⟩
      exact h ⟨p,ks (uk hp),e⟩
    have gg : good U (F U) := by rw [eq]; exact ⟨fg,fit⟩
    exact ⟨U, uk, by unfold D; rw [dite_eq_right nu, ite_eq_left gg, eq]⟩


end TwoLevels
open TwoLevels
open scoped Classical
set_option maxHeartbeats 3000000 in


theorem Conjectures.SampleCompression.TwoLevelSparseVotes : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let sparse {X : Type} (G : Set (X → Bool)) (x : X) (r : ℕ) : Prop :=
    ∃ b : Bool, {f | f ∈ G ∧ f x = b}.ncard ≤ r
  let solve {X : Type} (G : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ k ∧ ∃ w : Finset (X × Bool) → ℝ,
        ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
        ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  exact ∃ C : ℕ, ∀ (X : Type) [Finite X] (n r : ℕ) (H : Fin n → Set (X → Bool)),
    0 < n → 0 < r → (∀ i, (H i).Nonempty) → Pairwise (fun i j => Disjoint (H i) (H j)) →
    (∀ i x, sparse (H i) x r) →
    (∀ x, ∃ b : Bool, {i | ∃ f ∈ H i, f x = b}.ncard ≤ r) →
      solve (⋃ i, H i) (C * Nat.clog 2 (r + 1))) := by
  classical
  intro real fits consistent sparse solve
  refine ⟨321,?_⟩
  intro X _ n r H hn hr hne hdis hs hmj
  let _ : Fintype X := Fintype.ofFinite _
  let G := ⋃ i, H i
  let t := Nat.clog 2 (r+1)
  let m := 20*t
  let q := (m+4)*r
  let N := q+r
  let k := 320*t
  have ht : 1 ≤ t := Nat.clog_pos (by decide) (by omega)
  have hm : 0 < m := by unfold m; omega
  have hq : 0 < q := by unfold q; positivity
  have hqr : r ≤ q := by unfold q; nlinarith
  have hv : 40 * Nat.clog 2 (q*r+1) ≤ k := by
    have lin (u : ℕ) (hu : 1 ≤ u) : 20*u+5 ≤ 2^(u+4) := by
      induction u, hu using Nat.le_induction with
      | base => decide
      | succ u hu ih =>
        rw [show u+1+4 = u+4+1 by omega,pow_succ]
        omega
    have hrt : r ≤ 2^t := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    have hb : q*r+1 ≤ 2^(8*t) := by
      calc
        _ ≤ (m+5) * (r*r) := by unfold q; nlinarith
        _ ≤ 2^(t+4) * (2^t*2^t) := Nat.mul_le_mul (lin t ht) (Nat.mul_le_mul hrt hrt)
        _ = 2^((t+4)+(t+t)) := by rw [← pow_add,← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have h' := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hb
    unfold k
    omega
  let idx (p : X × Bool) := {i | ∃ f ∈ H i, f p.1 = p.2}
  let rare := fun p => (idx p).ncard ≤ r
  let ok := fun (f : X → Bool) (p : X × Bool) => f p.1 = p.2
  have restr (D : Set (X → Bool)) (hd : D ⊆ G) (hcard : {i | ∃ f ∈ D, f ∈ H i}.ncard ≤ q) :=
    lev_restrict X n r q H D hq hr hs hd hcard
  have sol : ∃ L : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
      (∃ f ∈ G, ∀ p ∈ S, f p.1 = p.2) →
      (L S ∈ G ∧ ∀ p ∈ S, L S p.1 = p.2) ∧
      ∃ K ⊆ S, K.card ≤ k + 1 ∧ ∃ w : Finset (X × Bool) → ℝ,
      ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0 := by
    by_cases h : n ≤ q
    · have hall : {i | ∃ f ∈ G, f ∈ H i}.ncard ≤ q := by
        apply le_trans (Set.ncard_le_ncard (Set.subset_univ _))
        simpa using h
      obtain ⟨L,hl⟩ := restr G (Set.Subset.rfl) hall
      refine ⟨L,fun S hS => ?_⟩
      obtain ⟨hs',K,hk,hc,hw⟩ := hl S hS
      exact ⟨hs',K,hk,by omega,hw⟩
    choose f hf using hne
    have finj : Function.Injective f := by
      intro i j he
      by_contra ne
      exact Set.disjoint_left.mp (hdis ne) (hf i) (he.symm ▸ hf j)
    obtain ⟨D,_,hd⟩ := Finset.exists_subset_card_eq
      (show q ≤ (Finset.univ : Finset (Fin n)).card by rw [Finset.card_univ,Fintype.card_fin]; omega)
    let B := D.image f
    have hB : B.card = q := (Finset.card_image_of_injective _ finj).trans hd
    have hbsub (g) (hg : g ∈ B) : g ∈ G := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact Set.mem_iUnion.mpr ⟨i,hf i⟩
    have hc : ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ 2^N →
        ∃ color : Finset Y → Fin N, ∀ D : Finset Y, D.card = m →
          ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color U = i := by
      have eqm : m = 20 * Nat.clog 2 (1*r + 1) := by simp [m,t]
      have eqn : N = 1 * ((20 * Nat.clog 2 (1*r + 1)+4)*r+r) := by simp [N,q,m,t]
      rw [eqn,eqm]
      exact sparse_pointed 1 r (by decide) hr
    obtain ⟨F,hF⟩ := lev_common ok r m N hr hm B hB (by unfold N; omega) hc
    have hrare (p : X × Bool) (hp : rare p) :
        {i | ∃ f ∈ {g ∈ G | ok g p}, f ∈ H i}.ncard ≤ q := by
      apply le_trans _ (le_trans hp hqr)
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro i ⟨g,hg,hi⟩
      exact ⟨g,hi,hg.2⟩
    choose! L hl using fun p (hp : rare p) => restr {g ∈ G | ok g p}
      (fun _ h => h.1) (hrare p hp)
    have count (p : X × Bool) (hp : ¬ rare p) :
        (B.filter fun g => ¬ ok g p).card ≤ r := by
      obtain ⟨b,hb⟩ := hmj p.1
      have ne : b ≠ p.2 := by
        intro e
        subst b
        exact hp hb
      let T := {i | ∃ g ∈ H i, g p.1 = b}
      have st : (B.filter fun g => ¬ ok g p) ⊆ T.toFinset.image f := by
        intro g hg
        obtain ⟨hg,hx⟩ := Finset.mem_filter.mp hg
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
        exact Finset.mem_image.mpr ⟨i,Set.mem_toFinset.mpr
          ⟨f i,hf i,(Bool.eq_not_of_ne hx).trans (Bool.eq_not_of_ne ne).symm⟩,rfl⟩
      exact (Finset.card_le_card st).trans (Finset.card_image_le.trans
        (by rw [← Set.ncard_eq_toFinset_card']; exact hb))
    obtain ⟨M,hM⟩ := lev_mix ok G rare k F L (by
      intro S _ hh
      obtain ⟨K,hk,hkc,T,ht,htf,htc⟩ := hF S (by
        intro p hp
        refine le_trans (le_of_eq (congrArg Finset.card ?_)) (count p (hh p hp))
        ext g
        simp only [Finset.mem_filter])
      refine ⟨K,hk,by unfold k; unfold m at hkc; omega,T,ht,?_,htc⟩
      intro g hg
      obtain ⟨U,hu,he,hb,hfit⟩ := htf g hg
      exact ⟨U,hu,he,hbsub _ hb,hfit⟩) (by
      intro p hp S hS
      obtain ⟨g,hg,hgp,hfit⟩ := hS
      obtain ⟨⟨⟨h1,h2⟩,h3⟩,K,hk,hkc,w,hw,hw'⟩ := hl p hp S ⟨g,⟨hg,hgp⟩,hfit⟩
      refine ⟨⟨h1,h2,h3⟩,K,hk,le_trans hkc hv,w,hw,?_⟩
      intro x hx
      refine (hw' x hx).trans (le_of_eq (Finset.sum_congr rfl ?_))
      intro U _
      by_cases e : L p U x.1 = x.2 <;> simp [ok,e])
    refine ⟨M,fun S hS => ?_⟩
    obtain ⟨hh,K,hk,hkc,w,hw,hw'⟩ := hM S hS
    refine ⟨hh,K,hk,hkc,w,hw,?_⟩
    intro p hp
    refine (hw' p hp).trans (le_of_eq (Finset.sum_congr rfl ?_))
    intro U _
    by_cases e : M U p.1 = p.2 <;> simp [ok,e]
  obtain ⟨M,hM⟩ := sol
  have tr (S : Finset (X × Bool)) (hS : real X G S) : ∃ f ∈ G, ∀ p ∈ S, f p.1 = p.2 := by
    obtain ⟨g,hg,h⟩ := hS
    exact ⟨g,hg,fun p hp => h _ _ hp⟩
  refine ⟨M,?_,?_⟩
  · intro S hS
    obtain ⟨h1,h2⟩ := (hM S (tr S hS)).1
    exact ⟨h1,fun x b hx => h2 (x,b) hx⟩
  · intro S hS
    obtain ⟨K,hk,hkc,hg⟩ := (hM S (tr S hS)).2
    exact ⟨K,hk,by change K.card ≤ 321*t; unfold k at hkc; omega,hg⟩
