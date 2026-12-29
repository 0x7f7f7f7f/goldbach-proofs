import Mathlib

/-!
First construct a vector with nonzero Whittaker value. A finite character
sum selects the required determinant fiber. We evaluate its projection at a
point of determinant one, where every self-twist has the same value.

The given factorization then produces a nonzero restriction. Stable
complements supply a simple cyclic constituent, finite averaging supplies
a lift, and a simultaneous eigenspace argument gives the rank-two vector.
-/

namespace Spherical

variable {H : Type} [Group H]

def shift (u : H) (x : H → ℂ) : H → ℂ := fun a => x (a * u)

noncomputable def cyc (x : H → ℂ) : Submodule ℂ (H → ℂ) :=
  Submodule.span ℂ (Set.range fun a => shift a x)

def stable (Y : Submodule ℂ (H → ℂ)) : Prop :=
  ∀ x ∈ Y, ∀ a, shift a x ∈ Y

def split (f : H → ℂ) : Prop :=
  ∀ L, L ≤ cyc f → stable L →
    ∃ T, stable T ∧ L ⊔ T = cyc f ∧ L ⊓ T = ⊥

end Spherical

namespace Spherical

/-- The correction at a place with exponent d has opposite entries at
reversed indices and makes the Whittaker input constant. -/
private def correction (n : ℕ) (d : ℤ) (j : Fin n) : ℤ :=
  (2 * (j.val : ℤ) - ((n : ℤ) - 1)) * d

private theorem correction_sum (n : ℕ) (d : ℤ) : ∑ j, correction n d j = 0 := by
  have h (j : Fin n) : correction n d (Fin.revPerm j) = -correction n d j := by
    rw [correction, correction, ← neg_mul, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  have he := Equiv.sum_comp Fin.revPerm (correction n d)
  simp only [h, Finset.sum_neg_distrib] at he
  omega

private theorem correction_const (n : ℕ) (d : ℤ) :
    (fun j : Fin n => (2 * ((n : ℤ) - 1 - (j.val : ℤ))) * d + correction n d j) =
      (fun _ : Fin n => ((n : ℤ) - 1) * d) := by
  funext j
  unfold correction
  ring

theorem choose_local : (by
  classical
  exact
    ∀ (n : ℕ) (X G D : Type) [Group G] [Group D]
      (U : Set X) (d : X → ℤ)
      (ι : D →* G) (J : Subgroup G) (K : Subgroup D)
      (M : Submodule ℂ (G → ℂ))
      (I : Type) (place : I → X) (m : I → ℕ)
      (r : ∀ i, Fin (m i) → D) (w : ∀ i, Fin (m i) → ℂ) (val : I → ℂ)
      (V : X → Type) [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
      (base : ∀ v, V v) (A : ∀ v, G → Module.End ℂ (V v))
      (η : X → G → ℂˣ) (W : ∀ v, V v → (Fin n → ℤ) → ℂ)
      (pack : (∀ v, V v) → G → ℂ)
      (wh : (D → ℂ) →ₗ[ℂ] ℂ),
      let tail := fun y : ∀ v, V v => ∀ᶠ v in Filter.cofinite, y v = base v
      let test := fun i (y : V (place i)) =>
        ∑ j, w i j • A (place i) (ι (r i j)) y
      let ok := fun v (y : V v) =>
        (∀ a : ℤ, W v y (fun _ => a) ≠ 0) ∧
        (∀ j ∈ J, A v j y = (η v j : ℂ) • y)
      (2 ≤ n) →
      (∀ᶠ v in Filter.cofinite, d v = 0) →
      (∀ v ∈ U, ∃ y, W v y 0 = 1 ∧ ∀ j ∈ J, A v j y = (η v j : ℂ) • y) →
      (∀ v ∉ U, (∃ y, W v y 0 ≠ 0) ∧ ∀ j ∈ J, A v j = 1 ∧ η v j = 1) →
      (∀ v y a, W v y 0 ≠ 0 → W v y (fun _ => a) ≠ 0) →
      (∀ᶠ v in Filter.cofinite, W v (base v) 0 = 1 ∧
        ∀ j ∈ J, A v j (base v) = (η v j : ℂ) • base v) →
      (∀ i y, ok (place i) y → test i y = val i • y) →
      (∀ y, tail y → pack y ∈ M) →
      (∀ y, tail y → ∀ j ∈ J, shift j (pack y) = pack (fun v => A v j (y v))) →
      (∀ y, tail y → ∀ c : X → ℂˣ, (∀ᶠ v in Filter.cofinite, c v = 1) →
        ∃ b : ℂˣ, pack (fun v => (c v : ℂ) • y v) = (b : ℂ) • pack y) →
      (∀ j ∈ J, ∀ᶠ v in Filter.cofinite, η v j = 1) →
      (∀ a ∈ K, ι a ∈ J ∧ ∀ v, η v (ι a) = 1) →
      (∀ y, tail y → ∀ i,
        ∃ l : V (place i) →ₗ[ℂ] (G → ℂ), l (y (place i)) = pack y ∧
          ∀ j, l (A (place i) (ι (r i j)) (y (place i))) = shift (ι (r i j)) (pack y)) →
      (∀ y, tail y → ∀ a : X → Fin n → ℤ,
        (∀ᶠ v in Filter.cofinite, a v = 0) → (∀ v, ∑ j, a v j = 0) →
        let z := fun v => W v (y v) (fun j =>
          (2 * ((n : ℤ) - 1 - (j.val : ℤ))) * d v + a v j)
        ∃ (h : D) (F : Finset X), (∀ v ∉ F, z v = 1) ∧
          wh (fun b => pack y (ι (b*h))) = ∏ v ∈ F, z v) →
      ∃ y, tail y ∧ (∀ v, ok v (y v)) ∧
        (∃ h : D, wh (fun a => pack y (ι (a*h))) ≠ 0) ∧
        pack y ≠ 0 ∧ pack y ∈ M ∧
        (∀ j ∈ J, ∃ c : ℂˣ, shift j (pack y) = (c : ℂ) • pack y) ∧
        (∀ a ∈ K, shift (ι a) (pack y) = pack y) ∧
        (∀ i, ∑ j, w i j • shift (ι (r i j)) (pack y) = val i • pack y)) := by
  classical
  intro n X G D _ _ U d ι J K M I place m r w val V _ _ base A η W pack wh
    tail test ok _hn hd hin hout hconst hbase htest hmem hshift hscale hη hK hl hwh
  have local_ok (v : X) : ∃ y, ok v y := by
    by_cases hv : v ∈ U
    · obtain ⟨y,hy,hj⟩ := hin v hv
      exact ⟨y, fun a => hconst v y a (by rw [hy]; exact one_ne_zero), hj⟩
    · obtain ⟨⟨y,hy⟩,hj⟩ := hout v hv
      refine ⟨y, fun a => hconst v y a hy, fun j hj' => ?_⟩
      obtain ⟨hA,hη'⟩ := hj j hj'
      rw [hA, hη', Units.val_one, one_smul]
      rfl
  have choose_ok (v : X) : ∃ y, ok v y ∧ (ok v (base v) → y = base v) := by
    by_cases hv : ok v (base v)
    · exact ⟨base v,hv,fun _ => rfl⟩
    · obtain ⟨y,hy⟩ := local_ok v
      exact ⟨y,hy,fun h => (hv h).elim⟩
  choose y hy using choose_ok
  have ht : tail y := hbase.mono fun v hv =>
    (hy v).2 ⟨fun a => hconst v _ a (by rw [hv.1]; exact one_ne_zero), hv.2⟩
  have ho (v : X) : ok v (y v) := (hy v).1
  have ha : ∀ᶠ v in Filter.cofinite, correction n (d v) = 0 := by
    refine hd.mono fun v hv => ?_
    funext j
    simp [correction, hv]
  obtain ⟨h,F,_,he⟩ := hwh y ht (fun v => correction n (d v)) ha
    (fun v => correction_sum n (d v))
  have hw : wh (fun a => pack y (ι (a*h))) ≠ 0 := by
    rw [he]
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    rw [correction_const]
    exact (ho v).1 _
  have hpack : pack y ≠ 0 := by
    intro hz
    apply hw
    rw [hz]
    exact map_zero wh
  refine ⟨y,ht,ho,⟨h,hw⟩,hpack,hmem y ht,?_,?_,?_⟩
  · intro j hj
    obtain ⟨c,hc⟩ := hscale y ht (fun v => η v j) (hη j hj)
    refine ⟨c,?_⟩
    rw [hshift y ht j hj, ← hc]
    exact congrArg pack (funext fun v => (ho v).2 j hj)
  · intro a ha'
    obtain ⟨hj,hη'⟩ := hK a ha'
    rw [hshift y ht _ hj]
    apply congrArg pack
    funext v
    rw [(ho v).2 _ hj, hη', Units.val_one, one_smul]
  · intro i
    obtain ⟨l,hl',hlj⟩ := hl y ht i
    have heig := congrArg l (htest i _ (ho (place i)))
    simp only [test, map_sum, map_smul, hlj, hl'] at heig
    exact heig

end Spherical

namespace Spherical

variable {G C Z : Type} [Group G] [CommGroup C] [Fintype Z]

/-- A character sum cuts out a determinant fiber. Applying the given
projection counts precisely the self-twists, including the trivial one. -/
theorem on_fiber (det : G →* C) (χ : Z → C →* ℂˣ)
    (M : Submodule ℂ (G → ℂ)) (P : Module.End ℂ (G → ℂ))
    (x : G → ℂ) (hx : x ∈ M) (hn : ∃ u, det u = 1 ∧ x u ≠ 0) (t : G) :
    let twist := fun z (y : G → ℂ) => fun g => (χ z (det g) : ℂ) * y g
    let self := fun z => ∀ y ∈ M, twist z y ∈ M
    (∃ z, χ z = 1) →
    (∀ g, g ≠ 1 → ∑ z, (χ z g : ℂ) = 0) →
    (∀ y ∈ M, P y = y ∧ ∀ z, ¬ self z → P (twist z y) = 0) →
    (∀ z, self z → χ z (det t) = 1) →
    ∃ g, det g = det t ∧ x g ≠ 0 := by
  classical
  intro twist self htriv hsum hP ht
  let S := Finset.univ.filter self
  have hS : S.Nonempty := by
    obtain ⟨z, hz⟩ := htriv
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro y hy
    simpa only [twist, hz, MonoidHom.one_apply, Units.val_one, one_mul] using hy
  let a (z : Z) : ℂ := χ z (det t)⁻¹
  let F := ∑ z, a z • twist z x
  have step (z : Z) : P (a z • twist z x) = if self z then twist z x else 0 := by
    rw [map_smul]
    by_cases h : self z
    · simp [h, (hP _ (h x hx)).1, a, ht z h]
    · rw [ite_eq_right h, (hP _ hx).2 z h, smul_zero]
  obtain ⟨u, hdu, hu⟩ := hn
  have hp : P F u = (S.card : ℂ) * x u := by
    simp only [F, map_sum, step]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_apply, twist, hdu,
      map_one, Units.val_one, one_mul, Finset.sum_const, nsmul_eq_mul, S]
  have hpos : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hF : F ≠ 0 := by
    intro hf
    rw [hf, map_zero, Pi.zero_apply] at hp
    exact mul_ne_zero hpos hu hp.symm
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hF
  have at_g : F g = (∑ z, (χ z ((det t)⁻¹ * det g) : ℂ)) * x g := by
    simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twist, a, map_mul,
      Units.val_mul, Finset.sum_mul, mul_assoc]
  change F g ≠ 0 at hg
  rw [at_g] at hg
  refine ⟨g, ?_, right_ne_zero_of_mul hg⟩
  by_contra h
  have hne : (det t)⁻¹ * det g ≠ 1 := fun e => h (inv_mul_eq_one.mp e).symm
  exact left_ne_zero_of_mul hg (hsum _ hne)

end Spherical

namespace Spherical

variable {G D I : Type} [Group G] [Group D]

/-- A nonzero value on the prescribed determinant fiber survives the
removal of the left and right factors in the given factorization. -/
theorem choose_translate {C : Type} [CommGroup C] (ι : D →* G)
    (J Q B : Subgroup G) (det : G →* C) (M : Submodule ℂ (G → ℂ))
    (x : G → ℂ) (t : G) (hx : x ∈ M)
    (hj : ∀ j ∈ J, ∃ c : ℂˣ, shift j x = (c : ℂ) • x)
    (hs : ∃ g, det g = det t ∧ x g ≠ 0)
    (hc : ∀ g t, det g = det t → ∃ q ∈ Q, ∃ a : D, ∃ b ∈ B, ∃ j ∈ J,
        g = q * ι a * t * b * j)
    (hq : ∀ y ∈ M, ∀ q ∈ Q, ∀ g, y (q*g) ≠ 0 → y g ≠ 0) :
    ∃ b ∈ B, (fun a => x (ι a * t * b)) ≠ 0 := by
  obtain ⟨g, hg, hn⟩ := hs
  obtain ⟨q, hq', a, b, hb, j, hj', rfl⟩ := hc g t hg
  obtain ⟨c, eq⟩ := hj j hj'
  have hz : shift j x (ι a * t * b) ≠ 0 :=
    hq x hx q hq' _ (by simpa only [mul_assoc] using hn)
  rw [eq, Pi.smul_apply, smul_eq_mul] at hz
  exact ⟨b, hb, Function.ne_iff.mpr ⟨a, right_ne_zero_of_mul hz⟩⟩

/-- The conjugacy law for the embedding and commutation with the last
factor intertwine each relevant right translation. -/
theorem restrict_action (ι : D →* G) (t b : G) (e : D ≃* D)
    (he : ∀ a, ι (e a) * t = t * ι a) (x : G → ℂ)
    (K : Subgroup D) (m : I → ℕ) (r : ∀ i, Fin (m i) → D)
    (w : ∀ i, Fin (m i) → ℂ) (val : I → ℂ)
    (hb : (∀ a ∈ K, Commute b (ι a)) ∧ ∀ i j, Commute b (ι (r i j)))
    (hk : ∀ a ∈ K, shift (ι a) x = x)
    (hw : ∀ i, ∑ j, w i j • shift (ι (r i j)) x = val i • x) :
    let f := fun a => x (ι a * t * b)
    (∀ a ∈ K, shift (e a) f = f) ∧
    (∀ i, ∑ j, w i j • shift (e (r i j)) f = val i • f) := by
  let L := LinearMap.funLeft ℂ ℂ (fun a => ι a * t * b)
  have move (a : D) (h : Commute b (ι a)) : shift (e a) (L x) = L (shift (ι a) x) := by
    funext y
    change x (ι (y * e a) * t * b) = x (ι y * t * b * ι a)
    rw [map_mul, mul_assoc (ι y) (ι (e a)) t, he a, mul_assoc (ι y * t) b (ι a), h.eq]
    simp only [mul_assoc]
  constructor
  · intro a ha
    exact (move _ (hb.1 a ha)).trans (congrArg L (hk a ha))
  · intro i
    change (∑ j, w i j • shift (e (r i j)) (L x)) = val i • L x
    simp_rw [fun j => move _ (hb.2 i j)]
    simpa only [map_sum, map_smul] using congrArg L (hw i)

end Spherical

namespace Spherical

/-- Averaging over a finite family of twists fixes the restriction because
all the twisting characters are trivial on the embedded subgroup. -/
theorem average_lift {G D : Type} [Group G] [Group D] (ι : D →* G)
    (M : Submodule ℂ (G → ℂ)) (y : G → ℂ) (hy : y ∈ M)
    (Y : Type) [Group Y] [Fintype Y] (μ : Y →* (G →* ℂˣ))
    (htriv : ∀ u a, μ u (ι a) = 1)
    (hm : ∀ u, ∀ x ∈ M, (fun g => (μ u g : ℂ) * x g) ∈ M) :
    ∃ x ∈ M, (∀ u g, (μ u g : ℂ) * x g = x g) ∧
      ∀ a, x (ι a) = y (ι a) := by
  let z (u : Y) (g : G) : ℂ := (μ u g : ℂ) * y g
  let F : G → ℂ := ∑ u, z u
  have stable_sum (u : Y) (g : G) : (μ u g : ℂ) * F g = F g := by
    simp only [F, Finset.sum_apply, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun v _ => ?_).trans
      (Equiv.sum_comp (Equiv.mulLeft u) (fun v => z v g))
    change (μ u g : ℂ) * z v g = z (u * v) g
    simp only [z, map_mul, MonoidHom.mul_apply, Units.val_mul, mul_assoc]
  have hf : F ∈ M := M.sum_mem fun u _ => hm u y hy
  refine ⟨(Fintype.card Y : ℂ)⁻¹ • F, M.smul_mem _ hf, ?_, ?_⟩
  · intro u g
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, stable_sum]
  · intro a
    have hn : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [F, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, z, htriv, Units.val_one,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

end Spherical

namespace Spherical

section

variable {D : Type} [Group D]

/-- Zorn applies to stable subspaces missing the cyclic generator. The supremum
of a nonempty chain is its union, so it still misses the generator. -/
private theorem maximal_avoiding (f : D → ℂ) (hn : f ≠ 0) :
    ∃ L : Submodule ℂ (D → ℂ), L ≤ cyc f ∧ stable L ∧ f ∉ L ∧
      ∀ R, L ≤ R → R ≤ cyc f → stable R → f ∉ R → R ≤ L := by
  let S := {L : Submodule ℂ (D → ℂ) | L ≤ cyc f ∧ stable L ∧ f ∉ L}
  have hbot : (⊥ : Submodule ℂ (D → ℂ)) ∈ S := by
    refine ⟨bot_le, ?_, fun hf => hn ((Submodule.mem_bot ℂ).mp hf)⟩
    intro x hx a
    obtain rfl := (Submodule.mem_bot ℂ).mp hx
    exact (Submodule.mem_bot ℂ).mpr rfl
  have hchain (c : Set (Submodule ℂ (D → ℂ))) (hc : c ⊆ S)
      (hd : IsChain (· ≤ ·) c) (Y : Submodule ℂ (D → ℂ)) (hY : Y ∈ c) :
      ∃ R ∈ S, ∀ Z ∈ c, Z ≤ R := by
    have hu (x : D → ℂ) : x ∈ sSup c ↔ ∃ Z ∈ c, x ∈ Z :=
      Submodule.mem_sSup_of_directed ⟨Y, hY⟩ hd.directedOn
    refine ⟨sSup c, ⟨sSup_le (fun _ hZ => (hc hZ).1), ?_, ?_⟩, fun _ hZ => le_sSup hZ⟩
    · intro x hx a
      obtain ⟨Z, hZ, hxZ⟩ := (hu x).mp hx
      exact (hu _).mpr ⟨Z, hZ, (hc hZ).2.1 x hxZ a⟩
    · intro hf
      obtain ⟨Z, hZ, hfZ⟩ := (hu f).mp hf
      exact (hc hZ).2.2 hfZ
  obtain ⟨L, _, hL⟩ := zorn_le_nonempty₀ S hchain ⊥ hbot
  exact ⟨L, hL.1.1, hL.1.2.1, hL.1.2.2,
    fun _ hle hR hs hf => hL.2 ⟨hR, hs, hf⟩ hle⟩

private theorem shift_span_le {z : D → ℂ} {R : Submodule ℂ (D → ℂ)}
    (hs : stable R) (hz : z ∈ R) : cyc z ≤ R := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact hs z hz a

private theorem stable_sum {L R : Submodule ℂ (D → ℂ)}
    (hL : stable L) (hR : stable R) : stable (L ⊔ R) := by
  intro x hx a
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_, hL u hu a, _, hR v hv a, rfl⟩

end

/-- A relation in a direct sum holds separately in each component. -/
private theorem right_component {D : Type} {L T : Submodule ℂ (D → ℂ)}
    (hd : L ⊓ T = ⊥) {u v x z : D → ℂ}
    (hu : u ∈ L) (hv : v ∈ T) (hx : x ∈ L) (hz : z ∈ T)
    (he : u + v = x + z) : v = z := by
  have hsub : v - z = x - u := sub_eq_sub_iff_add_eq_add.mpr ((add_comm v u).trans he)
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp (disjoint_iff.mpr hd) _ _ (T.sub_mem hv hz)
  rw [hsub]
  exact L.sub_mem hx hu

/-- Project the generator onto a stable complement of a maximal subspace
missing it. The projection retains every weighted translation relation. -/
theorem simple_cyclic {D I : Type} [Group D] (K : Subgroup D) (m : I → ℕ)
    (r : ∀ i, Fin (m i) → D) (w : ∀ i, Fin (m i) → ℂ) (val : I → ℂ)
    (e : D ≃* D) (f : D → ℂ) (hs : split f) (hn : f ≠ 0)
    (hk : ∀ a ∈ K, shift (e a) f = f)
    (hw : ∀ i, ∑ j, w i j • shift (e (r i j)) f = val i • f) :
    ∃ z ∈ cyc f, z ≠ 0 ∧ (∀ a ∈ K, shift (e a) z = z) ∧
      (∀ i, ∑ j, w i j • shift (e (r i j)) z = val i • z) ∧
      ∀ R, R ≤ cyc z → stable R → R = ⊥ ∨ R = cyc z := by
  obtain ⟨L, hL, hLs, hfL, hmax⟩ := maximal_avoiding f hn
  obtain ⟨T, hTs, hsum, hd⟩ := hs L hL hLs
  have hT : T ≤ cyc f := hsum ▸ le_sup_right
  have hf : f ∈ L ⊔ T := by
    rw [hsum]
    exact Submodule.subset_span ⟨1, by funext a; simp [shift]⟩
  obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.mp hf
  refine ⟨z, hT hz, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hfL
    rwa [← hxz, h0, add_zero]
  · intro a ha
    apply right_component hd (hLs x hx (e a)) (hTs z hz (e a)) hx hz
    change shift (e a) (x + z) = x + z
    rw [hxz, hk a ha]
  · intro i
    have hsums (P : Submodule ℂ (D → ℂ)) (hp : stable P) (u : D → ℂ) (hu : u ∈ P) :
        (∑ j, w i j • shift (e (r i j)) u) ∈ P :=
      P.sum_mem fun j _ => P.smul_mem _ (hp u hu _)
    apply right_component hd (hsums L hLs x hx) (hsums T hTs z hz)
      (L.smul_mem (val i) hx) (T.smul_mem (val i) hz)
    have hshift (a : D) : shift a (x + z) = shift a x + shift a z := rfl
    have he := hw i
    rw [← hxz] at he
    simpa only [hshift, smul_add, Finset.sum_add_distrib] using he
  · intro R hR hRs
    have hRT := hR.trans (shift_span_le hTs hz)
    -- If L + R contains the generator, uniqueness forces z into R.
    -- Otherwise maximality puts R in both complementary spaces.
    by_cases hgen : f ∈ L ⊔ R
    · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hgen
      have hev := right_component hd hx hz hu (hRT hv) (hxz.trans huv.symm)
      exact Or.inr (le_antisymm hR (shift_span_le hRs (hev.symm ▸ hv)))
    · have hsup := hmax (L ⊔ R) le_sup_left (sup_le hL (hRT.trans hT))
        (stable_sum hLs hRs) hgen
      exact Or.inl (eq_bot_iff.mpr ((le_inf (le_sup_right.trans hsup) hRT).trans hd.le))

end Spherical

namespace Spherical

/-- A prescribed simultaneous eigenspace for part of a commuting family
contains a common eigenvector for the full family whenever it is nonzero.
The index types need not be finite. -/
theorem extend_joint_eigen {V E I : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : E → Module.End ℂ V)
    (comm : ∀ x a b, A a (A b x) = A b (A a x))
    (s : I → E) (val : I → ℂ) (f : V) (hn : f ≠ 0)
    (hf : ∀ i, A (s i) f = val i • f) :
    ∃ x : V, x ≠ 0 ∧ (∀ i, A (s i) x = val i • x) ∧
      ∃ u : E → ℂ, ∀ a, A a x = u a • x := by
  let S := ⨅ i, (A (s i)).eigenspace (val i)
  have memS (x : V) : x ∈ S ↔ ∀ i, A (s i) x = val i • x := by
    simp only [S, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hnS := (Submodule.ne_bot_iff S).mpr ⟨f, (memS f).mpr hf, hn⟩
  have stableS : ∀ x ∈ S, ∀ a, A a x ∈ S := by
    intro x hx a
    refine (memS _).mpr (fun i => ?_)
    rw [comm x (s i) a, (memS x).mp hx i, map_smul]
  let family := {L : Submodule ℂ V | L ≤ S ∧ L ≠ ⊥ ∧ ∀ x ∈ L, ∀ a, A a x ∈ L}
  obtain ⟨L, ⟨hle, hnL, stableL⟩, hmin⟩ :=
    wellFounded_lt.has_min family ⟨S, le_rfl, hnS, stableS⟩
  let : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hnL
  have scalar (a : E) : ∃ c : ℂ, ∀ x ∈ L, A a x = c • x := by
    let B : Module.End ℂ L := (A a).restrict (fun x hx => stableL x hx a)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue B
    let T := L ⊓ (A a).eigenspace c
    have hnT : T ≠ ⊥ := by
      obtain ⟨y, hy, hny⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hc)
      refine (Submodule.ne_bot_iff T).mpr ⟨y.val, ⟨y.property, ?_⟩, mt Submodule.coe_eq_zero.mp hny⟩
      exact Module.End.mem_eigenspace_iff.mpr
        (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy))
    have stableT : ∀ x ∈ T, ∀ b, A b x ∈ T := by
      intro x hx b
      refine ⟨stableL x hx.1 b, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm x a b, Module.End.mem_eigenspace_iff.mp hx.2, map_smul]
    have ht : T ≤ L := inf_le_left
    have he : T = L := by
      by_contra hne
      exact hmin T ⟨ht.trans hle, hnT, stableT⟩ (lt_of_le_of_ne ht hne)
    refine ⟨c, fun x hx => ?_⟩
    have hxT : x ∈ T := he.symm ▸ hx
    exact Module.End.mem_eigenspace_iff.mp hxT.2
  choose u hu using scalar
  obtain ⟨x, hx, hnx⟩ := (Submodule.ne_bot_iff L).mp hnL
  exact ⟨x, hnx, (memS x).mp (hle hx), u, fun a => hu a x hx⟩

/-- The prescribed eigenvalues pin down the continuous parameter on a dense set. -/
theorem joint_eigen {D I : Type} [Group D] (n : ℕ) (K : Subgroup D) (m : I → ℕ)
    (r : ∀ i, Fin (m i) → D) (w : ∀ i, Fin (m i) → ℂ) (val : I → ℂ)
    (e : D ≃* D) (f : D → ℂ) (hn : f ≠ 0)
    (hw : ∀ i, ∑ j, w i j • shift (e (r i j)) f = val i • f) :
    ∀ (k Γ E : Type) [Field k] [TopologicalSpace k] [T2Space k]
      [TopologicalSpace Γ] (coef : k ≃+* ℂ)
      (fr : Γ → Prop) (j : Γ → I) (tr : Γ → k)
      (pol : E → MvPolynomial Γ k) (s : I → E)
      (op : E → Module.End ℂ (D → ℂ)) (N : Submodule ℂ (D → ℂ)),
      let eval := fun (a : Γ → k) b => coef (MvPolynomial.eval a (pol b))
      let eig := fun x (u : E → ℂ) => ∀ a, op a x = u a • x
      n = 2 → Dense {g | fr g} → Continuous tr →
      (∀ g, fr g → pol (s (j g)) = MvPolynomial.X g ∧
        val (j g) = coef (tr g)) →
      FiniteDimensional ℂ ↥N → f ∈ N →
      (∀ x ∈ N, ∀ a ∈ K, shift (e a) x = x) →
      (∀ x ∈ N, ∀ i,
        op (s i) x = ∑ l, w i l • shift (e (r i l)) x) →
      (∀ x ∈ N, ∀ a, op a x ∈ N ∧
        ∀ b, op a (op b x) = op b (op a x)) →
      (∀ x ∈ N, x ≠ 0 → ∀ u, eig x u →
        ∃ v : Γ → k, Continuous v ∧ u = eval v) →
      ∃ x ∈ N, x ≠ 0 ∧ eig x (eval tr) ∧
        (∀ a ∈ K, shift (e a) x = x) ∧
        ∀ i, ∑ l, w i l • shift (e (r i l)) x = val i • x := by
  intro k Γ E _ _ _ _ coef fr j tr pol s op N eval eig _ hd htr hfr hdim hf hK hwop hop hparam
  let : FiniteDimensional ℂ N := hdim
  let A (a : E) : Module.End ℂ N := (op a).restrict (fun x hx => (hop x hx a).1)
  have comm (x : N) (a b : E) : A a (A b x) = A b (A a x) :=
    Subtype.ext ((hop x.val x.property a).2 b)
  let F : N := ⟨f, hf⟩
  have hnF : F ≠ 0 := fun hz => hn (congrArg Subtype.val hz)
  have hwF (i : I) : A (s i) F = val i • F :=
    Subtype.ext ((hwop f hf i).trans (hw i))
  obtain ⟨x, hx, hval, u, hu⟩ := extend_joint_eigen A comm s val F hnF hwF
  have hnx : x.val ≠ 0 := mt Submodule.coe_eq_zero.mp hx
  have heig : eig x.val u := fun a => congrArg Subtype.val (hu a)
  have hs (i : I) : op (s i) x.val = val i • x.val := congrArg Subtype.val (hval i)
  obtain ⟨v, hv, heval⟩ := hparam x.val x.property hnx u heig
  have hvt : v = tr := by
    refine Continuous.ext_on hd hv htr ?_
    intro g hg
    obtain ⟨hpoly, hcoef⟩ := hfr g hg
    have heq : u (s (j g)) = val (j g) :=
      smul_left_injective ℂ hnx ((heig _).symm.trans (hs _))
    rw [heval, hcoef] at heq
    dsimp only [eval] at heq
    rw [hpoly, MvPolynomial.eval_X] at heq
    exact coef.injective heq
  rw [hvt] at heval
  exact ⟨x.val, x.property, hnx, heval ▸ heig, hK x.val x.property,
    fun i => (hwop x.val x.property i).symm.trans (hs i)⟩

end Spherical

theorem Conjectures.LanglandsBridges.ProjectiveStandardAndPermittedSphericalLevels : (by
  classical
  exact
    ∀ (n : ℕ) (X G D C Z : Type) [Group G] [Group D] [CommGroup C]
      [Fintype Z] [Nonempty Z] (U : Set X) (d : X → ℤ)
      (ι : D →* G) (J Q B : Subgroup G) (K : Subgroup D)
      (det : G →* C) (χ : Z → C →* ℂˣ)
      (M : Submodule ℂ (G → ℂ)) (P : Module.End ℂ (G → ℂ))
      (I : Type) (place : I → X) (m : I → ℕ)
      (r : ∀ i, Fin (m i) → D) (w : ∀ i, Fin (m i) → ℂ) (val : I → ℂ)
      (V : X → Type) [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
      (base : ∀ v, V v) (A : ∀ v, G → Module.End ℂ (V v))
      (η : X → G → ℂˣ) (W : ∀ v, V v → (Fin n → ℤ) → ℂ)
      (pack : (∀ v, V v) → G → ℂ)
      (wh : (D → ℂ) →ₗ[ℂ] ℂ),
      let shift := fun {H : Type} [Group H] (u : H) (x : H → ℂ) =>
        fun a => x (a*u)
      let twist := fun z (x : G → ℂ) => fun g => (χ z (det g) : ℂ) * x g
      let self := fun z => ∀ x ∈ M, twist z x ∈ M
      let tail := fun y : ∀ v, V v => ∀ᶠ v in Filter.cofinite, y v = base v
      let test := fun i (y : V (place i)) =>
        ∑ j, w i j • A (place i) (ι (r i j)) y
      let ok := fun v (y : V v) =>
        (∀ a : ℤ, W v y (fun _ => a) ≠ 0) ∧
        (∀ j ∈ J, A v j y = (η v j : ℂ) • y)
      let cyc := fun x : D → ℂ =>
        Submodule.span ℂ (Set.range fun a => shift a x)
      let stable := fun Y : Submodule ℂ (D → ℂ) =>
        ∀ x ∈ Y, ∀ a, shift a x ∈ Y
      let split := fun f : D → ℂ => ∀ L, L ≤ cyc f → stable L →
        ∃ T, stable T ∧ L ⊔ T = cyc f ∧ L ⊓ T = ⊥
      (2 ≤ n) →
      (∀ᶠ v in Filter.cofinite, d v = 0) →
      (∀ v ∈ U, ∃ y, W v y 0 = 1 ∧ ∀ j ∈ J, A v j y = (η v j : ℂ) • y) →
      (∀ v ∉ U, (∃ y, W v y 0 ≠ 0) ∧ ∀ j ∈ J, A v j = 1 ∧ η v j = 1) →
      (∀ v y a, W v y 0 ≠ 0 → W v y (fun _ => a) ≠ 0) →
      (∀ᶠ v in Filter.cofinite, W v (base v) 0 = 1 ∧
        ∀ j ∈ J, A v j (base v) = (η v j : ℂ) • base v) →
      (∀ i, place i ∈ U) →
      (∀ i y, ok (place i) y → test i y = val i • y) →
      (∀ y, tail y → pack y ∈ M) →
      (∀ y, tail y → ∀ j ∈ J, shift j (pack y) = pack (fun v => A v j (y v))) →
      (∀ y, tail y → ∀ c : X → ℂˣ, (∀ᶠ v in Filter.cofinite, c v = 1) →
        ∃ b : ℂˣ, pack (fun v => (c v : ℂ) • y v) = (b : ℂ) • pack y) →
      (∀ j ∈ J, ∀ᶠ v in Filter.cofinite, η v j = 1) →
      (∀ a ∈ K, ι a ∈ J ∧ ∀ v, η v (ι a) = 1) →
      (∀ y, tail y → ∀ i,
        ∃ l : V (place i) →ₗ[ℂ] (G → ℂ), l (y (place i)) = pack y ∧
          ∀ j, l (A (place i) (ι (r i j)) (y (place i))) = shift (ι (r i j)) (pack y)) →
      (∀ y, tail y → ∀ a : X → Fin n → ℤ,
        (∀ᶠ v in Filter.cofinite, a v = 0) → (∀ v, ∑ j, a v j = 0) →
        let z := fun v => W v (y v) (fun j =>
          (2 * ((n : ℤ) - 1 - (j.val : ℤ))) * d v + a v j)
        ∃ (h : D) (F : Finset X), (∀ v ∉ F, z v = 1) ∧
          wh (fun b => pack y (ι (b*h))) = ∏ v ∈ F, z v) →
      (∃ z, χ z = 1) →
      (∀ g, (g ≠ 1 → ∑ z, (χ z g : ℂ) = 0)) →
      (∀ a, det (ι a) = 1) →
      (∀ g t, det g = det t → ∃ q ∈ Q, ∃ a : D, ∃ b ∈ B, ∃ j ∈ J,
        g = q * ι a * t * b * j) →
      (∀ x ∈ M, ∀ q ∈ Q, ∀ g, x (q*g) ≠ 0 → x g ≠ 0) →
      (∀ x ∈ M, ∀ g, shift g x ∈ M ∧ split (fun a => x (ι a * g))) →
      (∀ x ∈ M, P x = x ∧ ∀ z, ¬ self z → P (twist z x) = 0) →
      (∀ b ∈ B, (∀ a ∈ K, Commute b (ι a)) ∧ ∀ i j, Commute b (ι (r i j))) →
      ∃ y, tail y ∧ (∀ v, ok v (y v)) ∧
        (∃ h : D, wh (fun a => pack y (ι (a*h))) ≠ 0) ∧
        ∀ (t : G) (e : D ≃* D), (∀ a, ι (e a) * t = t * ι a) →
          (∀ z, (self z → χ z (det t) = 1)) →
          ∃ b ∈ B,
            let f := fun a => pack y (ι a * t * b)
            f ≠ 0 ∧ (∀ a ∈ K, shift (e a) f = f) ∧
              (∀ i, ∑ j, w i j • shift (e (r i j)) f = val i • f) ∧
              (∃ z ∈ cyc f, z ≠ 0 ∧ (∀ a ∈ K, shift (e a) z = z) ∧
                (∀ i, ∑ j, w i j • shift (e (r i j)) z = val i • z) ∧
                ∀ R, R ≤ cyc z → stable R → R = ⊥ ∨ R = cyc z) ∧
              (∀ (Y : Type) [Group Y] [Fintype Y] (μ : Y →* (G →* ℂˣ)),
                (∀ u a, μ u (ι a) = 1) →
                (∀ u, ∀ x ∈ M, (fun g => (μ u g : ℂ) * x g) ∈ M) →
                ∃ x ∈ M, (∀ u g, (μ u g : ℂ) * x g = x g) ∧
                  ∀ a, x (ι a) = f a) ∧
              ∀ (k Γ E : Type) [Field k] [TopologicalSpace k] [T2Space k]
                [TopologicalSpace Γ] (coef : k ≃+* ℂ)
                (fr : Γ → Prop) (j : Γ → I) (tr : Γ → k)
                (pol : E → MvPolynomial Γ k) (s : I → E)
                (op : E → Module.End ℂ (D → ℂ)) (N : Submodule ℂ (D → ℂ)),
                let eval := fun (a : Γ → k) b => coef (MvPolynomial.eval a (pol b))
                let eig := fun x (u : E → ℂ) => ∀ a, op a x = u a • x
                n = 2 → Dense {g | fr g} → Continuous tr →
                (∀ g, fr g → pol (s (j g)) = MvPolynomial.X g ∧
                  val (j g) = coef (tr g)) →
                FiniteDimensional ℂ ↥N → f ∈ N →
                (∀ x ∈ N, ∀ a ∈ K, shift (e a) x = x) →
                (∀ x ∈ N, ∀ i,
                  op (s i) x = ∑ l, w i l • shift (e (r i l)) x) →
                (∀ x ∈ N, ∀ a, op a x ∈ N ∧
                  ∀ b, op a (op b x) = op b (op a x)) →
                (∀ x ∈ N, x ≠ 0 → ∀ u, eig x u →
                  ∃ v : Γ → k, Continuous v ∧ u = eval v) →
                ∃ x ∈ N, x ≠ 0 ∧ eig x (eval tr) ∧
                  (∀ a ∈ K, shift (e a) x = x) ∧
                  ∀ i, ∑ l, w i l • shift (e (r i l)) x = val i • x) := by
  classical
  intro n X G D C Z _ _ _ _ _ U d ι J Q B K det χ M P I place m r w val V _ _
    base A η W pack wh shift twist self tail test ok cyc stable split
    hn hd hin hout hconst hbase _ htest hmem hshift hscale hη hK hl hwh
    htriv hsum hdet hfactor hq hsplit hP hbcomm
  obtain ⟨y, hy, hok, hwhnz, _, hM, hJ, hfix, heig⟩ :=
    Spherical.choose_local n X G D U d ι J K M I place m r w val V base A η W pack wh
      hn hd hin hout hconst hbase htest hmem hshift hscale hη hK hl hwh
  refine ⟨y, hy, hok, hwhnz, ?_⟩
  have horig : ∃ u, det u = 1 ∧ pack y u ≠ 0 := by
    obtain ⟨h, hh⟩ := hwhnz
    by_contra! hz
    apply hh
    rw [show (fun a => pack y (ι (a*h))) = 0 from funext fun a => hz _ (hdet _), map_zero]
  intro t e he ht
  have hs := Spherical.on_fiber det χ M P (pack y) hM horig t htriv hsum hP ht
  obtain ⟨b, hb, hf⟩ := Spherical.choose_translate ι J Q B det M (pack y) t hM hJ hs hfactor hq
  refine ⟨b, hb, ?_⟩
  intro f
  obtain ⟨hk, hw⟩ :=
    Spherical.restrict_action ι t b e he (pack y) K m r w val (hbcomm b hb) hfix heig
  obtain ⟨hM', hs'⟩ := hsplit (pack y) hM (t*b)
  have hsf : split f := by simpa only [f, mul_assoc] using hs'
  refine ⟨hf, hk, hw, Spherical.simple_cyclic K m r w val e f hsf hf hk hw, ?_,
    Spherical.joint_eigen n K m r w val e f hf hw⟩
  intro Y _ _ μ hμ hμM
  obtain ⟨x, hx, hfixed, hres⟩ :=
    Spherical.average_lift ι M (shift (t*b) (pack y)) hM' Y μ hμ hμM
  refine ⟨x, hx, hfixed, fun a => ?_⟩
  rw [hres]
  change pack y (ι a * (t*b)) = pack y (ι a * t * b)
  rw [mul_assoc]
