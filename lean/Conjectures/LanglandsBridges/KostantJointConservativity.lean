import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.Basic

private theorem kj_bij {k : Type*} [Field k] {m r a b : ℕ}
    (f : (Fin m → k) →ₗ[k] (Fin r → k))
    (hm : m = a + Module.finrank k ↥(LinearMap.range f))
    (hr : r = Module.finrank k ↥(LinearMap.range f) + b) :
    Function.Bijective f ↔ a = 0 ∧ b = 0 := by
  have hker : Module.finrank k ↥(LinearMap.ker f) = a := by
    have h := f.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact Nat.add_left_cancel (h.trans (hm.trans (Nat.add_comm a _)))
  have hinj : Function.Injective f ↔ a = 0 := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, hker]
  have hsurj : Function.Surjective f ↔ b = 0 := by
    constructor
    · intro h
      have hfull : Module.finrank k ↥(LinearMap.range f) = r := by
        rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_pi, Fintype.card_fin]
      exact Nat.add_left_cancel ((hfull.trans hr).symm.trans (Nat.add_zero _).symm)
    · intro hb
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi, Fintype.card_fin]
      simpa only [hb, Nat.add_zero] using hr.symm
  exact and_congr hinj hsurj

private theorem kj_scalar {k : Type*} [Field k] {n : ℕ} (hn : n = 1)
    (f : (Fin n → k) →ₗ[k] (Fin n → k)) :
    ∃! c : k, f = c • (LinearMap.id : (Fin n → k) →ₗ[k] (Fin n → k)) := by
  subst n
  let v : Fin 1 → k := fun _ => 1
  refine ⟨f v 0, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    have hx : x = x 0 • v := by
      funext i
      change x i = x 0 * 1
      rw [Fin.eq_zero i, mul_one]
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    calc
      f x = f (x 0 • v) := congrArg f hx
      _ = x 0 • f v := map_smul f _ _
      _ = f v 0 • x := by
        funext i
        change x 0 * f v i = f v 0 * x i
        rw [Fin.eq_zero i, mul_comm]
  · intro c hc
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply]
    change c = c * 1
    exact (mul_one c).symm
set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.KostantJointConservativity : (by
  classical
  exact
    ∀ (k C X L V W S A Φ : Type*) [Field k] [AddCommGroup A]
      (g : ℕ) (y : X) (q : L) (M : C → C → Type*)
      [∀ i j, AddCommGroup (M i j)] [∀ i j, Module k (M i j)]
      (one : ∀ i, M i i) (K I Q : ∀ i j, M i j → C)
      (n : C → ℕ)
      (w : ∀ i j, M i j →ₗ[k] ((Fin (n i) → k) →ₗ[k] (Fin (n j) → k)))
      (H : V → C → C)
      (h : ∀ v i j, M i j →ₗ[k] M (H v i) (H v j))
      (ss : C → Set Φ) (detect : C → X → Set W)
      (occ : W → List S → Set V) (a : W → A) (b : S → A)
      (d : C → X → L → V → ℕ) (E : Set C) (dim : V → ℕ),
      let Z := fun i => one i = 0
      let rank := fun {m r : ℕ} (f : (Fin m → k) →ₗ[k] (Fin r → k)) =>
        Module.finrank k ↥(LinearMap.range f)
      let test := fun v i j => (w (H v i) (H v j)).comp (h v i j)
      let good := fun u (t : List S) => t.length ≤ 4 * g + 2 ∧ a u + (t.map b).sum = 0
      (∀ i, (Z i → n i = 0) ∧ w i i (one i) = LinearMap.id) →
      (∀ i j f, (Z (I i j f) ↔ f = 0) ∧
        rank (w i j f) = n (I i j f) ∧
        n i = n (K i j f) + n (I i j f) ∧ n j = n (I i j f) + n (Q i j f)) →
      (∀ v i, h v i i (one i) = one (H v i)) →
      (∀ v i j f, n (K (H v i) (H v j) (h v i j f)) = n (H v (K i j f)) ∧
        n (I (H v i) (H v j) (h v i j f)) = n (H v (I i j f)) ∧
        n (Q (H v i) (H v j) (h v i j f)) = n (H v (Q i j f))) →
      (∀ i, (¬ Z i → (ss i).Nonempty)) →
      (∀ i, ((ss i).Nonempty → ∀ x, (detect i x).Nonempty)) →
      (∀ i, ((ss i).Nonempty → ∀ x z u, (u ∈ detect i x →
        ∃ (t : List S) (v : V), good u t ∧ v ∈ occ u t ∧ 0 < d i x z v))) →
      (∀ i v, d i y q v = n (H v i)) →
      (∀ i, (i ∈ E → ∀ v, n (H v i) = dim v * n i)) →
      (∀ i, (¬ Z i → ∀ x z, (detect i x).Nonempty ∧
        ∀ u, (u ∈ detect i x → ∃ t v, good u t ∧ v ∈ occ u t ∧ 0 < d i x z v))) ∧
      (∀ v i j f, rank (test v i j f) = n (H v (I i j f)) ∧
        n (H v i) = n (H v (K i j f)) + rank (test v i j f) ∧
        n (H v j) = rank (test v i j f) + n (H v (Q i j f))) ∧
      (∀ i j (f r : M i j), ((∀ v, test v i j f = test v i j r) ↔ f = r)) ∧
      (∀ i j f, ((∀ v, Function.Bijective (test v i j f)) ↔ Z (K i j f) ∧ Z (Q i j f))) ∧
      (∀ i, (i ∈ E → (n i = 0 ↔ Z i))) ∧
      (∀ i j (f r : M i j), (I i j (f - r) ∈ E → (w i j f = w i j r ↔ f = r))) ∧
      (∀ i j f, (K i j f ∈ E → Q i j f ∈ E →
        (Function.Bijective (w i j f) ↔ Z (K i j f) ∧ Z (Q i j f)))) ∧
      (∀ i, (i ∈ E → n i = 1 →
        ¬ Z i ∧
        (∀ j (f : M j i), (j ∈ E → Z (K j i f) → Q j i f ∈ E → Z j ∨ Z (Q j i f))) ∧
        (∀ f : M i i, ((∀ c : k, I i i (f - c • one i) ∈ E) →
          ∃! c : k, f = c • one i))))) := by
  classical
  intro k C X L V W S A Φ _ _ g y q M _ _ one K I Q n w H h ss detect occ a b d E dim
    Z rank test good h0 hi hid htrans hss hdet hocc hd hE
  have hz (i : C) : (∀ v, n (H v i) = 0) ↔ Z i := by
    constructor
    · intro hv
      by_contra hne
      obtain ⟨u, hu⟩ := hdet i (hss i hne) y
      obtain ⟨t, v, _, _, hv'⟩ := hocc i (hss i hne) y q u hu
      rw [hd, hv] at hv'
      exact (Nat.lt_irrefl _ hv')
    · intro hzi v
      apply (h0 _).1
      change one (H v i) = 0
      change one i = 0 at hzi
      rw [← hid, hzi, map_zero]
  have hze (i : C) (hei : i ∈ E) : n i = 0 ↔ Z i := by
    refine ⟨fun hn => (hz i).mp ?_, (h0 i).1⟩
    intro v
    rw [hE i hei, hn, mul_zero]
  have ht (v : V) (i j : C) (f : M i j) :
      rank (test v i j f) = n (H v (I i j f)) ∧
      n (H v i) = n (H v (K i j f)) + rank (test v i j f) ∧
      n (H v j) = rank (test v i j f) + n (H v (Q i j f)) := by
    obtain ⟨_, hr, hu, hv⟩ := hi _ _ (h v i j f)
    obtain ⟨hk, hm, hq⟩ := htrans v i j f
    rw [hk, ← hr] at hu
    rw [hq, ← hr] at hv
    exact ⟨hr.trans hm, hu, hv⟩
  have hw (i j : C) (f r : M i j) (he : I i j (f - r) ∈ E) :
      w i j f = w i j r ↔ f = r := by
    refine ⟨fun heq => ?_, by rintro rfl; rfl⟩
    apply sub_eq_zero.mp
    apply (hi _ _ _).1.mp
    apply (hze _ he).mp
    rw [← (hi _ _ _).2.1, map_sub, heq, sub_self]
    simp [rank]
  refine ⟨fun i hn x z => ⟨hdet i (hss i hn) x, hocc i (hss i hn) x z⟩,
    ht, ?_, ?_, hze, hw, ?_, ?_⟩
  · intro i j f r
    refine ⟨fun heq => ?_, by rintro rfl; exact fun _ => rfl⟩
    apply sub_eq_zero.mp
    apply (hi _ _ _).1.mp
    apply (hz _).mp
    intro v
    rw [← (ht v _ _ _).1, map_sub, heq, sub_self]
    simp [rank]
  · intro i j f
    have hb v := kj_bij (test v i j f) (ht v i j f).2.1 (ht v i j f).2.2
    exact ⟨fun Hf => ⟨(hz _).mp fun v => ((hb v).mp (Hf v)).1,
      (hz _).mp fun v => ((hb v).mp (Hf v)).2⟩,
      fun Hf v => (hb v).mpr ⟨(hz _).mpr Hf.1 v, (hz _).mpr Hf.2 v⟩⟩
  · intro i j f hk hq
    obtain ⟨_, hr, hu, hv⟩ := hi i j f
    rw [← hr] at hu hv
    exact (kj_bij (w i j f) hu hv).trans (and_congr (hze _ hk) (hze _ hq))
  · intro i hei hn
    refine ⟨fun hzi => Nat.zero_ne_one (((h0 i).1 hzi).symm.trans hn), ?_, ?_⟩
    · intro j f hej hk hq
      obtain ⟨_, _, hu, hv⟩ := hi j i f
      have hzk := (h0 _).1 hk
      rw [← hze j hej, ← hze _ hq]
      omega
    · intro f he
      obtain ⟨c,hc,hu⟩ := kj_scalar hn (w i i f)
      refine ⟨c, (hw i i f (c • one i) (he c)).mp ?_, ?_⟩
      · rw [map_smul, (h0 i).2, hc]
      · intro c' hc'
        apply hu
        rw [hc', map_smul, (h0 i).2]
