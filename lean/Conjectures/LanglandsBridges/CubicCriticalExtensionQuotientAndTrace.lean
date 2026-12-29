import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

private theorem cq_fiber {k M O S U E : Type} [CommRing k]
    [AddCommGroup M] [Module k M] [AddCommGroup O] [Module k O]
    [AddCommGroup S] [Module k S] [AddCommGroup U] [Module k U]
    [AddCommGroup E] [Module k E]
    (L : M →ₗ[k] O) (s : O →ₗ[k] M) (i : S →ₗ[k] M)
    (t : M →ₗ[k] U) (ev : S →ₗ[k] U) (δ : U →ₗ[k] E)
    (hs : ∀ o, L (s o) = o) (hi : LinearMap.range i = LinearMap.ker L)
    (ht : t.comp i = ev) (hδ : LinearMap.ker δ = LinearMap.range ev)
    (o o' : O) (z z' : U) :
    δ (z - t (s o)) = δ (z' - t (s o')) ↔ ∃ m : M, o' = o + L m ∧ z' = z + t m := by
  have hti (w : S) : t (i w) = ev w := DFunLike.congr_fun ht w
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hδ, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    have hw0 : L (i w) = 0 := by
      rw [← LinearMap.mem_ker, ← hi]
      exact LinearMap.mem_range_self i w
    refine ⟨s o' - s o - i w, ?_, ?_⟩
    · rw [map_sub, map_sub, hs, hs, hw0]
      abel
    · rw [map_sub, map_sub, hti, hw]
      abel
  · rintro ⟨m, ho, hz⟩
    have hm : s o' - s o - m ∈ LinearMap.range i := by
      rw [hi, LinearMap.mem_ker, map_sub, map_sub, hs, hs, ho]
      abel
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hm
    refine ⟨w, ?_⟩
    rw [← hti, hw, map_sub, map_sub, hz]
    abel
private theorem cq_build {k M O S U E : Type} [CommRing k]
    [AddCommGroup M] [Module k M] [AddCommGroup O] [Module k O]
    [AddCommGroup S] [Module k S] [AddCommGroup U] [Module k U]
    [AddCommGroup E] [Module k E]
    (L : M →ₗ[k] O) (s : O →ₗ[k] M) (i : S →ₗ[k] M)
    (t : M →ₗ[k] U) (ev : S →ₗ[k] U) (δ : U →ₗ[k] E)
    (hs : ∀ o, L (s o) = o) (hi : LinearMap.range i = LinearMap.ker L)
    (ht : t.comp i = ev) (hδ : LinearMap.ker δ = LinearMap.range ev)
    (b : E →ₗ[k] k) (a : E) (hb : LinearMap.range δ = LinearMap.ker b) (ha : b a = 1) :
    ∃ f : k × O × U →ₗ[k] E, Function.Surjective f ∧
      (∀ r o z, f (r,o,z) = r • a + δ (z - t (s o))) ∧
      (∀ r o z, b (f (r,o,z)) = r) ∧
      (∀ r o z r' o' z', f (r,o,z) = f (r',o',z') ↔
        r' = r ∧ ∃ m : M, o' = o + L m ∧ z' = z + t m) := by
  let f : k × O × U →ₗ[k] E :=
    { toFun := fun x => x.1 • a + δ (x.2.2 - t (s x.2.1))
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, map_sub]
        abel
      map_smul' := by
        intro r x
        change (r * x.1) • a + δ (r • x.2.2 - t (s (r • x.2.1))) =
          r • (x.1 • a + δ (x.2.2 - t (s x.2.1)))
        rw [map_smul, map_smul, ← smul_sub, map_smul, smul_add, mul_smul] }
  have ff (r : k) (o : O) (z : U) : f (r,o,z) = r • a + δ (z - t (s o)) := rfl
  have bz (z : U) : b (δ z) = 0 := by
    rw [← LinearMap.mem_ker, ← hb]
    exact LinearMap.mem_range_self δ z
  have bf (r : k) (o : O) (z : U) : b (f (r,o,z)) = r := by
    rw [ff, map_add, map_smul, ha, bz, add_zero, smul_eq_mul, mul_one]
  refine ⟨f, ?_, ff, bf, ?_⟩
  · intro e
    have he : e - b e • a ∈ LinearMap.range δ := by
      rw [hb, LinearMap.mem_ker, map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self]
    obtain ⟨z,hz⟩ := LinearMap.mem_range.mp he
    exact ⟨(b e, 0, z), by rw [ff, map_zero, map_zero, sub_zero, hz]; abel⟩
  · intro r o z r' o' z'
    constructor
    · intro h
      have hr := congrArg b h
      rw [bf, bf] at hr
      subst r'
      rw [ff, ff, add_right_inj] at h
      exact ⟨rfl,(cq_fiber L s i t ev δ hs hi ht hδ o o' z z').mp h⟩
    · rintro ⟨rfl,hm⟩
      rw [ff, ff, (cq_fiber L s i t ev δ hs hi ht hδ o o' z z').mpr hm]

private theorem cq_ker {k S J K E F : Type} [CommRing k]
    [AddCommGroup S] [Module k S] [AddCommGroup J] [Module k J]
    [AddCommGroup K] [Module k K] [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F]
    (ev : S →ₗ[k] J × K) (δ : J × K →ₗ[k] E) (ε : J →ₗ[k] F)
    (b : E →ₗ[k] k) (c : F →ₗ[k] k) (p : E →ₗ[k] F)
    (hd : LinearMap.ker δ = LinearMap.range ev)
    (hb : LinearMap.range δ = LinearMap.ker b)
    (he : LinearMap.ker ε = LinearMap.range ((LinearMap.fst k J K).comp ev))
    (hp : ∀ z, p (δ z) = ε z.1) (hc : c.comp p = b) :
    LinearMap.ker p = LinearMap.range (δ.comp (LinearMap.inr k J K)) := by
  apply le_antisymm
  · intro x hx
    have hpx := LinearMap.mem_ker.mp hx
    have hxδ : x ∈ LinearMap.range δ := by
      rw [hb, LinearMap.mem_ker, ← hc, LinearMap.comp_apply, hpx, map_zero]
    obtain ⟨z, rfl⟩ := hxδ
    have hz : z.1 ∈ LinearMap.range ((LinearMap.fst k J K).comp ev) := by
      rw [← he, LinearMap.mem_ker]
      exact (hp z).symm.trans hpx
    obtain ⟨a, ha⟩ := hz
    change (ev a).1 = z.1 at ha
    have hz₀ : δ (ev a) = 0 := by
      rw [← LinearMap.mem_ker, hd]
      exact ⟨a, rfl⟩
    have hr : (0, z.2 - (ev a).2) = z - ev a := by
      apply Prod.ext
      · change (0 : J) = z.1 - (ev a).1
        rw [ha, sub_self]
      · rfl
    refine ⟨z.2 - (ev a).2, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.inr_apply, hr, map_sub, hz₀, sub_zero]
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inr_apply, hp]
    exact map_zero ε

private theorem cq_quot {k S J F : Type} [CommRing k]
    [AddCommGroup S] [Module k S] [AddCommGroup J] [Module k J]
    [AddCommGroup F] [Module k F]
    (evD : S →ₗ[k] J) (ε : J →ₗ[k] F) (c : F →ₗ[k] k) (u : F)
    (he : LinearMap.ker ε = LinearMap.range evD)
    (hc : LinearMap.range ε = LinearMap.ker c) (hu : c u = 1) :
    (let Q := J ⧸ LinearMap.range evD
     let mk := (LinearMap.range evD).mkQ
     ∃ w : Q →ₗ[k] F, Function.Injective w ∧ (∀ j, w (mk j) = ε j) ∧
       (∀ y : k, ∀ x : F, (c x = -(y ^ 2) ↔ ∃! q : Q, x = (-(y ^ 2)) • u + w q))) := by
  intro Q mk
  let w : Q →ₗ[k] F := (LinearMap.range evD).liftQ ε he.ge
  have hw : Function.Injective w :=
    LinearMap.ker_eq_bot.mp ((LinearMap.range evD).ker_liftQ_eq_bot ε he.ge he.le)
  have hr : LinearMap.range w = LinearMap.ker c :=
    ((LinearMap.range evD).range_liftQ ε he.ge).trans hc
  refine ⟨w, hw, fun _ => rfl, ?_⟩
  intro y x
  constructor
  · intro hx
    have ht : x - (-(y ^ 2)) • u ∈ LinearMap.range w := by
      rw [hr, LinearMap.mem_ker, map_sub, map_smul, hu, smul_eq_mul, mul_one, hx, sub_self]
    obtain ⟨q, hq⟩ := ht
    have heq : x = (-(y ^ 2)) • u + w q := by
      rw [hq, add_comm, sub_add_cancel]
    refine ⟨q, heq, ?_⟩
    intro q' hq'
    exact hw (add_left_cancel (hq'.symm.trans heq))
  · rintro ⟨q, hq, _⟩
    have hzero : w q ∈ LinearMap.ker c := by
      rw [← hr]
      exact ⟨q, rfl⟩
    rw [hq, map_add, map_smul, hu, smul_eq_mul, mul_one, LinearMap.mem_ker.mp hzero, add_zero]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.CubicCriticalExtensionQuotientAndTrace : (by
  classical
  exact
    ∀ (k M O S J K E F : Type) [CommRing k]
      [AddCommGroup M] [Module k M] [AddCommGroup O] [Module k O]
      [AddCommGroup S] [Module k S] [AddCommGroup J] [Module k J]
      [AddCommGroup K] [Module k K] [AddCommGroup E] [Module k E]
      [AddCommGroup F] [Module k F]
      (L : M →ₗ[k] O) (s : O →ₗ[k] M) (i : S →ₗ[k] M)
      (t : M →ₗ[k] J × K) (ev : S →ₗ[k] J × K)
      (δ : J × K →ₗ[k] E) (ε : J →ₗ[k] F)
      (b : E →ₗ[k] k) (c : F →ₗ[k] k) (p : E →ₗ[k] F),
      let evD := (LinearMap.fst k J K).comp ev
      (∀ o, L (s o) = o) → LinearMap.range i = LinearMap.ker L →
      t.comp i = ev →
      LinearMap.ker δ = LinearMap.range ev →
      LinearMap.range δ = LinearMap.ker b →
      Function.Surjective b →
      LinearMap.ker ε = LinearMap.range evD →
      LinearMap.range ε = LinearMap.ker c →
      Function.Surjective c →
      (∀ z, p (δ z) = ε z.1) → c.comp p = b →
      let Q := J ⧸ LinearMap.range evD
      let mk := (LinearMap.range evD).mkQ
      ∀ a : E, (b a = 1 →
        ∃ (f : k × O × (J × K) →ₗ[k] E) (g : k × O × J →ₗ[k] F)
          (w : Q →ₗ[k] F),
          Function.Surjective f ∧ Function.Surjective g ∧
          Function.Surjective p ∧
          (∀ r o z, f (r, o, z) = r • a + δ (z - t (s o))) ∧
          (∀ r o j, g (r, o, j) = r • p a + ε (j - (t (s o)).1)) ∧
          (∀ r o z, b (f (r, o, z)) = r ∧
            p (f (r, o, z)) = g (r, o, z.1)) ∧
          (∀ r o j, c (g (r, o, j)) = r) ∧
          (∀ r o z r' o' z',
            (f (r, o, z) = f (r', o', z') ↔
              r' = r ∧ ∃ m : M, o' = o + L m ∧ z' = z + t m)) ∧
          (∀ r o j r' o' j',
            (g (r, o, j) = g (r', o', j') ↔
              r' = r ∧ ∃ m : M, o' = o + L m ∧ j' = j + (t m).1)) ∧
          LinearMap.ker p = LinearMap.range (δ.comp (LinearMap.inr k J K)) ∧
          Function.Injective w ∧ (∀ j, w (mk j) = ε j) ∧
          (∀ y : k, ∀ x : F,
            (c x = -(y ^ 2) ↔ ∃! q : Q, x = (-(y ^ 2)) • p a + w q)))) := by
  classical
  intro k M O S J K E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L s i t ev δ ε b c p evD
    hs hi ht hd hb _ he hc _ hp hcp Q mk a ha
  have hpa : c (p a) = 1 := (DFunLike.congr_fun hcp a).trans ha
  let T := (LinearMap.fst k J K).comp t
  have hT : T.comp i = evD := by
    change (LinearMap.fst k J K).comp (t.comp i) = _
    rw [ht]
  obtain ⟨f,hf,ff,bf,ef⟩ := cq_build L s i t ev δ hs hi ht hd b a hb ha
  obtain ⟨g,hg,gg,cg,eg⟩ := cq_build L s i T evD ε hs hi hT he c (p a) hc hpa
  obtain ⟨w,hw,hw',hw''⟩ := cq_quot evD ε c (p a) he hc hpa
  have pf (r : k) (o : O) (z : J × K) : p (f (r,o,z)) = g (r,o,z.1) := by
    rw [ff, gg, map_add, map_smul, hp]
    rfl
  refine ⟨f,g,w,hf,hg,?_,ff,gg,fun r o z => ⟨bf r o z,pf r o z⟩,cg,ef,eg,
    cq_ker ev δ ε b c p hd hb he hp hcp,hw,hw',hw''⟩
  intro x
  obtain ⟨⟨r,o,j⟩,hx⟩ := hg x
  exact ⟨f (r,o,j,0), (pf r o (j,0)).trans hx⟩
