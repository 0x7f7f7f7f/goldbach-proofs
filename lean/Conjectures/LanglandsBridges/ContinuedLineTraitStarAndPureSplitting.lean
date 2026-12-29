import Mathlib

namespace TraitCut

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
variable {W : Type} [AddCommGroup W] [Module k W]

lemma ev (T : R →ₐ[k] Module.End k W) {a b c : R}
    (h : a * b = c) (x : W) : T a (T b x) = T c x := by
  rw [← mul_apply_eq_comp, ← map_mul, h]

lemma detect (T : R →ₐ[k] Module.End k W) {x a p u v : R}
    (ha : a * a = a) (hx : x * p = p) (hp : u * p = v) (hv : v * a = v)
    (iu : Set.InjOn (T u) {y | T x y = y}) (iv : Set.InjOn (T v) {y | T a y = y})
    (hr : ∀ y, T x y = y → ∃ z, T v z = T u y) :
    Set.BijOn (T p) {y | T a y = y} {y | T x y = y} := by
  refine ⟨fun y _ => ev T hx y, ?_, ?_⟩
  · intro y hy z hz h
    exact iv hy hz (by rw [← ev T hp y, ← ev T hp z, h])
  · intro y hy
    obtain ⟨z,hz⟩ := hr y hy
    refine ⟨T a z, ev T ha z, iu (ev T hx (T a z)) hy ?_⟩
    rw [ev T hp, ev T hv, hz]

lemma split {C I F : Type} [AddCommGroup C] [Module k C]
    [AddCommGroup I] [Module k I] [AddCommGroup F] [Module k F]
    (r : C →ₗ[k] I) (d : I →ₗ[k] F) (hr : Function.Injective r)
    (hex : r.range = d.ker) (hd : Function.Surjective d) :
    ∃ e : I ≃ₗ[k] (C × F), (∀ x, e (r x) = (x,0)) ∧ (∀ z, (e z).2 = d z) := by
  obtain ⟨l, hl⟩ := r.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hr)
  have h (x : C) : l (r x) = x := LinearMap.congr_fun hl x
  have h0 (x : C) : d (r x) = 0 := by
    rw [← LinearMap.mem_ker, ← hex]
    exact ⟨x,rfl⟩
  have bij : Function.Bijective (l.prod d) := by
    constructor
    · intro x y e
      have hdxy : x - y ∈ d.ker := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congrArg Prod.snd e
      rw [← hex] at hdxy
      obtain ⟨z,hz⟩ := hdxy
      have hz0 : z = 0 := by
        rw [← h z, hz, map_sub, sub_eq_zero]
        exact congrArg Prod.fst e
      exact sub_eq_zero.mp (hz.symm.trans (by rw [hz0,map_zero]))
    · rintro ⟨x,y⟩
      obtain ⟨z,hz⟩ := hd y
      refine ⟨r (x - l z) + z, ?_⟩
      change (l (_ + z), d (_ + z)) = (x,y)
      rw [map_add, map_add, h, h0, hz, sub_add_cancel, zero_add]
  refine ⟨LinearEquiv.ofBijective _ bij, fun x => ?_, fun z => rfl⟩
  change (l (r x), d (r x)) = (x,0)
  rw [h, h0]

end TraitCut

theorem Conjectures.LanglandsBridges.ContinuedLineTraitStarAndPureSplitting : (by
  classical
  exact
    ∀ (k R : Type) [Field k] [CharZero k] [Ring R] [Algebra k R]
      (U V : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
      (G : R →ₐ[k] Module.End k U) (S : R →ₐ[k] Module.End k V),
      let hom := fun a b f : R => b * f * a = f
      let iso := fun a b f : R =>
        hom a b f ∧ ∃ g : R, hom b a g ∧ g * f = a ∧ f * g = b
      let test := fun {W : Type} [AddCommGroup W] [Module k W]
        (T : R →ₐ[k] Module.End k W) (a b f : R) =>
          Set.BijOn (T f) {v | T a v = v} {v | T b v = v}
      (∀ a b f : R, (a*a = a → b*b = b → hom a b f →
        test G a b f → test S a b f → iso a b f)) →
      ∀ (x a b c q u v i j d : R),
        (∀ e ∈ [x,a,b,c,q], e * e = e) →
        hom x b u → hom a b v → hom c x i → hom c a j → hom b q d →
        u * i = v * j → d * u = 0 →
        (∀ t : R, (hom a b t → d * t = 0 → ∃ p : R, hom a x p ∧ u * p = t)) →
        (∀ t : R, (hom a q t → S t = 0 → t = 0)) →
        (∀ t : R, (hom c a t → G t = 0 → t = 0)) →
        test G x b u → test G a b v →
        Set.InjOn (S v) {y | S a y = y} →
        Set.InjOn (S u) {y | S x y = y} →
        Set.range (S u) = Set.range (S v) →
        (∃ p : R, iso a x p ∧ u * p = v ∧ p * j = i) ∧
        ∀ (C I F : ℤ → Type)
          [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
          [∀ n, AddCommGroup (I n)] [∀ n, Module k (I n)]
          [∀ n, AddCommGroup (F n)] [∀ n, Module k (F n)]
          (r : ∀ n, C n →ₗ[k] I n) (s : ∀ n, I n →ₗ[k] V)
          (w : ∀ n, C n →ₗ[k] V) (bd : ∀ n, I n →ₗ[k] F (n+1))
          (f : ∀ n, F (n+1) →ₗ[k] C (n+1)),
          (∀ n, Function.Injective (w n) ∧ (s n).comp (r n) = w n) →
          (∀ n, LinearMap.range (r n) = LinearMap.ker (bd n)) →
          (∀ n, LinearMap.range (bd n) = LinearMap.ker (f n)) →
          (∀ n, LinearMap.range (f n) = LinearMap.ker (r (n+1))) →
          ∀ n, ∃ e : I n ≃ₗ[k] (C n × F (n+1)),
            (∀ y, e (r n y) = (y,0)) ∧ (∀ z, (e z).2 = bd n z)) := by
  classical
  intro k R _ _ _ _ U V _ _ _ _ G S hom iso test htest x a b c q u v i j d
    hid hu hv hi hj h dcom hd hfactor hS hG hGu hGv hSv hSu hR
  have ha := hid a (by simp)
  have hx := hid x (by simp)
  have hc := hid c (by simp)
  have hq := hid q (by simp)
  have ends (l r y : R) (hl : l * l = l) (hr : r * r = r) (he : hom l r y) :
      r * y = y ∧ y * l = y := by
    change r * y * l = y at he
    constructor
    · calc
        r * y = r * (r * y * l) := congrArg (r * ·) he.symm
        _ = y := by rw [← mul_assoc, ← mul_assoc, hr, he]
    · calc
        y * l = r * y * l * l := congrArg (· * l) he.symm
        _ = y := by rw [mul_assoc, hl, he]
  have hb := hid b (by simp)
  obtain ⟨qd,_⟩ := ends _ _ _ hb hq h
  obtain ⟨_,va⟩ := ends _ _ _ ha hb hv
  have dv : d * v = 0 := by
    apply hS
    · change q * (d * v) * a = _
      rw [← mul_assoc, qd, mul_assoc, va]
    · apply LinearMap.ext
      intro y
      have hy : S v y ∈ Set.range (S u) := by rw [hR]; exact ⟨y,rfl⟩
      obtain ⟨z,hz⟩ := hy
      rw [map_mul, mul_apply_eq_comp, ← hz, TraitCut.ev S hd, map_zero]
      rfl
  obtain ⟨p,hp,e⟩ := hfactor v hv dv
  have xp := (ends _ _ _ ha hx hp).1
  have ip : iso a x p := by
    apply htest a x p ha hx hp
    · apply TraitCut.detect G ha xp e va hGu.2.1 hGv.2.1
      intro y hy
      obtain ⟨z,_,hz⟩ := hGv.2.2 (hGu.1 hy)
      exact ⟨z,hz⟩
    · apply TraitCut.detect S ha xp e va hSu hSv
      intro y _
      change S u y ∈ Set.range (S v)
      rw [← hR]
      exact ⟨y,rfl⟩
  constructor
  · refine ⟨p,ip,e,?_⟩
    obtain ⟨g,hg,gp,pg⟩ := ip.2
    obtain ⟨ag,_⟩ := ends _ _ _ hx ha hg
    obtain ⟨xi,ic⟩ := ends _ _ _ hc hx hi
    have eq : g * i = j := by
      apply sub_eq_zero.mp
      apply hG
      · change a * (g * i - j) * c = g * i - j
        change a * j * c = j at hj
        rw [mul_sub,sub_mul,hj,← mul_assoc,ag,mul_assoc,ic]
      · have gi : G (p * j) = G i := by
          apply LinearMap.ext
          intro y
          apply hGu.2.1
          · exact TraitCut.ev G (show x * (p * j) = p * j by rw [← mul_assoc,xp]) y
          · exact TraitCut.ev G xi y
          · rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
              ← mul_assoc, e, dcom]
        have aj := (ends _ _ _ hc ha hj).1
        rw [map_sub, sub_eq_zero, map_mul, ← gi, ← map_mul, ← mul_assoc, gp, aj]
    rw [← eq, ← mul_assoc, pg, xi]
  · intro C I F _ _ _ _ _ _ r s w bd f hw hr hb' hf n
    have inj (m : ℤ) : Function.Injective (r m) := by
      intro y z eq
      apply (hw m).1
      rw [← (hw m).2, LinearMap.comp_apply, LinearMap.comp_apply, eq]
    apply TraitCut.split (r n) (bd n) (inj n) (hr n)
    rw [← LinearMap.range_eq_top, hb', LinearMap.ker_eq_top, ← LinearMap.range_eq_bot,
      hf, LinearMap.ker_eq_bot]
    exact inj _
