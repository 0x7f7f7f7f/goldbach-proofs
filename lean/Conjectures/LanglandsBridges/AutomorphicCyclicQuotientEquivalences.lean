import Mathlib

section
namespace CycLift

variable {A R B U X : Type} [AddCommGroup A] [Module ℂ A] [Ring R] [Algebra ℂ R]
  [CommRing B] [Algebra ℂ B]

def BT (Bu : U → Subalgebra ℂ B) (s : Finset U) :=
  Algebra.adjoin ℂ {b : B | ∃ u ∈ s, b ∈ Bu u}

variable (ρ : R →ₐ[ℂ] Module.End ℂ A)

def localHyp (T : B →ₗ[ℂ] R) (e : R) (Bu : Subalgebra ℂ B)
    (M D : Subalgebra ℂ R) (h : R) (t : B → R) :=
  h ∈ M ∧ h * h = h ∧ h * e = e ∧ e * h = e ∧
  (∃ a ∈ D, e = h * a) ∧
  (∀ b ∈ Bu, t b ∈ M ∧ h * t b * h = t b ∧ t b * e = T b * e) ∧
  (∀ a ∈ M, ∃ b ∈ Bu, h * a * h = t b) ∧
  (∀ a ∈ M, ∀ d ∈ D, a * d = d * a) ∧
  (∀ a ∈ M, ∀ b ∈ M, h * a * h * b * h = h * b * h * a * h) ∧
  (∀ r (x y : A), (ρ r x, ρ r y) ∈
    Submodule.span ℂ {z : A × A | ∃ a ∈ M, ∃ d ∈ D,
      z = (ρ (a * d) x, ρ (a * d) y)})

def cyc (x : A) := Submodule.span ℂ (Set.range fun r => ρ r x)
def stable (W : Submodule ℂ A) := ∀ r x, x ∈ W → ρ r x ∈ W
def simpQ (W N : Submodule ℂ A) :=
  N ≤ W ∧ stable ρ W ∧ stable ρ N ∧
  ∀ x ∈ W, x ∉ N → ∀ y ∈ W, ∃ r, ρ r x - y ∈ N

variable (T : B →ₗ[ℂ] R) (χ : B →ₐ[ℂ] ℂ)

def rel (x : A) := Submodule.span ℂ {z : A |
  ∃ (r : R) (b : B), χ b = 0 ∧ z = ρ (r * T b) x}
def orbit (v : A) := Submodule.span ℂ (Set.range fun b => ρ (T b) v)
def ann (v : A) (b : B) := ρ (T b) v = 0 → χ b = 0
def eig (v : A) := ∃ x ∈ orbit ρ T v, x ≠ 0 ∧ ∀ b, ρ (T b) x = χ b • x
def sep (f : A →ₗ[ℂ] (X → ℂ)) (e : R) (v : A) :=
  ∃ F : A →ₗ[ℂ] ℂ, F v = 1 ∧ (∀ x ∈ rel ρ T χ v, F x = 0) ∧
    ∃ (s : Finset X) (a : X → ℂ), ∀ x : A, F x = ∑ z ∈ s, a z * f (ρ e x) z
def factor (Bu : Subalgebra ℂ B) (M D : Subalgebra ℂ R) (t : B → R)
    (v : A) (N : Submodule ℂ A) :=
  (∀ b ∈ Bu, ρ (t b) v - χ b • v ∈ N) ∧
  (∀ a ∈ M, ρ a v ∉ N → ∃ b ∈ M, ρ b (ρ a v) - v ∈ N) ∧
  (∀ n (a d : Fin n → R), (∀ i, a i ∈ M ∧ d i ∈ D) →
    LinearIndependent ℂ (fun i => N.mkQ (ρ (d i) v)) →
    (∑ i, ρ (a i * d i) v) ∈ N → ∀ i, ρ (a i) v ∈ N)
end CycLift
end

section
namespace CycLift

variable {A R B : Type} [AddCommGroup A] [Module ℂ A] [Ring R] [Algebra ℂ R]
  [CommRing B] [Algebra ℂ B] (ρ : R →ₐ[ℂ] Module.End ℂ A)

theorem cyc_mem (x y : A) : y ∈ cyc ρ x ↔ ∃ r, ρ r x = y := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hz
    | zero => exact ⟨0,by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨r,rfl⟩ := hz
      obtain ⟨s,rfl⟩ := hw
      exact ⟨r+s,by simp⟩
    | smul c w _ hw =>
      obtain ⟨r,rfl⟩ := hw
      exact ⟨c • r,by simp⟩
  · exact fun h => Submodule.subset_span h

theorem cyc_self (v : A) : v ∈ cyc ρ v := (cyc_mem ρ v v).mpr ⟨1,by simp⟩

theorem cyc_stable (v : A) : stable ρ (cyc ρ v) := by
  intro r x hx
  obtain ⟨s,rfl⟩ := (cyc_mem ρ v x).mp hx
  exact (cyc_mem ρ _ _).mpr ⟨r*s,by rw [map_mul]; rfl⟩

theorem cyc_min {v : A} {N : Submodule ℂ A} (hs : stable ρ N)
    (hv : v ∈ N) : cyc ρ v ≤ N := by
  intro w hw
  obtain ⟨r,rfl⟩ := (cyc_mem ρ v w).mp hw
  exact hs r v hv

theorem rel_props (T : B →ₗ[ℂ] R) (χ : B →ₐ[ℂ] ℂ) (v : A) :
    rel ρ T χ v ≤ cyc ρ v ∧ stable ρ (rel ρ T χ v) := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,b,_,rfl⟩
    exact (cyc_mem ρ _ _).mpr ⟨_,rfl⟩
  intro r x hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨s,b,hb,rfl⟩
    exact Submodule.subset_span ⟨r*s,b,hb,by rw [mul_assoc,map_mul ρ r]; rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem make_simple (v : A) (P : Submodule ℂ A) (hp : P ≤ cyc ρ v)
    (hs : stable ρ P) (hv : v ∉ P) :
    ∃ N : Submodule ℂ A, P ≤ N ∧ v ∉ N ∧ simpQ ρ (cyc ρ v) N := by
  let s := {N : Submodule ℂ A | N ≤ cyc ρ v ∧ stable ρ N ∧ v ∉ N}
  have chain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ Y ∈ c, ∃ W ∈ s, ∀ Z ∈ c, Z ≤ W := by
    intro c hc hchain Y hY
    have mem (w : A) := Submodule.mem_sSup_of_directed (z := w) ⟨Y,hY⟩ hchain.directedOn
    refine ⟨sSup c, ⟨sSup_le (fun N hN => (hc hN).1),?_,?_⟩,fun _ h => le_sSup h⟩
    · intro r w hw
      obtain ⟨N,hN,h⟩ := (mem w).mp hw
      exact (mem _).mpr ⟨N,hN,(hc hN).2.1 r w h⟩
    · intro h
      obtain ⟨N,hN,h⟩ := (mem v).mp h
      exact (hc hN).2.2 h
  obtain ⟨N,hPN,⟨hn,hns,hnv⟩,hmax⟩ := zorn_le_nonempty₀ s chain P ⟨hp,hs,hv⟩
  refine ⟨N,hPN,hnv,hn,cyc_stable ρ v,hns,?_⟩
  intro x hx hxN y hy
  have stab : stable ρ (cyc ρ x ⊔ N) := by
    intro r w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,cyc_stable ρ x r a ha,_,hns r b hb,rfl⟩
  have hm : v ∈ cyc ρ x ⊔ N := by
    by_contra h
    have le := hmax (show cyc ρ x ⊔ N ∈ s from
      ⟨sup_le (cyc_min ρ (cyc_stable ρ v) hx) hn,stab,h⟩) le_sup_right
    exact hxN (le (Submodule.mem_sup_left (cyc_self ρ x)))
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (cyc_min ρ stab hm hy)
  obtain ⟨r,rfl⟩ := (cyc_mem ρ x a).mp ha
  exact ⟨r,by rw [sub_add_cancel_left]; exact N.neg_mem hb⟩

end CycLift
end

section
namespace CycLift

variable {A R B U : Type} [AddCommGroup A] [Module ℂ A] [Ring R] [Algebra ℂ R]
  [CommRing B] [Algebra ℂ B]

private theorem center_product (ρ : R →ₐ[ℂ] Module.End ℂ A) (T : B →ₗ[ℂ] R)
    (e : R) (Bu : Subalgebra ℂ B) (M D : Subalgebra ℂ R) (h : R) (t : B → R)
    (hc : ∀ b, T b * e = e * T b) (hl : localHyp ρ T e Bu M D h t)
    {b : B} (hb : b ∈ Bu) {a d : R} (ha : a ∈ M) (hd : d ∈ D) :
    Commute (T b) (e * (a*d) * e) := by
  obtain ⟨hh, hid, _, _, ⟨c,hcD,he⟩, ht, _, hmd, hcorner, _⟩ := hl
  obtain ⟨htM, hth, hte⟩ := ht b hb
  have hlt : h * t b = t b := by
    calc
      h * t b = h * (h * t b * h) := by rw [hth]
      _ = t b := by rw [← mul_assoc, ← mul_assoc, hid, hth]
  have hrt : t b * h = t b := by simpa only [hlt] using hth
  have htc : Commute (t b) (h*a*h) := by
    have hc' := hcorner _ htM _ ha
    rw [hth, mul_assoc (h*a*h), hrt] at hc'
    change t b * (h*a*h) = h*a*h*t b
    rw [← mul_assoc, ← mul_assoc, hrt, hc']
  have hte' : Commute (t b) e :=
    he.symm ▸ (show Commute (t b) (h*c) from
      (show Commute (t b) h from hrt.trans hlt.symm).mul_right (hmd _ htM _ hcD))
  have hsep : e * (a*d) * e = (h*a*h) * (c*d*c) := by
    have hm (x y z w : R) (hy : y ∈ D) (hz : z ∈ M) :
        x*y*(z*w) = x*z*(y*w) := by
      rw [mul_assoc, ← mul_assoc y z, ← hmd _ hz _ hy, mul_assoc z, mul_assoc]
    rw [he, hm h c a d hcD ha, hm (h*a) (c*d) h c (D.mul_mem hcD hd) hh]
  have hcomm : Commute (t b) (e*(a*d)*e) := by
    rw [hsep]
    exact htc.mul_right (hmd _ htM _ (D.mul_mem (D.mul_mem hcD hd) hcD))
  have het : e*T b = e*t b := by rw [← hc, ← hte, hte'.eq]
  calc
    T b * (e*(a*d)*e) = t b * (e*(a*d)*e) := by
      rw [← mul_assoc, ← mul_assoc, ← hte]
      simp only [mul_assoc]
    _ = (e*(a*d)*e) * t b := hcomm.eq
    _ = (e*(a*d)*e) * T b := by rw [mul_assoc, ← het, ← mul_assoc]

private theorem center_local (ρ : R →ₐ[ℂ] Module.End ℂ A) (T : B →ₗ[ℂ] R)
    (e : R) (Bu : Subalgebra ℂ B) (M D : Subalgebra ℂ R) (h : R) (t : B → R)
    (hc : ∀ b, T b * e = e * T b) (hl : localHyp ρ T e Bu M D h t)
    {b : B} (hb : b ∈ Bu) (r : R) : Commute (ρ (T b)) (ρ (e*r*e)) := by
  apply LinearMap.ext
  intro v
  have hr := hl.2.2.2.2.2.2.2.2.2 r (ρ e v) (ρ e (ρ (T b) v))
  have hp : ρ (T b) (ρ e (ρ r (ρ e v))) = ρ e (ρ r (ρ e (ρ (T b) v))) := by
    refine Submodule.span_induction (p := fun z _ => ρ (T b) (ρ e z.1) = ρ e z.2)
      ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a,ha,d,hd,rfl⟩
      have heq := congrArg (fun z : R => ρ z v) (center_product ρ T e Bu M D h t hc hl hb ha hd).eq
      simpa only [map_mul, mul_apply_eq_comp] using heq
    · simp
    · intro x y _ _ hx hy
      simp only [Prod.fst_add, Prod.snd_add, map_add, hx, hy]
    · intro c x _ hx
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, hx]
  simpa only [map_mul, mul_apply_eq_comp] using hp

theorem center (ρ : R →ₐ[ℂ] Module.End ℂ A) (T : B →ₗ[ℂ] R) (e : R)
    (Bu : U → Subalgebra ℂ B) (M D : U → Subalgebra ℂ R) (h : U → R) (t : U → B → R)
    (_he : e*e=e) (hm : ∀ a b, T (a*b)=T a*T b) (h1 : T 1*e=e)
    (hc : ∀ b, T b*e=e*T b) (hgen : ∀ b, ∃ s, b ∈ BT Bu s)
    (hl : ∀ u, localHyp ρ T e (Bu u) (M u) (D u) (h u) (t u)) :
    ∀ (b : B) (r : R), Commute (ρ (T b)) (ρ (e*r*e)) := by
  intro b r
  obtain ⟨s, hs⟩ := hgen b
  unfold BT at hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, _, hu⟩ := hx
    exact center_local ρ T e (Bu u) (M u) (D u) (h u) (t u) hc (hl u) hu r
  | algebraMap c =>
    have ht : Commute (T 1) (e*r*e) := by
      change T 1 * (e*r*e) = (e*r*e) * T 1
      rw [← mul_assoc, ← mul_assoc, h1, mul_assoc (e*r) e, ← hc, h1]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul]
    exact (ht.map ρ).smul_left c
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact hx.add_left hy
  | mul x y _ _ hx hy =>
    rw [hm, map_mul]
    exact hx.mul_left hy

end CycLift
end

section
namespace CycLift
open scoped Classical

variable {A R B X Y Q Z L : Type} [AddCommGroup A] [Module ℂ A]
    [Ring R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    [AddCommGroup Y] [Module ℂ Y]

private noncomputable def samples (f : A →ₗ[ℂ] (X → ℂ)) (s : Finset X) :
    A →ₗ[ℂ] (↥s → ℂ) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp f

private theorem dual_samples (s : Finset X) (φ : (↥s → ℂ) →ₗ[ℂ] ℂ) :
    ∃ a : X → ℂ, ∀ y : ↥s → ℂ, φ y = ∑ i : ↥s, a i.val * y i := by
  let b := Pi.basisFun ℂ ↥s
  let a : X → ℂ := fun i => if h : i ∈ s then φ (b ⟨i,h⟩) else 0
  refine ⟨a,fun y => ?_⟩
  have h := congrArg φ (b.sum_repr y)
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, b, Pi.basisFun_repr, smul_eq_mul, a, i.property, dite_true]
  rw [mul_comm]

private theorem separate_samples (ρ : R →ₐ[ℂ] Module.End ℂ A) (T : B →ₗ[ℂ] R)
    (χ : B →ₐ[ℂ] ℂ) (f : A →ₗ[ℂ] (X → ℂ)) (e : R) (v : A) (s : Finset X)
    (hs : ∀ y ∈ (cyc ρ v).map (ρ e), (∀ z ∈ s, f y z = 0) → y = 0)
    (hr : rel ρ T χ v ≤ cyc ρ v ∧ stable ρ (rel ρ T χ v))
    (hv : ρ e v = v) (hn : v ∉ rel ρ T χ v) : sep ρ T χ f e v := by
  let G := (samples f s).comp (ρ e)
  have hv' : v ∈ cyc ρ v := Submodule.subset_span ⟨e,hv⟩
  have hne : G v ∉ (rel ρ T χ v).map G := by
    rintro ⟨x,hx,he⟩
    have hy : ρ e (x-v) = 0 := by
      refine hs _ ⟨x-v,(cyc ρ v).sub_mem (hr.1 hx) hv',rfl⟩ ?_
      intro z hz
      exact congrFun (show G (x-v) = 0 by rw [map_sub,he,sub_self]) ⟨z,hz⟩
    rw [map_sub, hv, sub_eq_zero] at hy
    exact hn (hy ▸ hr.2 e x hx)
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hne
  let ψ := (φ (G v))⁻¹ • φ
  obtain ⟨a,ha⟩ := dual_samples s ψ
  refine ⟨ψ.comp G,?_,?_,s,a,?_⟩
  · exact inv_mul_cancel₀ hφ
  · intro x hx
    have hz : φ (G x) = 0 := hker ⟨x,hx,rfl⟩
    change (φ (G v))⁻¹ * φ (G x) = 0
    rw [hz,mul_zero]
  · intro x
    rw [Finset.sum_subtype s (p := fun z => z ∈ s) (fun _ => Iff.rfl)]
    exact ha (G x)

private theorem cyc_exists (ρ : R →ₐ[ℂ] Module.End ℂ A) (v : A) (x : A)
    (hx : x ∈ cyc ρ v) : ∃ r, ρ r v = x := by
  have H : cyc ρ v ≤ LinearMap.range ((LinearMap.applyₗ v).comp ρ.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact ⟨r,rfl⟩
  exact H hx



theorem admissible (ρ : R →ₐ[ℂ] Module.End ℂ A) (f : A →ₗ[ℂ] (X → ℂ))
    (p : L → R) (j : L) (ct : Q → A →ₗ[ℂ] Y) (shift : Q → Z → Module.End ℂ Y)
    (allowed : Q → Set (Z → ℂ)) (T : B →ₗ[ℂ] R) (χ : B →ₐ[ℂ] ℂ) :
    let test := fun (m : Q → ℕ) (a : ∀ q, Fin (m q) → Z → ℂ) (x : A) =>
      (∀ q i, a q i ∈ allowed q) ∧
      ∀ q (z : Fin (m q) → Z),
        ((List.ofFn fun i : Fin (m q) =>
          shift q (z i) - a q i (z i) • (1 : Module.End ℂ Y)).prod) (ct q x) = 0
    Function.Injective f →
    (∀ l, p l * p l = p l) →
    (∀ x : A, ∃ m a, test m a x) →
    (∀ q r, ∃ d : Module.End ℂ Y,
      (∀ x, ct q (ρ r x) = d (ct q x)) ∧ ∀ z, d * shift q z = shift q z * d) →
    (∀ m a l, ∃ s : Finset X, ∀ x : A, ρ (p l) x = x → test m a x →
      (∀ z ∈ s, f x z = 0) → x = 0) →
    (∀ v, rel ρ T χ v ≤ cyc ρ v ∧ stable ρ (rel ρ T χ v)) →
    ∀ v, (∀ l, FiniteDimensional ℂ ((cyc ρ v).map (ρ (p l)))) ∧
      (ρ (p j) v = v → v ∉ rel ρ T χ v → sep ρ T χ f (p j) v) := by
  intro test _hf hp htest hshift hsep hrel v
  obtain ⟨m,a,ha,ht⟩ := htest v
  have ho (r : R) : test m a (ρ r v) := by
    refine ⟨ha,?_⟩
    intro q z
    obtain ⟨d,hd,hcomm⟩ := hshift q r
    let l := List.ofFn fun i : Fin (m q) =>
      shift q (z i) - a q i (z i) • (1 : Module.End ℂ Y)
    have hc : Commute d l.prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (show Commute d (shift q (z i)) from hcomm _).sub_right
        ((Commute.one_right d).smul_right _)
    change l.prod (ct q (ρ r v)) = 0
    rw [hd, ← mul_apply_eq_comp, hc.eq.symm, mul_apply_eq_comp]
    have hz : l.prod (ct q v) = 0 := ht q z
    rw [hz,map_zero]
  have hs (l : L) : ∃ s : Finset X, ∀ x ∈ (cyc ρ v).map (ρ (p l)),
      (∀ z ∈ s, f x z = 0) → x = 0 := by
    obtain ⟨s,h⟩ := hsep m a l
    refine ⟨s,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    apply h
    · rw [← mul_apply_eq_comp, ← map_mul, hp]
    · obtain ⟨r,rfl⟩ := cyc_exists ρ v y hy
      rw [← mul_apply_eq_comp, ← map_mul]
      exact ho _
  constructor
  · intro l
    obtain ⟨s,h⟩ := hs l
    apply FiniteDimensional.of_injective ((samples f s).domRestrict _)
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h x.val x.property (fun z hz => congrFun hx ⟨z,hz⟩))
  · obtain ⟨s,h⟩ := hs j
    exact separate_samples ρ T χ f (p j) v s h (hrel v)

end CycLift
end

section
namespace CycLift

variable {A R B : Type} [AddCommGroup A] [Module ℂ A] [Ring R] [Algebra ℂ R]
  [CommRing B] [Algebra ℂ B]

theorem factors (ρ : R →ₐ[ℂ] Module.End ℂ A) (T : B →ₗ[ℂ] R) (χ : B →ₐ[ℂ] ℂ)
    (e : R) (Bu : Subalgebra ℂ B) (M D : Subalgebra ℂ R) (h : R) (t : B → R)
    (v : A) (N : Submodule ℂ A)
    (hl : localHyp ρ T e Bu M D h t) (hv : ρ e v = v)
    (hQ : simpQ ρ (cyc ρ v) N) (hn : v ∉ N) (ht : ∀ b, ρ (T b) v - χ b • v ∈ N) :
    factor ρ χ Bu M D t v N := by
  classical
  obtain ⟨hh, _, hhe, _, _, htB, hcorner, hcomm, _, hdense⟩ := hl
  obtain ⟨_, hw, hs, hsimple⟩ := hQ
  have hmul (a d : R) (w : A) : ρ (a*d) w = ρ a (ρ d w) := by rw [map_mul]; rfl
  have hhv : ρ h v = v := by
    calc
      _ = ρ (h*e) v := by rw [hmul, hv]
      _ = v := by rw [hhe, hv]
  have hvec : v ∈ cyc ρ v := Submodule.subset_span ⟨e,hv⟩
  have hlocal (b : B) (hb : b ∈ Bu) : ρ (t b) v - χ b • v ∈ N := by
    have h := congrArg (fun a => ρ a v) (htB b hb).2.2
    change ρ (t b * e) v = ρ (T b * e) v at h
    rw [hmul, hmul, hv] at h
    rw [h]
    exact ht b
  have hscalar (a : R) (ha : a ∈ M) : ∃ c : ℂ, ρ h (ρ a v) - c • v ∈ N := by
    obtain ⟨b,hb,heq⟩ := hcorner a ha
    refine ⟨χ b, ?_⟩
    have ht' := hlocal b hb
    rw [← heq, hmul, hmul, hhv] at ht'
    exact ht'
  -- Density and simplicity show that the local matrix coefficients detect N.
  have detect (w : A) (hws : w ∈ cyc ρ v)
      (hall : ∀ b ∈ M, ρ h (ρ b w) ∈ N) : w ∈ N := by
    by_contra hne
    obtain ⟨r,hr⟩ := hsimple w hws hne v hvec
    have hspan : (ρ r w, ρ r w) ∈
        (N.comap (ρ h)).comap (LinearMap.fst ℂ A A) := by
      refine (Submodule.span_le.mpr ?_) (hdense r w w)
      rintro _ ⟨a,ha,d,hd,rfl⟩
      change ρ h (ρ (a*d) w) ∈ N
      rw [← hmul, ← mul_assoc, hcomm _ (M.mul_mem hh ha) _ hd, hmul, hmul]
      exact hs d _ (hall a ha)
    change ρ h (ρ r w) ∈ N at hspan
    have hh' := hs h _ hr
    rw [map_sub, hhv] at hh'
    have := N.sub_mem hspan hh'
    rw [sub_sub_cancel] at this
    exact hn this
  refine ⟨hlocal, ?_, ?_⟩
  · intro a ha hna
    have hex : ∃ b ∈ M, ρ h (ρ b (ρ a v)) ∉ N := by
      by_contra! hneg
      exact hna (detect _ (hw a v hvec) hneg)
    obtain ⟨b,hb,hnb⟩ := hex
    obtain ⟨c,hc⟩ := hscalar (b*a) (M.mul_mem hb ha)
    rw [hmul] at hc
    have hcz : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, sub_zero] at hc
      exact hnb hc
    refine ⟨c⁻¹ • (h*b), M.smul_mem (M.mul_mem hh hb) _, ?_⟩
    have hh' := N.smul_mem c⁻¹ hc
    rw [smul_sub, inv_smul_smul₀ hcz] at hh'
    rw [map_smul, LinearMap.smul_apply, hmul]
    exact hh'
  · intro n a d had hli hsum i
    apply detect _ (hw _ v hvec)
    intro b hb
    choose c hc using fun j => hscalar (b*a j) (M.mul_mem hb (had j).1)
    have hterm (j : Fin n) :
        ρ h (ρ b (ρ (a j * d j) v)) - c j • ρ (d j) v ∈ N := by
      have hd := hs (d j) _ (hc j)
      rw [map_sub, map_smul, ← hmul, ← hmul, mul_assoc (d j), ← hcomm _ (M.mul_mem hh
        (M.mul_mem hb (had j).1)) _ (had j).2, mul_assoc, mul_assoc, hmul, hmul] at hd
      exact hd
    have hsub := N.sum_mem (t := Finset.univ) (fun j _ => hterm j)
    rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum] at hsub
    have hzero := N.sub_mem (hs h _ (hs b _ hsum)) hsub
    rw [sub_sub_cancel] at hzero
    have hzero' : N.mkQ (∑ j, c j • ρ (d j) v) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr hzero
    simp only [map_sum, map_smul] at hzero'
    have hci := Fintype.linearIndependent_iff.mp hli c hzero' i
    have hfinal := hc i
    rw [hci, zero_smul, sub_zero, hmul] at hfinal
    exact hfinal

end CycLift
end

section
namespace CycLift

variable {A R B U : Type} [AddCommGroup A] [Module ℂ A] [Ring R] [Algebra ℂ R]
  [CommRing B] [Algebra ℂ B]

private theorem finite_tests {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (Bu : U → Subalgebra ℂ B) (hgen : ∀ b, ∃ s, b ∈ BT Bu s) (g : B →ₗ[ℂ] D) :
    ∃ s, ∀ b, ∃ b' ∈ BT Bu s, g b' = g b := by
  classical
  obtain ⟨t, ht⟩ := (Submodule.FG.of_finite : (LinearMap.range g).FG)
  have loc (y : D) (hy : y ∈ t) : ∃ s, ∃ b ∈ BT Bu s, g b = y := by
    have hm : y ∈ LinearMap.range g := ht ▸ Submodule.subset_span (s := (t : Set D)) hy
    obtain ⟨b, rfl⟩ := hm
    obtain ⟨s, hs⟩ := hgen b
    exact ⟨s, b, hs, rfl⟩
  choose! places hplaces using loc
  let S := t.biUnion places
  have incl : LinearMap.range g ≤ (BT Bu S).toSubmodule.map g := by
    rw [← ht]
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨b, hb, he⟩ := hplaces y hy
    have hle : BT Bu (places y) ≤ BT Bu S := by
      apply Algebra.adjoin_mono
      rintro z ⟨u, hu, hz⟩
      exact ⟨u, Finset.mem_biUnion.mpr ⟨y, hy, hu⟩, hz⟩
    exact ⟨b, hle hb, he⟩
  exact ⟨S, fun b => incl (LinearMap.mem_range_self g b)⟩

theorem uniform (ρ : R →ₐ[ℂ] Module.End ℂ A) (T : B →ₗ[ℂ] R) (χ : B →ₐ[ℂ] ℂ)
    (e : R) (Bu : U → Subalgebra ℂ B) (V : Submodule ℂ A)
    (_hm : ∀ a b, T (a*b) = T a * T b) (hc : ∀ b, T b * e = e * T b)
    (hgen : ∀ b, ∃ s, b ∈ BT Bu s) (hfin : ∀ v, FiniteDimensional ℂ ((cyc ρ v).map (ρ e)))
    (hV : FiniteDimensional ℂ V) (hh : ∀ x ∈ V, ρ e x = x)
    (ht : ∀ s : Finset U, ∃ v ∈ V, ∀ b ∈ BT Bu s, ann ρ T χ v b) :
    ∃ v ∈ V, ∀ b, ann ρ T χ v b := by
  classical
  let basis := Module.finBasis ℂ V
  let I := Fin (Module.finrank ℂ V)
  let W (i : I) := (cyc ρ (basis i).val).map (ρ e)
  have hW (i : I) : FiniteDimensional ℂ (W i) := hfin _
  let ev (i : I) : B →ₗ[ℂ] A :=
    (LinearMap.applyₗ (basis i).val).comp (ρ.toLinearMap.comp T)
  have hev (i : I) (b : B) : ev i b ∈ W i := by
    refine ⟨ρ (T b) (basis i).val, Submodule.subset_span ⟨T b, rfl⟩, ?_⟩
    change ρ e (ρ (T b) (basis i).val) = ρ (T b) (basis i).val
    rw [← mul_apply_eq_comp, ← map_mul, ← hc, map_mul, mul_apply_eq_comp,
      hh _ (basis i).property]
  let g : B →ₗ[ℂ] (ℂ × (∀ i : I, W i)) :=
    χ.toLinearMap.prod (LinearMap.pi fun i => (ev i).codRestrict (W i) (hev i))
  obtain ⟨s, hs⟩ := finite_tests Bu hgen g
  obtain ⟨v, hv, hvann⟩ := ht s
  refine ⟨v, hv, ?_⟩
  intro b hb
  obtain ⟨b', hb', he⟩ := hs b
  have hχ : χ b' = χ b := congrArg Prod.fst he
  have hmap : (ρ (T b')).comp V.subtype = (ρ (T b)).comp V.subtype := by
    apply basis.ext
    intro i
    exact congrArg (fun z : ℂ × (∀ i : I, W i) => (z.2 i).val) he
  rw [← hχ]
  apply hvann b' hb'
  exact (LinearMap.congr_fun hmap ⟨v, hv⟩).trans hb

end CycLift
end

section
namespace CycLift

variable {A R B : Type} [AddCommGroup A] [Module ℂ A] [Ring R] [Algebra ℂ R]
  [CommRing B] [Algebra ℂ B]

private theorem minimalCyclic (π : B →ₗ[ℂ] A) (hfin : FiniteDimensional ℂ ↥(LinearMap.range π))
    (P : B → Prop) (hP : ∃ b, P b) :
    ∃ b, P b ∧ ∀ s, P (s * b) → ∃ d, π (d * (s * b)) = π b := by
  let W := fun b : B => LinearMap.range (π.comp (LinearMap.mul ℂ B |>.flip b))
  obtain ⟨b, hb⟩ := exists_minimalFor_of_wellFoundedLT P
    (fun b => Module.finrank ℂ (W b)) hP
  refine ⟨b, hb.1, ?_⟩
  intro s hs
  have hle : W (s * b) ≤ W b := by
    rintro _ ⟨d, rfl⟩
    exact ⟨d * s, show π (d * s * b) = π (d * (s * b)) by rw [mul_assoc]⟩
  have hle' : W b ≤ LinearMap.range π := by
    rintro _ ⟨d, rfl⟩
    exact ⟨d * b, rfl⟩
  let _ : FiniteDimensional ℂ (W b) := Submodule.finiteDimensional_of_le hle'
  have heq : W (s * b) = W b := Submodule.eq_of_le_of_finrank_le hle (hb.le hs)
  have hm : π b ∈ W (s * b) := by
    rw [heq]
    exact ⟨1, show π (1 * b) = π b by rw [one_mul]⟩
  exact hm

theorem eigen (ρ : R →ₐ[ℂ] Module.End ℂ A) (T : B →ₗ[ℂ] R) (χ : B →ₐ[ℂ] ℂ) (v : A)
    (hm : ∀ a b, T (a*b) = T a*T b) (_hone : ρ (T 1) v = v)
    (hfin : FiniteDimensional ℂ ↥(orbit ρ T v)) (hann : ∀ b, ann ρ T χ v b) :
    eig ρ T χ v := by
  let π : B →ₗ[ℂ] A := (ρ.toLinearMap.comp T).flip v
  have hπ (a b : B) : π (a * b) = ρ (T a) (π b) := by
    change ρ (T (a * b)) v = ρ (T a) (ρ (T b) v)
    rw [hm, map_mul, mul_apply_eq_comp]
  have horb : orbit ρ T v = LinearMap.range π := by
    change Submodule.span ℂ (LinearMap.range π : Set A) = _
    exact Submodule.span_eq _
  rw [horb] at hfin
  obtain ⟨b, hb, hmin⟩ := minimalCyclic π hfin (fun b => χ b ≠ 0) ⟨1, by simp⟩
  have hb' : π b ≠ 0 := fun h => hb (hann b h)
  obtain ⟨c, hc, hmin'⟩ := minimalCyclic π hfin (fun c => π (c * b) ≠ 0)
    ⟨1, by simpa only [one_mul] using hb'⟩
  refine ⟨π (c * b), horb.symm ▸ (show π (c * b) ∈ LinearMap.range π from ⟨_, rfl⟩),
    hc, ?_⟩
  have hkill (s : B) (hs : χ s = 0) : π (s * (c * b)) = 0 := by
    by_contra hne
    obtain ⟨d, hd⟩ := hmin' s (by simpa only [mul_assoc] using hne)
    have hd' : π (d * s * (c * b)) = π (c * b) := by
      calc
        _ = π (d * (s * c) * b) := by rw [mul_assoc d s, mul_assoc d (s * c), mul_assoc s c]
        _ = _ := by rw [mul_comm (d * (s * c)), hπ, hd, mul_comm c b, hπ]
    let a := 1 - d * s
    have ha : χ a = 1 := by simp [a, hs]
    have haz : π (a * (c * b)) = 0 := by
      rw [show a = 1 - d * s from rfl, sub_mul, one_mul, map_sub, hd', sub_self]
    obtain ⟨e, he⟩ := hmin a (by simp [ha, hb])
    apply hc
    calc
      π (c * b) = ρ (T c) (π b) := hπ c b
      _ = ρ (T c) (π (e * (a * b))) := by rw [he]
      _ = π (c * (e * (a * b))) := (hπ _ _).symm
      _ = π (e * (a * (c * b))) := by congr 1; ac_rfl
      _ = 0 := by rw [hπ, haz, map_zero]
  intro s
  have h := hkill (s - χ s • (1 : B)) (by simp)
  rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, hπ, sub_eq_zero] at h
  exact h

end CycLift
end

section
namespace CycLift

variable {A R B : Type} [AddCommGroup A] [Module ℂ A] [Ring R] [Algebra ℂ R]
  [CommRing B] [Algebra ℂ B] (ρ : R →ₐ[ℂ] Module.End ℂ A)
  (T : B →ₗ[ℂ] R) (χ : B →ₐ[ℂ] ℂ)

theorem orbit_value {v x : A} (hx : x ∈ orbit ρ T v) : ∃ a, ρ (T a) v = x := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨b,rfl⟩ := h
    obtain ⟨c,rfl⟩ := k
    exact ⟨b+c,by simp⟩
  | smul a _ _ h =>
    obtain ⟨b,rfl⟩ := h
    exact ⟨a • b,by simp⟩

theorem no_rel (e : R) (v : A)
    (hm : ∀ a b, T (a*b) = T a * T b) (hc : ∀ b, T b * e = e * T b)
    (hcent : ∀ b r, Commute (ρ (T b)) (ρ (e*r*e)))
    (hv : ρ e v = v) (heig : eig ρ T χ v) : v ∉ rel ρ T χ v := by
  obtain ⟨x,hx,hn,he⟩ := heig
  obtain ⟨a,rfl⟩ := orbit_value ρ T hx
  have kill (y : A) (hy : y ∈ rel ρ T χ v) : ρ (T a) (ρ e y) = 0 := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r,b,hb,rfl⟩ := hz
      have hi : ρ e (ρ (r*T b) v) = ρ (e*r*e) (ρ (T b) v) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
          mul_assoc (e*r), ← hc, ← mul_assoc (e*r) (T b) e, mul_assoc e r, map_mul ρ _ e, mul_apply_eq_comp,hv]
      have hcomm : ρ (T a) (ρ (T b) v) = ρ (T b) (ρ (T a) v) := by
        have eq : T a * T b = T b * T a := by rw [← hm, ← hm, mul_comm a b]
        exact DFunLike.congr_fun (show ρ (T a) * ρ (T b) = ρ (T b) * ρ (T a) by
          rw [← map_mul ρ, ← map_mul ρ, eq]) v
      rw [hi, ← mul_apply_eq_comp, (hcent a r).eq, mul_apply_eq_comp, hcomm,
        he, hb, zero_smul, map_zero]
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,map_add,h,k,add_zero]
    | smul c _ _ h => rw [map_smul,map_smul,h,smul_zero]
  intro h
  exact hn (by simpa only [hv] using kill v h)

theorem char_rel (v : A) (hv : ρ (T 1) v = v) (b : B) :
    ρ (T b) v - χ b • v ∈ rel ρ T χ v := by
  apply Submodule.subset_span
  refine ⟨1,b - χ b • (1 : B),by simp,?_⟩
  simp only [one_mul,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hv]

theorem ann_of_sub (v : A) (N : Submodule ℂ A) (hn : v ∉ N)
    (ht : ∀ b, ρ (T b) v - χ b • v ∈ N) :
    ∀ b, ann ρ T χ v b := by
  intro b hb
  by_contra h
  have ht' := ht b
  rw [hb,zero_sub,Submodule.neg_mem_iff] at ht'
  exact hn ((N.smul_mem_iff h).mp ht')

theorem ann_of_pow (v : A) (N : Submodule ℂ A) (hn : v ∉ N)
    (ht : ∀ b, ∃ n : ℕ, 0 < n ∧
      ((ρ (T b) - χ b • (1 : Module.End ℂ A)) ^ n) v ∈ N) :
    ∀ b, ann ρ T χ v b := by
  intro b hb
  by_contra h
  obtain ⟨n,_,hp⟩ := ht b
  have he (m : ℕ) : ((ρ (T b) - χ b • (1 : Module.End ℂ A)) ^ m) v =
      (-χ b)^m • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply,one_apply_eq_self,hb,zero_sub,← neg_smul,smul_smul,pow_succ]
  rw [he] at hp
  exact hn ((N.smul_mem_iff (pow_ne_zero _ (neg_ne_zero.mpr h))).mp hp)

end CycLift
end

theorem Conjectures.LanglandsBridges.AutomorphicCyclicQuotientEquivalences : (by
  classical
  exact
    ∀ (A R B U X Y Q Z L : Type) [AddCommGroup A] [Module ℂ A]
      [Ring R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
      [AddCommGroup Y] [Module ℂ Y] (ρ : R →ₐ[ℂ] Module.End ℂ A)
      (f : A →ₗ[ℂ] (X → ℂ)) (p : L → R) (j : L)
      (ct : Q → A →ₗ[ℂ] Y) (shift : Q → Z → Module.End ℂ Y)
      (allowed : Q → Set (Z → ℂ)) (T : B →ₗ[ℂ] R) (χ : B →ₐ[ℂ] ℂ)
      (Bu : U → Subalgebra ℂ B) (M D : U → Subalgebra ℂ R)
      (h : U → R) (t : U → B → R),
      let e := p j
      let hold := fun x : A => ρ e x = x
      let BT := fun s : Finset U =>
        Algebra.adjoin ℂ {b : B | ∃ u ∈ s, b ∈ Bu u}
      let test := fun (m : Q → ℕ) (a : ∀ q, Fin (m q) → Z → ℂ) (x : A) =>
        (∀ q i, a q i ∈ allowed q) ∧
        ∀ q (z : Fin (m q) → Z),
          ((List.ofFn fun i : Fin (m q) =>
            shift q (z i) - a q i (z i) • (1 : Module.End ℂ Y)).prod) (ct q x) = 0
      Function.Injective f →
      (∀ l, p l * p l = p l) →
      (∀ x : A, ∃ m a, test m a x) →
      (∀ q r, ∃ d : Module.End ℂ Y,
        (∀ x, ct q (ρ r x) = d (ct q x)) ∧ ∀ z, d * shift q z = shift q z * d) →
      (∀ m a l, ∃ s : Finset X, ∀ x : A, ρ (p l) x = x → test m a x →
        (∀ z ∈ s, f x z = 0) → x = 0) →
      (∀ a b, T (a * b) = T a * T b) → T 1 * e = e → (∀ b, T b * e = e * T b) →
      (∀ b, ∃ s : Finset U, b ∈ BT s) →
      (∀ u, h u ∈ M u ∧ h u * h u = h u ∧ h u * e = e ∧ e * h u = e ∧
        (∃ a ∈ D u, e = h u * a) ∧
        (∀ b ∈ Bu u, t u b ∈ M u ∧ h u * t u b * h u = t u b ∧
          t u b * e = T b * e) ∧
        (∀ a ∈ M u, ∃ b ∈ Bu u, h u * a * h u = t u b) ∧
        (∀ a ∈ M u, ∀ d ∈ D u, a * d = d * a) ∧
        (∀ a ∈ M u, ∀ b ∈ M u, h u * a * h u * b * h u = h u * b * h u * a * h u) ∧
        (∀ r (x y : A), (ρ r x, ρ r y) ∈
          Submodule.span ℂ {z : A × A | ∃ a ∈ M u, ∃ d ∈ D u,
            z = (ρ (a * d) x, ρ (a * d) y)})) →
      let cyc := fun x : A => Submodule.span ℂ (Set.range fun r => ρ r x)
      let rel := fun x : A => Submodule.span ℂ {z : A |
        ∃ (r : R) (b : B), χ b = 0 ∧ z = ρ (r * T b) x}
      let stable := fun (W : Submodule ℂ A) => ∀ r x, x ∈ W → ρ r x ∈ W
      let simpQ := fun (W N : Submodule ℂ A) =>
        N ≤ W ∧ stable W ∧ stable N ∧
        ∀ x ∈ W, x ∉ N → ∀ y ∈ W, ∃ r, ρ r x - y ∈ N
      let adm := fun (W N : Submodule ℂ A) =>
        ∀ l, FiniteDimensional ℂ ((W.map (ρ (p l))).map N.mkQ)
      let ann := fun (v : A) (b : B) => ρ (T b) v = 0 → χ b = 0
      let sep := fun v : A => ∃ F : A →ₗ[ℂ] ℂ, F v = 1 ∧
        (∀ x ∈ rel v, F x = 0) ∧
        ∃ (s : Finset X) (a : X → ℂ), ∀ x : A, F x = ∑ z ∈ s, a z * f (ρ e x) z
      let factor := fun (v : A) (N : Submodule ℂ A) (u : U) =>
        (∀ b ∈ Bu u, ρ (t u b) v - χ b • v ∈ N) ∧
        (∀ a ∈ M u, ρ a v ∉ N → ∃ b ∈ M u, ρ b (ρ a v) - v ∈ N) ∧
        (∀ n (a d : Fin n → R), (∀ i, a i ∈ M u ∧ d i ∈ D u) →
          LinearIndependent ℂ (fun i => N.mkQ (ρ (d i) v)) →
          (∑ i, ρ (a i * d i) v) ∈ N → ∀ i, ρ (a i) v ∈ N)
      let irr := fun v : A => ∃ N : Submodule ℂ A,
        simpQ (cyc v) N ∧ adm (cyc v) N ∧ v ∉ N ∧ ρ e v - v ∈ N ∧
        (∀ b, ρ (T b) v - χ b • v ∈ N) ∧ ∀ u, factor v N u
      let eig := fun v : A =>
        ∃ x ∈ Submodule.span ℂ (Set.range fun b => ρ (T b) v),
          x ≠ 0 ∧ ∀ b, ρ (T b) x = χ b • x
      let allFive := fun v : A =>
        (∀ b, ann v b) ∧ v ∉ rel v ∧ sep v ∧ irr v ∧ eig v
      (∀ v, hold v →
        (∀ l, FiniteDimensional ℂ ((cyc v).map (ρ (p l)))) ∧
        adm (cyc v) (rel v) ∧
        (((∀ b, ann v b) ∨ v ∉ rel v ∨ sep v ∨ irr v ∨ eig v) → allFive v) ∧
        (∀ N : Submodule ℂ A, (∀ x ∈ N, hold x) →
          (∀ b x, x ∈ N → ρ (T b) x ∈ N) → v ∉ N →
          (∀ b, ∃ n : ℕ, 0 < n ∧
            ((ρ (T b) - χ b • (1 : Module.End ℂ A)) ^ n) v ∈ N) →
          allFive v)) ∧
      (∀ V : Submodule ℂ A, FiniteDimensional ℂ V → (∀ x ∈ V, hold x) →
        (∀ s : Finset U, ∃ v ∈ V, ∀ b ∈ BT s, ann v b) →
        ∃ v ∈ V, allFive v) ∧
      (∀ (W N : Submodule ℂ A), simpQ W N →
        (∃ x ∈ W, x ∉ N ∧ ρ e x - x ∈ N ∧ ∀ b, ρ (T b) x - χ b • x ∈ N) →
        ∃ v ∈ W, hold v ∧ allFive v)) := by
  classical
  intro A R B U X Y Q Z L _ _ _ _ _ _ _ _ ρ f p j ct shift allowed T χ Bu M D h t
    e hold BT test hf hp htest hshift hsep hm h1 hc hgen hl cyc rel stable simpQ adm ann sep
    factor irr eig allFive
  have hcent := CycLift.center ρ T e Bu M D h t (hp j) hm h1 hc hgen hl
  have hb := CycLift.admissible ρ f p j ct shift allowed T χ hf hp htest hshift hsep
    (CycLift.rel_props ρ T χ)
  have hadm (v : A) (N : Submodule ℂ A) : adm (cyc v) N := by
    intro l
    have : FiniteDimensional ℂ ((cyc v).map (ρ (p l))) := (hb v).1 l
    exact Module.Finite.map ((cyc v).map (ρ (p l))) N.mkQ
  have one (v : A) (hv : hold v) : ρ (T 1) v = v := by
    change ρ e v = v at hv
    calc
      _ = ρ (T 1) (ρ e v) := by rw [hv]
      _ = v := by rw [← mul_apply_eq_comp,← map_mul,h1,hv]
  have toAll (v : A) (hv : hold v) (ha : ∀ b, ann v b) : allFive v := by
    have ho : CycLift.orbit ρ T v ≤ (cyc v).map (ρ e) := by
      intro x hx
      obtain ⟨b,rfl⟩ := CycLift.orbit_value ρ T hx
      refine ⟨_,(CycLift.cyc_mem ρ v _).mpr ⟨T b,rfl⟩,?_⟩
      change ρ e v = v at hv
      rw [← mul_apply_eq_comp,← map_mul,← hc,map_mul,mul_apply_eq_comp,hv]
    have : FiniteDimensional ℂ ((cyc v).map (ρ e)) := (hb v).1 j
    have heig : eig v := CycLift.eigen ρ T χ v hm (one v hv)
      (Module.Finite.of_injective (Submodule.inclusion ho) (Submodule.inclusion_injective ho)) ha
    have hn : v ∉ rel v := CycLift.no_rel ρ T χ e v hm hc hcent hv heig
    refine ⟨ha,hn,(hb v).2 hv hn,?_,heig⟩
    obtain ⟨hr,hs⟩ := CycLift.rel_props ρ T χ v
    obtain ⟨N,hN,hvN,hq⟩ := CycLift.make_simple ρ v _ hr hs hn
    have ht (b) : ρ (T b) v - χ b • v ∈ N := hN (CycLift.char_rel ρ T χ v (one v hv) b)
    refine ⟨N,hq,hadm v N,hvN,?_,ht,?_⟩
    · change ρ e v = v at hv
      rw [hv,sub_self]
      exact N.zero_mem
    · intro u
      exact CycLift.factors ρ T χ e (Bu u) (M u) (D u) (h u) (t u) v N (hl u) hv hq hvN ht
  refine ⟨?_,?_,?_⟩
  · intro v hv
    refine ⟨(hb v).1,hadm v _,?_,?_⟩
    · intro hor
      apply toAll v hv
      have ofrel (h : v ∉ rel v) := CycLift.ann_of_sub ρ T χ v (rel v) h
        (CycLift.char_rel ρ T χ v (one v hv))
      rcases hor with h|h|⟨F,hF,hvan,_⟩|⟨N,_,_,hn,_,ht,_⟩|h
      · exact h
      · exact ofrel h
      · exact ofrel (fun h => one_ne_zero (hF.symm.trans (hvan v h)))
      · exact CycLift.ann_of_sub ρ T χ v N hn ht
      · exact ofrel (CycLift.no_rel ρ T χ e v hm hc hcent hv h)
    · intro N _ _ hn ht
      exact toAll v hv (CycLift.ann_of_pow ρ T χ v N hn ht)
  · intro V hV hh ht
    obtain ⟨v,hv,ha⟩ := CycLift.uniform ρ T χ e Bu V hm hc hgen (fun v => (hb v).1 j)
      hV hh ht
    exact ⟨v,hv,toAll v (hh v hv) ha⟩
  · rintro W N hq ⟨x,hx,hn,he,ht⟩
    have hv : hold (ρ e x) := by
      change ρ e (ρ e x) = _
      rw [← mul_apply_eq_comp,← map_mul,show e * e = e from hp j]
    refine ⟨ρ e x,hq.2.1 e x hx,hv,toAll _ hv ?_⟩
    apply CycLift.ann_of_sub ρ T χ _ N
    · intro hy
      exact hn ((N.sub_mem_iff_right hy).mp he)
    · intro b
      have h' := hq.2.2.1 e _ (ht b)
      rw [map_sub,map_smul,← mul_apply_eq_comp,← map_mul,← hc,map_mul,mul_apply_eq_comp] at h'
      exact h'
