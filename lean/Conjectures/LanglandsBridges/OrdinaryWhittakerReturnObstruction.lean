import Mathlib

namespace WhittakerAverages
open scoped Classical

variable {k Z : Type*} [Field k] [CharZero k] [Group Z] [Fintype Z]
  (H : Subgroup Z) {r : ℕ} (R : Z →* Matrix (Fin r) (Fin r) k)

noncomputable def av : Matrix (Fin r) (Fin r) k :=
  (Fintype.card H : k)⁻¹ • ∑ u : H, R (u : Z)

lemma card_ne : (Fintype.card H : k) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [CharZero k] in
lemma fix {z : Z} (hz : z ∈ H) : R z * av H R = av H R := by
  unfold av
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨z, hz⟩ : H)) _ _ fun h => (map_mul R z (h : Z)).symm

omit [CharZero k] in
lemma same (z w : Z) (h : z⁻¹ * w ∈ H) : R z * av H R = R w * av H R := by
  calc
    _ = R z * (R (z⁻¹ * w) * av H R) := by rw [fix H R h]
    _ = _ := by rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]

lemma normalized (z : Z) (hz : ∀ w, w * z⁻¹ ∈ H ↔ z⁻¹ * w ∈ H) :
    av H R * R z * av H R = R z * av H R := by
  have h1 (h : H) : R (h : Z) * (R z * av H R) = R z * av H R := by
    rw [← mul_assoc, ← map_mul]
    exact (same H R z _ ((hz _).mp (by simp))).symm
  rw [mul_assoc]
  conv_lhs => lhs; unfold av
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp only [h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  exact inv_smul_smul₀ (card_ne (k := k) H) _

omit [CharZero k] in
lemma averageTrace (tr : ∀ z : Z, (R z).trace = if z = 1 then (r : k) else 0) (z : Z) :
    (R z * av H R).trace = if z ∈ H then (r : k) / Fintype.card H else 0 := by
  unfold av
  rw [Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  simp only [← map_mul, tr, smul_eq_mul]
  by_cases hz : z ∈ H
  · let a : H := ⟨z⁻¹, H.inv_mem hz⟩
    rw [ite_eq_left hz, Finset.sum_eq_single a]
    · simp [a, div_eq_mul_inv, mul_comm]
    · intro b _ hb
      apply ite_eq_right
      intro h
      apply hb
      exact Subtype.ext (eq_inv_of_mul_eq_one_right h)
    · simp
  · rw [ite_eq_right hz, Finset.sum_eq_zero, mul_zero]
    intro b _
    apply ite_eq_right
    intro h
    exact hz ((eq_inv_of_mul_eq_one_left h).symm ▸ H.inv_mem b.property)

lemma distinguish (hr : 0 < r)
    (tr : ∀ z : Z, (R z).trace = if z = 1 then (r : k) else 0) (z w : Z) :
    R z * av H R = R w * av H R ↔ z⁻¹ * w ∈ H := by
  refine ⟨fun h => ?_, same H R z w⟩
  have hh := congrArg (fun A => (R z⁻¹ * A).trace) h
  change (R z⁻¹ * (R z * _)).trace = (R z⁻¹ * (R w * _)).trace at hh
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, averageTrace H R tr,
    averageTrace H R tr, inv_mul_cancel, ite_eq_left H.one_mem] at hh
  by_contra bad
  rw [ite_eq_right bad] at hh
  exact div_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (card_ne H) hh

lemma large (n : ℕ) (h : n * Fintype.card Z < 2 * n * Fintype.card H) : H = ⊤ := by
  have hmul := H.index_mul_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
  by_contra hne
  have ht : 2 ≤ H.index := Subgroup.one_lt_index_of_ne_top hne
  apply h.not_ge
  rw [← hmul, mul_comm 2 n, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)

end WhittakerAverages



namespace WhittakerTest

variable {k : Type*} [Field k] {r : ℕ} {ι : Type}

abbrev V (k : Type*) (r : ℕ) := Fin r → k
abbrev M (k : Type*) (r : ℕ) := Matrix (Fin r) (Fin r) k
abbrev P (k : Type*) (r : ℕ) := M k r × M k r

def simple (X : ι → M k r) : Prop :=
  ∀ N : Submodule k (V k r), (∀ a x, x ∈ N → (X a).mulVec x ∈ N) → N = ⊥ ∨ N = ⊤

def equivalent (X Y : ι → M k r) : Prop :=
  ∃ U : (M k r)ˣ, ∀ a, X a * (U : M k r) = (U : M k r) * Y a

variable {X Y : ι → M k r}

lemma isoOfMap (f : V k r →ₗ[k] V k r) (hf : Function.Surjective f)
    (he : ∀ a x, f ((Y a).mulVec x) = (X a).mulVec (f x)) : equivalent X Y := by
  let e := LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr hf,hf⟩
  let g : V k r →ₗ[k] V k r := e.symm.toLinearMap
  have fg : f.comp g = LinearMap.id := LinearMap.ext fun x => e.apply_symm_apply x
  have gf : g.comp f = LinearMap.id := LinearMap.ext fun x => e.symm_apply_apply x
  let U : (M k r)ˣ :=
    ⟨LinearMap.toMatrix' f,LinearMap.toMatrix' g,
      by rw [← LinearMap.toMatrix'_comp,fg,LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp,gf,LinearMap.toMatrix'_id]⟩
  refine ⟨U,fun a => Matrix.ext_iff_mulVec.mpr fun x => ?_⟩
  change (X a * LinearMap.toMatrix' f).mulVec x = (LinearMap.toMatrix' f * Y a).mulVec x
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec,he]

def stable (X Y : ι → M k r) (A : Submodule k (P k r)) : Prop :=
  ∀ a z, z ∈ A → (X a, Y a) * z ∈ A

def linked (X Y Z : ι → M k r) (u : P k r →ₗ[k] V k r) : Prop :=
  ∀ a z, u ((X a, Y a) * z) = (Z a).mulVec (u z)

variable {A : Submodule k (P k r)} {Z : ι → M k r} {u v : P k r →ₗ[k] V k r}

lemma stableKer (ha : stable X Y A) (hu : linked X Y Z u) :
    stable X Y (A ⊓ u.ker) := by
  intro a z hz
  refine ⟨ha a z hz.1, LinearMap.mem_ker.mpr ?_⟩
  rw [hu a z,LinearMap.mem_ker.mp hz.2, Matrix.mulVec_zero]

lemma onto (ha : stable X Y A) (hz : simple Z) (hu : linked X Y Z u)
    (hne : ∃ z ∈ A, u z ≠ 0) : ∀ x, ∃ z ∈ A, u z = x := by
  have h : A.map u = ⊤ := by
    refine (hz _ ?_).resolve_left ?_
    · intro a x hx
      obtain ⟨z,hz',rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨_,ha a z hz', hu a z⟩
    · obtain ⟨z,hz',hn⟩ := hne
      exact fun hbot => hn ((A.map u).eq_bot_iff.mp hbot _ (Submodule.mem_map.mpr ⟨z,hz',rfl⟩))
  intro x
  exact Submodule.mem_map.mp (show x ∈ A.map u by rw [h]; exact Submodule.mem_top)

/-- If the right column determines a nonzero left column on a stable
subspace, their correspondence is an isomorphism of simple modules. -/
lemma graph (ha : stable X Y A) (hx : simple X) (hy : simple Y)
    (hu : linked X Y X u) (hv : linked X Y Y v)
    (hne : ∃ z ∈ A, u z ≠ 0) (hk : ∀ z ∈ A, v z = 0 → u z = 0) :
    equivalent X Y := by
  have hnv : ∃ z ∈ A, v z ≠ 0 := by
    obtain ⟨z,hz,h⟩ := hne
    exact ⟨z,hz,fun e => h (hk z hz e)⟩
  choose g hg ge using onto ha hy hv hnv
  have unique (t : P k r) (ht : t ∈ A) (x : V k r) (he : v t = x) : u (g x) = u t := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hk _ (A.sub_mem (hg x) ht)
    rw [map_sub, ge, he, sub_self]
  let f : V k r →ₗ[k] V k r :=
    { toFun := fun x => u (g x)
      map_add' := by
        intro x y
        rw [unique _ (A.add_mem (hg x) (hg y)) (x+y) (by rw [map_add,ge,ge]),map_add]
      map_smul' := by
        intro a x
        rw [unique _ (A.smul_mem a (hg x)) (a • x) (by rw [map_smul,ge]),map_smul]
        rfl }
  apply isoOfMap f
  · intro x
    obtain ⟨z,hz,h⟩ := onto ha hx hu hne x
    exact ⟨v z,(unique z hz _ rfl).trans h⟩
  · intro a x
    exact (unique _ (ha a _ (hg x)) _ (by rw [hv a,ge])).trans (hu a (g x))

variable (hx : simple X) (hy : simple Y) (hn : ¬ equivalent X Y)
include hx hy hn

lemma separateOne (ha : stable X Y A) (hu : linked X Y X u) (hv : linked X Y Y v)
    (z : P k r) (hz : z ∈ A) : ∃ q ∈ A, u q = u z ∧ v q = 0 := by
  by_cases h : u z = 0
  · exact ⟨0,A.zero_mem,(map_zero u).trans h.symm,map_zero v⟩
  have hit : ∃ q ∈ A ⊓ v.ker, u q ≠ 0 := by
    by_contra hq
    apply hn (graph ha hx hy hu hv ⟨z,hz,h⟩ ?_)
    intro w hw he
    exact by_contra fun en => hq ⟨w,⟨hw,LinearMap.mem_ker.mpr he⟩,en⟩
  obtain ⟨q,hq,eq⟩ := onto (stableKer ha hv) hx hu hit (u z)
  exact ⟨q,hq.1,eq,LinearMap.mem_ker.mp hq.2⟩

omit hx hy hn in
def xc (i : Fin r) : P k r →ₗ[k] V k r where
  toFun z := (z.1).col i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit hx hy hn in
def yc (i : Fin r) : P k r →ₗ[k] V k r where
  toFun z := (z.2).col i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit hx hy hn in
lemma xlink (i : Fin r) : linked X Y X (xc i) := by
  intro a z
  rfl

omit hx hy hn in
lemma ylink (i : Fin r) : linked X Y Y (yc i) := by
  intro a z
  rfl

lemma separateRight (ha : stable X Y A) (hu : linked X Y X u)
    (J : Finset (Fin r)) (z : P k r) (hz : z ∈ A) :
    ∃ q ∈ A, u q = u z ∧ ∀ j ∈ J, yc j q = 0 := by
  induction J using Finset.induction_on generalizing A z with
  | empty => exact ⟨z,hz,rfl,by simp⟩
  | @insert j J _ ih =>
    obtain ⟨p,hp,eq,e⟩ := separateOne hx hy hn ha hu (ylink j) z hz
    obtain ⟨q,hq,eq',hJ⟩ := ih (stableKer ha (ylink j)) p ⟨hp,LinearMap.mem_ker.mpr e⟩
    refine ⟨q,hq.1,eq'.trans eq,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact LinearMap.mem_ker.mp hq.2
    · exact hJ i hi

lemma separateColumns (ha : stable X Y A) (J : Finset (Fin r)) (z : P k r) (hz : z ∈ A) :
    ∃ q ∈ A, (∀ i ∈ J, xc i q = xc i z) ∧ q.2 = 0 := by
  induction J using Finset.induction_on generalizing A z with
  | empty => exact ⟨0,A.zero_mem,by simp,rfl⟩
  | @insert j J _ ih =>
    obtain ⟨p,hp,eq,e⟩ := separateRight hx hy hn ha (xlink j) Finset.univ z hz
    have py : p.2 = 0 := by
      ext i a
      exact congrFun (e a (Finset.mem_univ a)) i
    have hdiff : z - p ∈ A ⊓ (xc j).ker :=
      ⟨A.sub_mem hz hp,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
    obtain ⟨q,hq,hJ,qy⟩ := ih (stableKer ha (xlink j)) _ hdiff
    refine ⟨q+p,A.add_mem hq.1 hp,?_,by rw [Prod.snd_add,py,qy,add_zero]⟩
    intro i hi
    rw [map_add]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [LinearMap.mem_ker.mp hq.2,zero_add,eq]
    · rw [hJ i hi,map_sub,sub_add_cancel]

lemma separate (ha : stable X Y A) (h1 : (1 : P k r) ∈ A) : ((1,0) : P k r) ∈ A := by
  obtain ⟨q,hq,eq,e⟩ := separateColumns hx hy hn ha Finset.univ 1 h1
  have q1 : q.1 = 1 := by
    ext i j
    exact congrFun (eq j (Finset.mem_univ j)) i
  exact (show q = (1,0) from Prod.ext q1 e) ▸ hq

omit hx hy hn

def words (X Y : ι → M k r) (n : ℕ) : Submodule k (P k r) :=
  Submodule.span k {z | ∃ w : List ι, w.length ≤ n ∧ z = ((w.map X).prod,(w.map Y).prod)}

lemma wordOne (n : ℕ) : (1 : P k r) ∈ words X Y n :=
  Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩

lemma plateau (X Y : ι → M k r) :
    ∃ n ≤ 2*r^2, words X Y n = words X Y (n+1) := by
  by_contra h
  have step (n : ℕ) (hn : n ≤ 2*r^2) : words X Y n < words X Y (n+1) := by
    refine lt_of_le_of_ne (Submodule.span_mono ?_) (fun he => h ⟨n,hn,he⟩)
    rintro z ⟨w,hw,hz⟩
    exact ⟨w,hw.trans (Nat.le_succ _),hz⟩
  have grows (n : ℕ) (hn : n ≤ 2*r^2+1) : n ≤ Module.finrank k (words X Y n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (step n (by omega)))
  have hm := (grows _ le_rfl).trans (words X Y _).finrank_le
  rw [show Module.finrank k (P k r) = 2*r^2 by
    simp [P,M,Module.finrank_prod,Module.finrank_matrix];ring] at hm
  omega

lemma stableWords {n : ℕ} (eq : words X Y n = words X Y (n+1)) : stable X Y (words X Y n) := by
  intro a z hz
  rw [eq]
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨w,hw,rfl⟩ := h
    refine Submodule.subset_span ⟨a::w, Nat.succ_le_succ hw, ?_⟩
    simp
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

lemma traceWords {n : ℕ} (h : ∀ w : List ι, w.length ≤ n →
    (w.map X).prod.trace = (w.map Y).prod.trace) (z : P k r) (hz : z ∈ words X Y n) :
    z.1.trace = z.2.trace := by
  induction hz using Submodule.span_induction with
  | mem z hs =>
    obtain ⟨w,hw,rfl⟩ := hs
    exact h w hw
  | zero => simp
  | add x y _ _ hx hy => simp [Matrix.trace_add, hx, hy]
  | smul t x _ hx => simp [Matrix.trace_smul,hx]

lemma traceTest (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    ∀ (r : ℕ) (ι : Type) [Fintype ι],
        let M := Matrix (Fin r) (Fin r) k
        let irr := fun X : ι → M => ∀ N : Submodule k (Fin r → k),
          (∀ a x, x ∈ N → (X a).mulVec x ∈ N) → N = ⊥ ∨ N = ⊤
        ∀ X Y : ι → M, 0 < r → irr X → irr Y →
          ((∀ w : List ι, w.length ≤ 2 * r ^ 2 →
            (w.map X).prod.trace = (w.map Y).prod.trace) ↔
            ∃ U : Mˣ, ∀ a, X a * (U : M) = (U : M) * Y a) := by
  intro r ι _ M irr X Y hr hx hy
  constructor
  · intro tr
    change equivalent X Y
    by_contra hn
    obtain ⟨n,hle,eq⟩ := plateau X Y
    have hone := separate hx hy hn (stableWords eq) (wordOne n)
    have hh := traceWords (X := X) (Y := Y) (fun w hw => tr w (hw.trans hle)) _ hone
    change (1 : M).trace = (0 : M).trace at hh
    rw [Matrix.trace_one,Fintype.card_fin,Matrix.trace_zero] at hh
    exact (Nat.cast_ne_zero.mpr hr.ne') hh
  · rintro ⟨U,hU⟩ w bound
    clear bound
    have hw : (w.map X).prod * (U : M) = (U : M) * (w.map Y).prod := by
      induction w with
      | nil => simp
      | cons a w ih =>
        simp only [List.map_cons,List.prod_cons]
        rw [mul_assoc, ih, ← mul_assoc,hU,mul_assoc]
    calc
      (w.map X).prod.trace = ((U : M) * (w.map Y).prod * (↑U⁻¹ : M)).trace := by
        rw [←hw,mul_assoc,Units.mul_inv, mul_one]
      _ = _ := Matrix.trace_units_conj U _

end WhittakerTest


theorem Conjectures.LanglandsBridges.OrdinaryWhittakerReturnObstruction : (by
  classical
  exact
    ∀ (k Z J P Q : Type*) [Field k] [CharZero k] [IsAlgClosed k]
      [Group Z] [Fintype Z] [Group Q] [Nonempty P]
      (H : Subgroup Z) (n : J → ℕ) (v : J) (len : ℕ)
      (R : ∀ j, Z →* Matrix (Fin (n j)) (Fin (n j)) k)
      (L : ∀ j, Q →* Matrix (Fin (n j)) (Fin (n j)) k)
      (mark : P → Q) (loop : P → Q → P)
      (B : Bool → Bool → Type*) [∀ i j, AddCommGroup (B i j)] [∀ i j, Module k (B i j)]
      (A : ∀ i j, Z → Submodule k (B i j))
      (mu : ∀ i j, B i j →ₗ[k] k) (C : ∀ i j l, B i j → B j l → B i l)
      (b : k →ₗ[k] B false true)
      (D : ∀ j, B false true →ₗ[k] Matrix (Fin (n j)) (Fin (n j)) k),
      let av := fun j => (Fintype.card H : k)⁻¹ • ∑ h : H, R j (h : Z)
      let visible := mu false true ≠ 0
      let occ := fun z => ∃ f ∈ A false true z, f ≠ 0
      let norm := fun z : Z => ∀ w : Z, w * z⁻¹ ∈ H ↔ z⁻¹ * w ∈ H
      let test := fun j (p : P) (s : k) =>
        s⁻¹ • (D j (b s) * L j (mark p) * av j)
      0 < len → len ≤ Fintype.card Z → 0 < n v →
      (∀ z : Z, (R v z).trace = if z = 1 then (n v : k) else 0) →
      (∀ p q, mark (loop p q) = q * mark p) →
      (∀ i j l z w (f : B i j) (g : B j l), f ∈ A i j z → g ∈ A j l w →
        C i j l f g ∈ A i l (w * z) ∧ mu i l (C i j l f g) = mu j l g * mu i j f) →
      (∀ i j z (f : B i j), f ∈ A i j z → f ≠ 0 →
        ∃ g ∈ A j i z⁻¹, mu j i g * mu i j f = 1) →
      (∀ i z, (∃ f ∈ A i i z, f ≠ 0) ↔ z ∈ H) →
      (⨆ z, A false true z) = ⊤ →
      (∀ f j, D j (b (mu false true f)) = av j * D j f * av j) →
      (∀ z (f : B false true), f ∈ A false true z →
        ∀ j, D j f = mu false true f • R j z) →
      (∃ p, mark p = 1) ∧
      (Fintype.card Z = 1 → len = 1) ∧
      (∀ z w, R v z * av v = R v w * av v ↔ z⁻¹ * w ∈ H) ∧
      (visible ↔ ∃ z, occ z) ∧
      (visible →
        (∃ z, occ z ∧ norm z ∧
          (∀ w, (occ w ↔ w * z⁻¹ ∈ H) ∧ (occ w ↔ z⁻¹ * w ∈ H)) ∧
          ∀ p s, mark p = 1 → s ≠ 0 →
            (∀ j, test j p s = R j z * av j) ∧
            (test v p s).trace =
              if z ∈ H then (n v : k) / Fintype.card H else 0) ∧
        ((∀ z, norm z → z ∈ H) → occ 1) ∧
        (n v * Fintype.card Z < 2 * n v * Fintype.card H → occ 1)) ∧
      (∀ p s, mark p = 1 → s ≠ 0 →
        (occ 1 ↔ visible ∧ (test v p s).trace ≠ 0) ∧
        (occ 1 ↔ visible ∧ test v p s = av v)) ∧
      (∀ (r : ℕ) (ι : Type) [Fintype ι],
        let M := Matrix (Fin r) (Fin r) k
        let irr := fun X : ι → M => ∀ N : Submodule k (Fin r → k),
          (∀ a x, x ∈ N → (X a).mulVec x ∈ N) → N = ⊥ ∨ N = ⊤
        ∀ X Y : ι → M, 0 < r → irr X → irr Y →
          ((∀ w : List ι, w.length ≤ 2 * r ^ 2 →
            (w.map X).prod.trace = (w.map Y).prod.trace) ↔
            ∃ U : Mˣ, ∀ a, X a * (U : M) = (U : M) * Y a))) := by
  classical
  intro k Z J P Q _ _ _ _ _ _ _ H n v len R L mark loop B _ _ A mu C b D
    av visible occ norm test hlen hcard hv tr loopMark comp dual diag spanA proj value
  have nz (i j : Bool) (z : Z) (f : B i j) (hf : f ∈ A i j z) (hn : f ≠ 0) :
      mu i j f ≠ 0 := by
    obtain ⟨g, _, h⟩ := dual i j z f hf hn
    intro hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  let mem (i j : Bool) (z : Z) := ∃ f ∈ A i j z, f ≠ 0
  have rev {i j : Bool} {z : Z} (hf : mem i j z) : mem j i z⁻¹ := by
    obtain ⟨f,hf,hn⟩ := hf
    obtain ⟨g,hg,h⟩ := dual i j z f hf hn
    refine ⟨g,hg,?_⟩
    intro hg0
    rw [hg0, map_zero, zero_mul] at h
    exact zero_ne_one h
  have join {i j l : Bool} {z w : Z} (hf : mem i j z) (hg : mem j l w) :
      mem i l (w * z) := by
    obtain ⟨f,hf,hfn⟩ := hf
    obtain ⟨g,hg,hgn⟩ := hg
    obtain ⟨u,v'⟩ := comp i j l z w f g hf hg
    refine ⟨_,u,fun eq => ?_⟩
    rw [eq, map_zero] at v'
    exact mul_ne_zero (nz _ _ _ _ hg hgn) (nz _ _ _ _ hf hfn) v'.symm
  have cosets (z : Z) (hz : occ z) (w : Z) :
      (occ w ↔ w * z⁻¹ ∈ H) ∧ (occ w ↔ z⁻¹ * w ∈ H) := by
    change mem false true z at hz
    change (mem false true w ↔ _) ∧ (mem false true w ↔ _)
    constructor
    · refine ⟨fun hw => (diag true _).mp (join (rev hz) hw), fun hh => ?_⟩
      have ha : mem true true (w * z⁻¹) := (diag true _).mpr hh
      simpa only [inv_mul_cancel_right] using join hz ha
    · refine ⟨fun hw => (diag false _).mp (join hw (rev hz)), fun hh => ?_⟩
      have ha : mem false false (z⁻¹ * w) := (diag false _).mpr hh
      simpa only [mul_inv_cancel_left] using join ha hz
  have normal (z : Z) (hz : occ z) : norm z :=
    fun w => (cosets z hz w).1.symm.trans (cosets z hz w).2
  have vis : visible ↔ ∃ z, occ z := by
    constructor
    · intro hvis
      by_contra bad
      have htop : (⊤ : Submodule k (B false true)) ≤ ⊥ := by
        rw [← spanA]
        apply iSup_le
        intro z f hf
        exact (Submodule.mem_bot _).mpr (by
          by_contra hne
          exact bad ⟨z,f,hf,hne⟩)
      apply hvis
      ext f
      have hf : f = 0 := (Submodule.mem_bot _).mp (htop (show f ∈ (⊤ : Submodule k (B false true)) from Submodule.mem_top))
      rw [hf, map_zero, map_zero]
    · rintro ⟨z,f,hf,hn⟩ h
      exact nz false true z f hf hn (by rw [h]; rfl)
  have detected (z : Z) (hz : occ z) (p : P) (s : k)
      (hp : mark p = 1) (hs : s ≠ 0) (j : J) : test j p s = R j z * av j := by
    have hn := normal z hz
    obtain ⟨f,hf,hfn⟩ := hz
    have hm := nz _ _ _ _ hf hfn
    have lin (a : k) : D j (b a) = a • D j (b 1) := by
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    have normAv : av j * R j z * av j = R j z * av j :=
      WhittakerAverages.normalized H (R j) z hn
    have eq := proj f j
    rw [lin, value z f hf j, Matrix.mul_smul (av j) (mu false true f),
      Matrix.smul_mul (mu false true f), normAv] at eq
    have h1 : D j (b 1) = R j z * av j := by
      simpa only [inv_smul_smul₀ hm] using
        congrArg (fun X => (mu false true f)⁻¹ • X) eq
    have idem : av j * av j = av j := by
      simpa only [map_one, mul_one, one_mul] using
        (show av j * R j 1 * av j = R j 1 * av j from
          WhittakerAverages.normalized H (R j) 1 (by intro w; simp))
    unfold test
    rw [hp, map_one, mul_one, lin, h1, Matrix.smul_mul s, mul_assoc, idem, inv_smul_smul₀ hs]
  have tavg (z : Z) :
      (R v z * av v).trace = if z ∈ H then (n v : k) / Fintype.card H else 0 :=
    WhittakerAverages.averageTrace H (R v) tr z
  have eqavg (z w : Z) : R v z * av v = R v w * av v ↔ z⁻¹ * w ∈ H :=
    WhittakerAverages.distinguish H (R v) hv tr z w
  refine ⟨?_, by omega, eqavg, vis, ?_, ?_, WhittakerTest.traceTest k⟩
  · obtain ⟨p⟩ := ‹Nonempty P›
    exact ⟨loop p (mark p)⁻¹, by rw [loopMark, inv_mul_cancel]⟩
  · intro h
    obtain ⟨z,hz⟩ := vis.mp h
    have ho : z ∈ H → occ 1 := fun hh =>
      (cosets z hz 1).2.mpr (by simpa using H.inv_mem hh)
    refine ⟨⟨z,hz,normal z hz,cosets z hz,?_⟩,fun h' => ho (h' z (normal z hz)),?_⟩
    · intro p s hp hs
      exact ⟨detected z hz p s hp hs, by rw [detected z hz p s hp hs v, tavg]⟩
    · intro hc
      apply ho
      rw [WhittakerAverages.large H (n v) hc]
      exact Subgroup.mem_top _
  · intro p s hp hs
    have forward (h : occ 1) : visible ∧ test v p s = av v := by
      exact ⟨vis.mpr ⟨1,h⟩, by rw [detected 1 h p s hp hs, map_one, one_mul]⟩
    have back (h : visible) (hh : (test v p s).trace ≠ 0) : occ 1 := by
      obtain ⟨z,hz⟩ := vis.mp h
      rw [detected z hz p s hp hs, tavg] at hh
      have hmem : z ∈ H := by
        by_contra h'
        rw [ite_eq_right h'] at hh
        exact hh rfl
      exact (cosets z hz 1).2.mpr (by simpa using H.inv_mem hmem)
    have htrace : (av v).trace ≠ 0 := by
      have ht := tavg 1
      rw [map_one, one_mul, ite_eq_left H.one_mem] at ht
      rw [ht]
      exact div_ne_zero (Nat.cast_ne_zero.mpr hv.ne') (WhittakerAverages.card_ne H)
    exact ⟨⟨fun h => ⟨(forward h).1, by rw [(forward h).2]; exact htrace⟩,
      fun h => back h.1 h.2⟩,forward,fun h => back h.1 (by rw [h.2]; exact htrace)⟩
