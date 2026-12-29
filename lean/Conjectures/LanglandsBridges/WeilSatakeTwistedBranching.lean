import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Group.End
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/- 刘济豪，liuxiv:2612.0205v1，定理 3.1，第 8 至 12 页。好位、扭迹基与分支、陪集半单性和球代数比较。 -/

-- 用无小子群条件界定坏位。球代数按复合拉回，单点支撑检验给出任意好位子集的反向比较。
section
noncomputable section
open scoped Classical
namespace WS

theorem good (V W H : Type) [Group W] [TopologicalSpace W] [Group H] [TopologicalSpace H]
    (I : V → Subgroup W) (b : W →* H) (S : Set V)
    (hs : (Sᶜ).Finite) (hb : Continuous b)
    (hi : ∀ O : Set W, IsOpen O → 1 ∈ O → {v | ¬ (I v : Set W) ⊆ O}.Finite)
    (hn : ∃ O : Set H, IsOpen O ∧ 1 ∈ O ∧ ∀ L : Subgroup H, (L : Set H) ⊆ O → L = ⊥) :
    {v | v ∉ S ∨ ¬ I v ≤ b.ker}.Finite := by
  obtain ⟨O,ho,h1,hl⟩ := hn
  have hm : 1 ∈ b ⁻¹' O := by change b 1 ∈ O; rwa [map_one]
  apply (hs.union (hi _ (ho.preimage hb) hm)).subset
  rintro v (hv|hv)
  · exact .inl hv
  right
  intro he
  have h : (I v).map b = ⊥ := hl _ (by
    rintro _ ⟨w,hw,rfl⟩
    exact he hw)
  apply hv
  intro w hw
  have hy : b w ∈ (I v).map b := ⟨w,hw,rfl⟩
  rw [h,Subgroup.mem_bot] at hy
  exact hy

theorem pullback (V G H : Type) [Group G] [Group H]
    (A : V → Subalgebra ℂ (G → ℂ)) (B : V → Subalgebra ℂ (H → ℂ))
    (reg : V → Subalgebra ℂ (G → ℂ)) (Ω : V → Set H)
    (θ : V → G ≃* G) (η : V → H ≃* H) (f : G →* H)
    (a : V → H) (x : V → G) (y : V → H) :
    let F := fun v t => f t * a v
    let eq := fun v => ∃ z : H, y v = z * F v (x v) * (η v z)⁻¹
    (∀ v t, f (θ v t) * a v = a v * η v (f t)) →
    (∀ v (b : ↥(B v)) h t, b.val (h * t * (η v h)⁻¹) = b.val t) →
    (∀ v (b : ↥(B v)), b.val ∘ F v ∈ reg v) →
    (∀ v p, (p ∈ A v ↔ p ∈ reg v ∧ ∀ g t, p (g * t * (θ v g)⁻¹) = p t)) →
    (∀ v, y v ∈ Ω v ∧ F v (x v) ∈ Ω v) →
    (∀ v h, (h ∈ Ω v → ∀ k ∈ Ω v,
      ((∀ b : ↥(B v), b.val h = b.val k) → ∃ z : H, h = z * k * (η v z)⁻¹))) →
    ∃! r : ∀ v, ↥(B v) →ₐ[ℂ] ↥(A v),
      (∀ v b g, (r v b).val g = b.val (F v g)) ∧
      ∀ U : Set V, ((∀ T : Finset V, ((T : Set V) ⊆ U → ∀ b : ∀ v, ↥(B v),
        (∏ v ∈ T, (b v).val (y v)) = ∏ v ∈ T, (r v (b v)).val (x v))) ↔
        ∀ v ∈ U, eq v) := by
  intro F eq hf hb hr ha hΩ hsep
  have mem (v : V) (b : B v) : b.val ∘ F v ∈ A v := by
    apply (ha v _).mpr
    refine ⟨hr v b,fun g t => ?_⟩
    have h := hf v g⁻¹
    rw [map_inv, map_inv, map_inv f, map_inv (η v)] at h
    dsimp only [Function.comp_apply, F]
    rw [map_mul f, map_mul f, map_inv f, mul_assoc, h, ← mul_assoc, mul_assoc (f g), hb v b]
  let r : ∀ v, B v →ₐ[ℂ] A v := fun v => {
    toFun b := ⟨b.val ∘ F v,mem v b⟩
    map_one' := rfl
    map_zero' := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    commutes' _ := rfl }
  refine ⟨r,⟨fun _ _ _ => rfl,?_⟩,?_⟩
  · intro U
    constructor
    · intro h v hv
      apply hsep _ _ (hΩ v).1 _ (hΩ v).2
      intro b
      let c : ∀ w, B w := Function.update (fun w => (1 : B w)) v b
      have hh := h {v} (by simpa using hv) c
      simp only [Finset.prod_singleton,c,Function.update_self] at hh
      exact hh
    · intro h T hu b
      apply Finset.prod_congr rfl
      intro v hv
      obtain ⟨z,hz⟩ := h v (hu hv)
      rw [hz, hb v]
      rfl
  · rintro s ⟨h,_⟩
    funext v
    apply AlgHom.ext
    intro b
    exact Subtype.ext (funext (h v b))

end WS
end
end

-- 整数权坐标拆成正部与负部，以非负松弛量改写为两个加法同态的等化子。使用 Mathlib 中的 Gordan 引理。
section
noncomputable section
namespace WS

theorem fg {I : Type} [AddCommMonoid I] (S : AddSubmonoid I)
    (d l : ℕ) (w : ↥S →+ (Fin d → ℤ)) (A : Matrix (Fin l) (Fin d) ℤ)
    (hw : Function.Injective w)
    (h : ∀ x, x ∈ Set.range w ↔ ∀ i, 0 ≤ (A.mulVec x) i) :
    ∃ F : Finset ↥S, AddSubmonoid.closure (F : Set ↥S) = ⊤ := by
  let T := (Fin d ⊕ Fin d ⊕ Fin l) → ℕ
  let p : T →+ (Fin d → ℤ) :=
    { toFun := fun u i => (u (.inl i) : ℤ) - u (.inr (.inl i))
      map_zero' := by ext i; rfl
      map_add' := by
        intro u v
        ext i
        simp only [T, Pi.add_apply, Nat.cast_add, add_sub_add_comm] }
  let f : T →+ (Fin l → ℤ) :=
    { toFun := fun u => A.mulVec (p u)
      map_zero' := by rw [map_zero, Matrix.mulVec_zero]
      map_add' := by intro u v; rw [map_add, Matrix.mulVec_add] }
  let g : T →+ (Fin l → ℤ) :=
    { toFun := fun u i => u (.inr (.inr i))
      map_zero' := by ext i; rfl
      map_add' := by intro u v; ext i; simp [T] }
  have he : (⊤ : AddSubmonoid ↥S).map w = (f.eqLocusM g).map p := by
    ext x
    constructor
    · rintro ⟨s, _, rfl⟩
      have hx := (h (w s)).mp ⟨s, rfl⟩
      let u : T := Sum.elim (fun i => (w s i).toNat)
        (Sum.elim (fun i => (-w s i).toNat) (fun i => (A.mulVec (w s) i).toNat))
      have hu : p u = w s := by
        ext i
        change ((w s i).toNat : ℤ) - (-w s i).toNat = w s i
        omega
      refine ⟨u, ?_, hu⟩
      change A.mulVec (p u) = g u
      rw [hu]
      exact funext fun i => (Int.toNat_of_nonneg (hx i)).symm
    · rintro ⟨u, hu, rfl⟩
      change A.mulVec (p u) = g u at hu
      obtain ⟨s, hs⟩ := (h (p u)).mpr fun i => by
        rw [hu]
        exact Int.natCast_nonneg _
      exact ⟨s, AddSubmonoid.mem_top _, hs⟩
  apply AddSubmonoid.isAddFG_iff.mp
  apply AddSubmonoid.FG.map_injective w hw
  rw [he]
  exact (AddSubmonoid.fg_eqLocusM f g).map p

end WS
end
end

-- 将扭共轭不变性还原到每个权的交织关系。
section
noncomputable section
open scoped Classical
namespace WS
open Matrix
variable {G I : Type} [Group G] [AddCommMonoid I]

abbrev Sq (n : I → ℕ) (i : I) := Matrix (Fin (n i)) (Fin (n i)) ℂ

variable {n : I → ℕ}
def coeff (ρ : ∀ i, G →* Sq n i) (i : I) (B : Sq n i) (x : G) : ℂ :=
  Matrix.trace (ρ i x * B)
def sumC (ρ : ∀ i, G →* Sq n i) (F : Finset I) (B : ∀ i, Sq n i) : G → ℂ :=
  ∑ i ∈ F, coeff ρ i (B i)
def ch (ρ : ∀ i, G →* Sq n i) (D : ∀ i, Sq n i) (i : I) := coeff ρ i (D i)
def fixedCh (S : AddSubmonoid I) (ρ : ∀ i, G →* Sq n i) (D : ∀ i, Sq n i) (i : S) := ch ρ D i.val

structure Hyp (S : AddSubmonoid I) (h : I → ℕ) (θ : G ≃* G) (ρ : ∀ i, G →* Sq n i)
    (D : ∀ i, Sq n i) (Z : Subalgebra ℂ (G → ℂ)) : Prop where
  pos : ∀ i, 0 < n i ∧ (i ∈ S → IsUnit (D i))
  one : ch ρ D 0 = 1
  degree : ∀ i j, h (i+j) = h i + h j
  schur : ∀ i (B : Sq n i), (∀ x, B * ρ i x = ρ i (θ x) * B) ↔
    B = 0 ∨ (i ∈ S ∧ ∃ c : ℂ, B = c • D i)
  sep : ∀ F B, sumC ρ F B = 0 → ∀ i ∈ F, B i = 0
  mem : ∀ f, f ∈ Z ↔ (∃ F B, f = sumC ρ F B) ∧ ∀ x y, f (y * x * (θ y)⁻¹) = f x
  topTerm : ∀ i ∈ S, ∀ j ∈ S, ∃ F B, ch ρ D i * ch ρ D j - ch ρ D (i+j) = sumC ρ F B ∧
    ∀ a ∈ F, h a < h (i+j)
variable {S : AddSubmonoid I} {h n : I → ℕ} {θ : G ≃* G}
  {ρ : ∀ i, G →* Sq n i} {D : ∀ i, Sq n i} {Z : Subalgebra ℂ (G → ℂ)}
  (H : Hyp S h θ ρ D Z)

omit [AddCommMonoid I] in
theorem shift (i : I) (B : Sq n i) (x y : G) :
    coeff ρ i B (y * x * (θ y)⁻¹) =
      coeff ρ i (ρ i ((θ y)⁻¹) * B * ρ i y) x := by
  simp only [coeff, map_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [AddCommMonoid I] in
theorem coeff_scale (i : I) (B : Sq n i) (c : ℂ) :
    coeff ρ i (c • B) = c • coeff ρ i B := by
  funext x
  simp only [coeff, Matrix.mul_smul, Matrix.trace_smul, Pi.smul_apply]

include H
theorem fixed_mem (i : S) : fixedCh S ρ D i ∈ Z := by
  refine (H.mem _).mpr ⟨⟨{i.val},D,?_⟩,?_⟩
  · simp [sumC,fixedCh,ch]
  intro x y
  have hi := (H.schur i.val (D i.val)).mpr (.inr ⟨i.property,1,(one_smul _ _).symm⟩)
  unfold fixedCh ch
  rw [shift, Matrix.mul_assoc, hi y, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

theorem isolate (F : Finset I) (B : ∀ i, Sq n i) (hz : sumC ρ F B ∈ Z)
    (i : I) (hi : i ∈ F) :
    B i = 0 ∨ (i ∈ S ∧ ∃ c : ℂ, B i = c • D i) := by
  apply (H.schur i (B i)).mp
  intro y
  let T : ∀ j, Sq n j := fun j => ρ j ((θ y)⁻¹) * B j * ρ j y - B j
  have he : sumC ρ F T = 0 := by
    funext x
    have h := ((H.mem _).mp hz).2 x y
    unfold sumC at h ⊢
    simp only [Finset.sum_apply, shift] at h
    simp only [Finset.sum_apply, Pi.zero_apply, T, coeff, Matrix.mul_sub, Matrix.trace_sub,
      Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have h := H.sep F T he i hi
  have eq := congrArg (fun A : Sq n i => ρ i (θ y) * A) (sub_eq_zero.mp h)
  change ρ i (θ y) * (ρ i ((θ y)⁻¹) * B i * ρ i y) = ρ i (θ y) * B i at eq
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul] at eq
  exact eq

end WS
end
end

-- 分离固定权并用高度强归纳，从任意给定的幺半群生成集得到代数生成元。
section
noncomputable section
open scoped Classical
namespace WS
open Matrix
variable {G I : Type} [Group G] [AddCommMonoid I]
variable {S : AddSubmonoid I} {h n : I → ℕ} {θ : G ≃* G}
  {ρ : ∀ i, G →* Sq n i} {D : ∀ i, Sq n i} {Z : Subalgebra ℂ (G → ℂ)}
  (H : Hyp S h θ ρ D Z)


include H
theorem independent : LinearIndependent ℂ (fixedCh S ρ D) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let B : ∀ j, Sq n j := fun j => if e : j ∈ S then g ⟨j,e⟩ • D j else 0
  have hb : sumC ρ (s.image Subtype.val) B = 0 := by
    unfold sumC
    rw [Finset.sum_image Subtype.val_injective.injOn]
    convert hg using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [B, dite_eq_left j.property, fixedCh, ch, coeff_scale]
  have he := H.sep _ _ hb i.val (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  simp only [B,dite_eq_left i.property] at he
  let _ : Nonempty (Fin (n i.val)) := ⟨⟨0,(H.pos i).1⟩⟩
  exact (smul_eq_zero.mp he).resolve_right ((H.pos i).2 i.property).ne_zero

theorem sum_of_fixed (A : Submodule ℂ (G → ℂ)) (F : Finset I) (B : ∀ i, Sq n i)
    (hz : sumC ρ F B ∈ Z) (hF : ∀ i ∈ F, ∀ hi : i ∈ S, fixedCh S ρ D ⟨i,hi⟩ ∈ A) :
    sumC ρ F B ∈ A := by
  apply A.sum_mem
  intro i hi
  rcases isolate H F B hz i hi with h0|⟨hs,s,hb⟩
  · rw [h0, show coeff ρ i 0 = 0 by funext x; simp [coeff]]
    exact A.zero_mem
  · rw [hb, coeff_scale]
    exact A.smul_mem s (hF i hi hs)

theorem span_eq : Submodule.span ℂ (Set.range (fixedCh S ρ D)) = Z.toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact fixed_mem H i
  · intro f hf
    obtain ⟨⟨F,B,rfl⟩,_⟩ := (H.mem _).mp hf
    exact sum_of_fixed H _ _ _ hf (fun i _ hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem generated (F : Finset S) (hF : AddSubmonoid.closure (F : Set S) = ⊤) :
    Algebra.adjoin ℂ (fixedCh S ρ D '' (F : Set S)) = Z := by
  let T := Algebra.adjoin ℂ (fixedCh S ρ D '' (F : Set S))
  have hle : T ≤ Z := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,_,rfl⟩
    exact fixed_mem H i
  have gen (b : ℕ) (i : S) (hi : h i ≤ b) : fixedCh S ρ D i ∈ T := by
    induction b using Nat.strong_induction_on generalizing i with
    | ind b ih =>
      have hmem : i ∈ AddSubmonoid.closure (F : Set S) := by rw [hF]; exact AddSubmonoid.mem_top _
      induction hmem using AddSubmonoid.closure_induction with
      | mem x hx =>
        exact Algebra.subset_adjoin ⟨x,hx,rfl⟩
      | zero =>
        change ch ρ D 0 ∈ T
        rw [H.one]
        exact T.one_mem
      | add x y _ _ hx hy =>
        change h (x.val + y.val) ≤ b at hi
        have hd := H.degree x.val y.val
        have hx' : fixedCh S ρ D x ∈ T := hx (by omega)
        have hy' : fixedCh S ρ D y ∈ T := hy (by omega)
        obtain ⟨L,B,hsum,hdeg⟩ := H.topTerm x x.property y y.property
        have hz : sumC ρ L B ∈ Z := by
          rw [← hsum]
          exact Z.sub_mem (Z.mul_mem (fixed_mem H x) (fixed_mem H y)) (fixed_mem H (x+y))
        have hl : sumC ρ L B ∈ T := by
          apply sum_of_fixed H T.toSubmodule L B hz
          intro j hj hj'
          exact ih (h j) ((hdeg j hj).trans_le hi) ⟨j,hj'⟩ le_rfl
        have hf := T.sub_mem (T.mul_mem hx' hy') hl
        rw [← hsum] at hf
        change ch ρ D x * ch ρ D y - (ch ρ D x * ch ρ D y - ch ρ D (x.val+y.val)) ∈ T at hf
        rw [sub_sub_cancel] at hf
        exact hf
  apply le_antisymm hle
  have he : Z.toSubmodule ≤ T.toSubmodule := by
    rw [← span_eq H]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact gen _ i le_rfl
  exact fun _ hz => he hz

end WS
end
end

-- 在重数空间上取矩阵。对角块的迹给出固定权的分支系数，其余对角块为零。
section
noncomputable section
open scoped Classical
namespace WS

namespace Branch

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

variable {G : Type} [Group G] {m n r : ℕ}
  {θ : G ≃* G} {τ : G →* Mat m m} {ρ : G →* Mat n n} {B : Mat m m} {D : Mat n n}

theorem column (hB : ∀ x, B * τ x = τ (θ x) * B)
    (hD : ∀ x, D * ρ x = ρ (θ x) * D) (hd : IsUnit D)
    (E : Fin r → Mat m n) (hE : ∀ j x, τ x * E j = E j * ρ x)
    (hs : ∀ U : Mat m n, (∀ x, τ x * U = U * ρ x) →
      ∃ v : Fin r → ℂ, U = ∑ j, v j • E j) (j : Fin r) :
    ∃ v : Fin r → ℂ, B * E j = (∑ k, v k • E k) * D := by
  let R : Mat n n := ↑hd.unit⁻¹
  have h1 : R * D = 1 := hd.val_inv_mul
  have h2 : D * R = 1 := hd.mul_val_inv
  have hR (y : G) : R * ρ (θ y) = ρ y * R := by
    calc
      _ = R * ρ (θ y) * (D * R) := by rw [h2, Matrix.mul_one]
      _ = R * (ρ (θ y) * D) * R := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hD y, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hu (x : G) : τ x * (B * E j * R) = B * E j * R * ρ x := by
    obtain ⟨y,rfl⟩ := θ.surjective x
    calc
      _ = (τ (θ y) * B) * E j * R := by simp only [Matrix.mul_assoc]
      _ = B * (τ y * E j) * R := by rw [← hB y, Matrix.mul_assoc B]
      _ = _ := by rw [hE]; simp only [Matrix.mul_assoc, hR]
  obtain ⟨v,hv⟩ := hs _ hu
  exact ⟨v, by rw [← hv, Matrix.mul_assoc (B * E j), h1, Matrix.mul_one]⟩

theorem block_twisted (hB : ∀ x, B * τ x = τ (θ x) * B)
    (E : Mat m n) (P : Mat n m)
    (h : ∀ x, τ x * E = E * ρ x ∧ P * τ x = ρ x * P) (x : G) :
    P * (B * E) * ρ x = ρ (θ x) * (P * (B * E)) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← (h x).1, ← Matrix.mul_assoc B,
    hB, Matrix.mul_assoc (τ (θ x)), ← Matrix.mul_assoc P, (h (θ x)).2]
  simp only [Matrix.mul_assoc]

theorem block_scalar (E : Fin r → Mat m n) (P : Fin r → Mat n m)
    (hP : ∀ j k, P j * E k = if j = k then 1 else 0)
    (v : Fin r → ℂ) (j : Fin r) (he : B * E j = (∑ k, v k • E k) * D) :
    P j * (B * E j) = v j • D := by
  rw [he, ← Matrix.mul_assoc, Matrix.mul_sum]
  simp only [Matrix.mul_smul, hP]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, Matrix.smul_mul, Matrix.one_mul]
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk), smul_zero]
  · intro h
    exact (h (Finset.mem_univ j)).elim

theorem trace_block (E : Mat m n) (P : Mat n m) (x : G)
    (hP : P * τ x = ρ x * P) (B : Mat m m) :
    Matrix.trace (τ x * B * (E * P)) = Matrix.trace (ρ x * (P * (B * E))) := by
  rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc (P), ← Matrix.mul_assoc P, hP]
  simp only [Matrix.mul_assoc]

end Branch

variable {G I : Type} [Group G] [AddCommMonoid I]

theorem branch (S : AddSubmonoid I) (n : I → ℕ) (θ : G ≃* G)
    (ρ : ∀ i, G →* Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hn : ∀ i, (0 < n i ∧ (i ∈ S → IsUnit (D i))))
    (hinter : ∀ i (B : Matrix (Fin (n i)) (Fin (n i)) ℂ),
      ((∀ x, B * ρ i x = ρ i (θ x) * B) ↔
        B = 0 ∨ (i ∈ S ∧ ∃ c : ℂ, B = c • D i))) :
    ∀ (m : ℕ) (τ : G →* Matrix (Fin m) (Fin m) ℂ)
      (B : Matrix (Fin m) (Fin m) ℂ) (F : Finset I) (r : I → ℕ)
      (E : ∀ i, Fin (r i) → Matrix (Fin m) (Fin (n i)) ℂ)
      (P : ∀ i, Fin (r i) → Matrix (Fin (n i)) (Fin m) ℂ),
      (∀ x, B * τ x = τ (θ x) * B) →
      (∀ i, (i ∈ F ↔ 0 < r i)) →
      (∀ i j x, τ x * E i j = E i j * ρ i x ∧ P i j * τ x = ρ i x * P i j) →
      (∀ i j k, P i j * E i k = if j = k then 1 else 0) →
      (∀ i (U : Matrix (Fin m) (Fin (n i)) ℂ),
        ((∀ x, τ x * U = U * ρ i x) →
          ∃ v : Fin (r i) → ℂ, U = ∑ j, v j • E i j)) →
      (∑ i ∈ F, ∑ j, E i j * P i j) = 1 →
      ∃ L : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ,
        (∀ i ∈ F, (i ∈ S → ∀ j, B * E i j = (∑ k, L i k j • E i k) * D i)) ∧
        ∀ x, Matrix.trace (τ x * B) =
          ∑ i ∈ F, if i ∈ S then Matrix.trace (L i) * Matrix.trace (ρ i x * D i) else 0 := by
  intro m τ B F r E P hB _ hEP hPE hs hsum
  have cols (i : I) (j : Fin (r i)) :
      ∃ v : Fin (r i) → ℂ, i ∈ S → B * E i j = (∑ k, v k • E i k) * D i := by
    by_cases hi : i ∈ S
    · have hD := (hinter i (D i)).mpr (Or.inr ⟨hi,1,(one_smul ℂ (D i)).symm⟩)
      obtain ⟨v,hv⟩ := Branch.column hB hD ((hn i).2 hi) (E i)
        (fun k x => (hEP i k x).1) (hs i) j
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose v hv using cols
  let L (i : I) : Matrix (Fin (r i)) (Fin (r i)) ℂ := Matrix.of fun k j => v i j k
  refine ⟨L, fun i _ hi j => hv i j hi, ?_⟩
  intro x
  calc
    _ = Matrix.trace (τ x * B * (∑ i ∈ F, ∑ j, E i j * P i j)) := by
      rw [hsum, Matrix.mul_one]
    _ = ∑ i ∈ F, ∑ j, Matrix.trace (ρ i x * (P i j * (B * E i j))) := by
      simp only [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact Branch.trace_block (E i j) (P i j) x (hEP i j x).2 B
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        conv_rhs => rw [Matrix.trace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Branch.block_scalar (E i) (P i) (hPE i) (v i j) j (hv i j hi),
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        rfl
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hzero := ((hinter i _).mp
          (Branch.block_twisted hB (E i j) (P i j) (hEP i j))).resolve_right (fun h => hi h.1)
        rw [hzero, Matrix.mul_zero, Matrix.trace_zero]

end WS
end
end

-- 对扭范数的前缀积归纳。
section
namespace WS

variable {G H : Type} [Group G] [Group H]

def twistProd (k : ℕ) (b : G ≃* G) (x : G) : G :=
  (List.ofFn fun i : Fin k => (b ^ i.val) x).prod

theorem twistProd_succ (k : ℕ) (b : G ≃* G) (x : G) :
    twistProd (k+1) b x = twistProd k b x * (b^k) x := by
  unfold twistProd
  rw [List.ofFn_succ', List.prod_concat]
  rfl

variable {θ : G ≃* G} {η : H ≃* H} {f : G →* H} {a : H}

theorem twist_intertwine (h : ∀ x, f (θ x) * a = a * η (f x)) (k : ℕ) (x : G) :
    f ((θ ^ k) x) * twistProd k η a = twistProd k η a * (η ^ k) (f x) := by
  induction k generalizing x with
  | zero => simp [twistProd]
  | succ k ih =>
    rw [twistProd_succ, pow_succ, pow_succ]
    change f ((θ ^ k) (θ x)) * (twistProd k η a * (η ^ k) a) =
      (twistProd k η a * (η ^ k) a) * (η ^ k) (η (f x))
    rw [← mul_assoc,ih,mul_assoc,← map_mul,h,map_mul,mul_assoc]

theorem twist_factor (h : ∀ x, f (θ x) * a = a * η (f x)) (k : ℕ) (x : G) :
    twistProd k η (f x * a) = f (twistProd k θ x) * twistProd k η a := by
  induction k with
  | zero => simp [twistProd]
  | succ k ih =>
    rw [twistProd_succ,twistProd_succ,twistProd_succ,ih,map_mul,map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (twistProd k η a),← twist_intertwine h k x,mul_assoc]

end WS
end

-- 对易可对角化矩阵的乘积可对角化。
section
noncomputable section
open scoped Classical
namespace WS
open Matrix Module

variable {K : Type} [Field K] {n : ℕ}

def Diag (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) K) (v : Fin n → K), IsUnit P ∧ A * P = P * diagonal v

def eigSpan (A : Matrix (Fin n) (Fin n) K) : Submodule K (Fin n → K) :=
  Submodule.span K {x | ∃ t : K, A *ᵥ x = t • x}

theorem diag_of_span {A : Matrix (Fin n) (Fin n) K} (h : eigSpan A = ⊤) :
    Diag A := by
  let S := {x | ∃ t : K, A *ᵥ x = t • x}
  obtain ⟨T,hT,hsp,hli⟩ := exists_linearIndependent K S
  have hb : ⊤ ≤ Submodule.span K (Set.range ((↑) : T → Fin n → K)) := by
    rw [Subtype.range_coe,hsp]
    exact h.ge
  let b := Basis.mk hli hb
  let e := b.indexEquiv (Pi.basisFun K (Fin n))
  let B := b.reindex e
  have he (i : Fin n) : ∃ t : K, A *ᵥ B i = t • B i := by
    rw [show B i = (e.symm i).val by simp only [B,b,Basis.reindex_apply,Basis.mk_apply]]
    exact hT (e.symm i).property
  choose v hv using he
  let P := Matrix.of fun i j => B j i
  refine ⟨P,v,Matrix.linearIndependent_col_iff_isUnit.mp B.linearIndependent,?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  change (A *ᵥ B j) i = B j i * v j
  rw [hv,Pi.smul_apply,smul_eq_mul,mul_comm]

def slice (v z : Fin n → K) (d : K) : Fin n → K := fun i => if v i = d then z i else 0

theorem slice_sum (v z : Fin n → K) :
    (∑ d ∈ Finset.univ.image v, slice v z d) = z := by
  funext i
  rw [Finset.sum_apply]
  simp [slice,Finset.mem_image]

theorem slice_eigen (v z : Fin n → K) (d : K) :
    diagonal v *ᵥ slice v z d = d • slice v z d := by
  funext i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  by_cases h : v i = d <;> simp [slice,h]

theorem slice_eigen_of_commute {v z : Fin n → K} {C : Matrix (Fin n) (Fin n) K}
    (h : diagonal v * C = C * diagonal v) {t : K} (ht : C *ᵥ z = t • z) (d : K) :
    C *ᵥ slice v z d = t • slice v z d := by
  have hz (i j : Fin n) (hne : v i ≠ v j) : C i j = 0 := by
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) h
    rw [diagonal_mul,mul_diagonal,mul_comm (C i j)] at he
    exact (mul_eq_zero.mp (show (v i - v j) * C i j = 0 by
      rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hne)
  funext i
  have he : (C *ᵥ slice v z d) i = if v i = d then (C *ᵥ z) i else 0 := by
    change (∑ j, C i j * slice v z d j) = if v i = d then ∑ j, C i j * z j else 0
    by_cases hi : v i = d
    · rw [ite_eq_left hi]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : v i = v j
      · simp [slice,← he,hi]
      · simp [hz i j he]
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro j _
      by_cases he : v i = v j
      · simp [slice,← he,hi]
      · simp [hz i j he]
  rw [he,ht]
  by_cases hi : v i = d <;> simp [slice,hi]

theorem diag_mul {A B : Matrix (Fin n) (Fin n) K} (hc : A * B = B * A)
    (hA : Diag A) (hB : Diag B) : Diag (A * B) := by
  obtain ⟨P,v,hP,hv⟩ := hA
  obtain ⟨Q,w,hQ,hw⟩ := hB
  let C := P⁻¹ * (B * P)
  have hP' : P * C = B * P :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)
  have hd : diagonal v * C = C * diagonal v := by
    apply hP.mul_left_cancel
    calc
      _ = A * (P * C) := by rw [← Matrix.mul_assoc,← hv,Matrix.mul_assoc]
      _ = B * (P * diagonal v) := by rw [hP',← Matrix.mul_assoc,hc,Matrix.mul_assoc,hv]
      _ = _ := by rw [← Matrix.mul_assoc,← hP',Matrix.mul_assoc]
  have hcol (j : Fin n) : Q.col j ∈ eigSpan (A * B) := by
    obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hP (Q.col j)
    have he : C *ᵥ z = w j • z := by
      apply Matrix.mulVec_injective_of_isUnit hP
      rw [mulVec_mulVec,hP',← mulVec_mulVec,hz,mulVec_smul,hz]
      funext i
      change (B * Q) i j = w j * Q i j
      rw [hw,Matrix.mul_diagonal,mul_comm]
    have hm (d : K) : P *ᵥ slice v z d ∈ eigSpan (A * B) := by
      apply Submodule.subset_span
      refine ⟨w j * d,?_⟩
      have ha : A *ᵥ (P *ᵥ slice v z d) = d • (P *ᵥ slice v z d) := by
        rw [mulVec_mulVec,hv,← mulVec_mulVec,slice_eigen,mulVec_smul]
      have hb : B *ᵥ (P *ᵥ slice v z d) = w j • (P *ᵥ slice v z d) := by
        rw [mulVec_mulVec,← hP',← mulVec_mulVec,slice_eigen_of_commute hd he,mulVec_smul]
      rw [← mulVec_mulVec,hb,mulVec_smul,ha,smul_smul]
    rw [← hz,← slice_sum v z,mulVec_sum]
    exact (eigSpan _).sum_mem fun d _ => hm d
  apply diag_of_span
  apply top_unique
  intro x _
  obtain ⟨z,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hQ x
  have he : Q *ᵥ z = ∑ i, z i • Q.col i := by
    funext j
    rw [Finset.sum_apply]
    change (∑ i, Q j i * z i) = _
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.col_apply,mul_comm]
  rw [he]
  exact (eigSpan _).sum_mem fun i _ => (eigSpan _).smul_mem _ (hcol i)

end WS
end
end

-- 在公共周期处比较陪集范数，并逐项保留半单部分和幺幂部分。
section
namespace WS

theorem norm_map :
    (∀ (G H : Type) [Group G] [Group H] (m n k : ℕ)
      (σ : G →* Matrix (Fin m) (Fin m) ℂ)
      (τ : H →* Matrix (Fin n) (Fin n) ℂ)
      (θ : G ≃* G) (η : H ≃* H) (f : G →* H) (a : H),
      let semi := fun (d : ℕ) (x : Matrix (Fin d) (Fin d) ℂ) =>
        ∃ (P : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ),
          IsUnit P ∧ x * P = P * Matrix.diagonal v
      let norm := fun {J : Type} [Group J] (b : J ≃* J) (x : J) =>
        (List.ofFn fun i : Fin k => (b ^ i.val) x).prod
      let F := fun x => f x * a
      0 < k → θ ^ k = 1 → η ^ k = 1 →
      (∀ x, f (θ x) * a = a * η (f x)) →
      semi n (τ (norm η a)) →
      (∀ x, (semi m (σ x) → semi n (τ (f x)))) →
      (∀ x, ((σ x - 1) ^ m = 0 → (τ (f x) - 1) ^ n = 0)) →
      (∀ x, (semi m (σ (norm θ x)) → semi n (τ (norm η (F x))))) ∧
      (∀ x s u : G, (x = u * s → u * s = s * θ u →
        (σ u - 1) ^ m = 0 → semi m (σ (norm θ s)) →
        F x = f u * F s ∧ f u * F s = F s * η (f u) ∧
          (τ (f u) - 1) ^ n = 0 ∧ semi n (τ (norm η (F s)))))) := by
  intro G H _ _ m n k σ τ θ η f a semi norm F _ hθ hη hf ha hs hu
  have hc (x : G) : f x * twistProd k η a = twistProd k η a * f x := by
    have h := twist_intertwine hf k x
    rw [hθ, hη] at h
    exact h
  have hm (x : G) (hx : semi m (σ (norm θ x))) : semi n (τ (norm η (F x))) := by
    change Diag (τ (twistProd k η (f x * a)))
    rw [twist_factor hf, map_mul]
    apply diag_mul _ (hs _ hx) ha
    rw [← map_mul,← map_mul]
    exact congrArg τ (hc (norm θ x))
  refine ⟨hm,?_⟩
  intro x s u he ht hn hw
  refine ⟨?_,?_,hu u hn,hm s hw⟩
  · unfold F
    rw [he,map_mul,mul_assoc]
  · unfold F
    rw [← mul_assoc,← map_mul,ht,map_mul,mul_assoc,hf,mul_assoc]

end WS
end

theorem Conjectures.LanglandsBridges.WeilSatakeTwistedBranching : (by
  classical
  exact
    (∀ (V W H : Type) [Group W] [TopologicalSpace W] [Group H] [TopologicalSpace H]
      (I : V → Subgroup W) (b : W →* H) (S : Set V),
      (Sᶜ).Finite → Continuous b →
      (∀ O : Set W, (IsOpen O → 1 ∈ O → {v | ¬ (I v : Set W) ⊆ O}.Finite)) →
      (∃ O : Set H, IsOpen O ∧ 1 ∈ O ∧
        ∀ L : Subgroup H, ((L : Set H) ⊆ O → L = ⊥)) →
      {v | v ∉ S ∨ ¬ I v ≤ b.ker}.Finite) ∧
    (∀ (G I : Type) [Group G] [AddCommMonoid I] (S : AddSubmonoid I)
      (d l : ℕ) (w : ↥S →+ (Fin d → ℤ)) (A : Matrix (Fin l) (Fin d) ℤ)
      (h n : I → ℕ) (θ : G ≃* G)
      (ρ : ∀ i, G →* Matrix (Fin (n i)) (Fin (n i)) ℂ)
      (D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)
      (Z : Subalgebra ℂ (G → ℂ)),
      let M := fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ
      let tr := fun i (B : M i) (x : G) => Matrix.trace (ρ i x * B)
      let C := fun i => tr i (D i)
      let sum := fun (F : Finset I) (B : ∀ i, M i) => ∑ i ∈ F, tr i (B i)
      Function.Injective w →
      (∀ x, (x ∈ Set.range w ↔ ∀ i, 0 ≤ (A.mulVec x) i)) →
      (∀ i, (0 < n i ∧ (i ∈ S → IsUnit (D i)))) → C 0 = 1 →
      (∀ i j, h (i+j) = h i + h j) →
      (∀ i (B : M i), ((∀ x, B * ρ i x = ρ i (θ x) * B) ↔
        B = 0 ∨ (i ∈ S ∧ ∃ c : ℂ, B = c • D i))) →
      (∀ F B, (sum F B = 0 → ∀ i ∈ F, B i = 0)) →
      (∀ f, (f ∈ Z ↔ (∃ F B, f = sum F B) ∧
        ∀ x y, f (y * x * (θ y)⁻¹) = f x)) →
      (∀ i ∈ S, ∀ j ∈ S, ∃ F B,
        C i * C j - C (i+j) = sum F B ∧ ∀ a ∈ F, h a < h (i+j)) →
      let c := fun i : ↥S => C i.val
      (LinearIndependent ℂ c ∧ Submodule.span ℂ (Set.range c) = Z.toSubmodule ∧
        (∃ F : Finset ↥S, AddSubmonoid.closure (F : Set ↥S) = ⊤) ∧
        (∀ F : Finset ↥S, (AddSubmonoid.closure (F : Set ↥S) = ⊤ →
          Algebra.adjoin ℂ (c '' (F : Set ↥S)) = Z)) ∧
        (∀ (m : ℕ) (τ : G →* Matrix (Fin m) (Fin m) ℂ)
          (B : Matrix (Fin m) (Fin m) ℂ) (F : Finset I) (r : I → ℕ)
          (E : ∀ i, Fin (r i) → Matrix (Fin m) (Fin (n i)) ℂ)
          (P : ∀ i, Fin (r i) → Matrix (Fin (n i)) (Fin m) ℂ),
          (∀ x, B * τ x = τ (θ x) * B) →
          (∀ i, (i ∈ F ↔ 0 < r i)) →
          (∀ i j x, τ x * E i j = E i j * ρ i x ∧ P i j * τ x = ρ i x * P i j) →
          (∀ i j k, P i j * E i k = if j = k then 1 else 0) →
          (∀ i (U : Matrix (Fin m) (Fin (n i)) ℂ),
            ((∀ x, τ x * U = U * ρ i x) →
              ∃ v : Fin (r i) → ℂ, U = ∑ j, v j • E i j)) →
          (∑ i ∈ F, ∑ j, E i j * P i j) = 1 →
          ∃ L : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ,
            (∀ i ∈ F, (i ∈ S → ∀ j, B * E i j = (∑ k, L i k j • E i k) * D i)) ∧
            ∀ x, Matrix.trace (τ x * B) =
              ∑ i ∈ F, if i ∈ S then Matrix.trace (L i) * C i x else 0))) ∧
    (∀ (G H : Type) [Group G] [Group H] (m n k : ℕ)
      (σ : G →* Matrix (Fin m) (Fin m) ℂ)
      (τ : H →* Matrix (Fin n) (Fin n) ℂ)
      (θ : G ≃* G) (η : H ≃* H) (f : G →* H) (a : H),
      let semi := fun (d : ℕ) (x : Matrix (Fin d) (Fin d) ℂ) =>
        ∃ (P : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ),
          IsUnit P ∧ x * P = P * Matrix.diagonal v
      let norm := fun {J : Type} [Group J] (b : J ≃* J) (x : J) =>
        (List.ofFn fun i : Fin k => (b ^ i.val) x).prod
      let F := fun x => f x * a
      0 < k → θ ^ k = 1 → η ^ k = 1 →
      (∀ x, f (θ x) * a = a * η (f x)) →
      semi n (τ (norm η a)) →
      (∀ x, (semi m (σ x) → semi n (τ (f x)))) →
      (∀ x, ((σ x - 1) ^ m = 0 → (τ (f x) - 1) ^ n = 0)) →
      (∀ x, (semi m (σ (norm θ x)) → semi n (τ (norm η (F x))))) ∧
      (∀ x s u : G, (x = u * s → u * s = s * θ u →
        (σ u - 1) ^ m = 0 → semi m (σ (norm θ s)) →
        F x = f u * F s ∧ f u * F s = F s * η (f u) ∧
          (τ (f u) - 1) ^ n = 0 ∧ semi n (τ (norm η (F s)))))) ∧
    (∀ (V G H : Type) [Group G] [Group H]
      (A : V → Subalgebra ℂ (G → ℂ)) (B : V → Subalgebra ℂ (H → ℂ))
      (reg : V → Subalgebra ℂ (G → ℂ)) (Ω : V → Set H)
      (θ : V → G ≃* G) (η : V → H ≃* H) (f : G →* H)
      (a : V → H) (x : V → G) (y : V → H),
      let F := fun v t => f t * a v
      let eq := fun v => ∃ z : H, y v = z * F v (x v) * (η v z)⁻¹
      (∀ v t, f (θ v t) * a v = a v * η v (f t)) →
      (∀ v (b : ↥(B v)) h t, b.val (h * t * (η v h)⁻¹) = b.val t) →
      (∀ v (b : ↥(B v)), b.val ∘ F v ∈ reg v) →
      (∀ v p, (p ∈ A v ↔ p ∈ reg v ∧ ∀ g t, p (g * t * (θ v g)⁻¹) = p t)) →
      (∀ v, y v ∈ Ω v ∧ F v (x v) ∈ Ω v) →
      (∀ v h, (h ∈ Ω v → ∀ k ∈ Ω v,
        ((∀ b : ↥(B v), b.val h = b.val k) → ∃ z : H, h = z * k * (η v z)⁻¹))) →
      ∃! r : ∀ v, ↥(B v) →ₐ[ℂ] ↥(A v),
        (∀ v b g, (r v b).val g = b.val (F v g)) ∧
        ∀ U : Set V, ((∀ T : Finset V, ((T : Set V) ⊆ U → ∀ b : ∀ v, ↥(B v),
          (∏ v ∈ T, (b v).val (y v)) = ∏ v ∈ T, (r v (b v)).val (x v))) ↔
          ∀ v ∈ U, eq v))) := by
  classical
  refine ⟨WS.good, ?_, WS.norm_map, WS.pullback⟩
  intro G I _ _ S d l w A h n θ ρ D Z M tr C sum hw ha hn h0 hh hinter hsep hmem htop
  have H : WS.Hyp S h θ ρ D Z := ⟨hn,h0,hh,hinter,hsep,hmem,htop⟩
  exact ⟨WS.independent H, WS.span_eq H, WS.fg S d l w A hw ha,
    WS.generated H, WS.branch S n θ ρ D hn hinter⟩
