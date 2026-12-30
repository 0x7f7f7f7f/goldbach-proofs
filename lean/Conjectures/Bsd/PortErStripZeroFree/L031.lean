import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L017

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Fibres/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology Fibres
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {F : Lin} [Tensor F]

namespace Curve
variable (c : Curve L Z)

abbrev Valued (F : Lin) [Tensor F] := PPoint c.C.toClass c.Alg F

def place (v : L.Place) : c.Valued (Fib v) :=
  ⟨fun X => val v X, fun _ _ _ => c.alg_of_const, by simp, fun _ _ => (val v).le_comap, fun g _ _ => val_perm v g _,
    fun f _ h => val_map v f (c.C.neutral h)⟩

@[simp] theorem place_apply (v : L.Place) (X : L.Sub ι) : c.place v X = val v X := rfl

def Meet (x : c.Valued F) (s : Z) (x' : c.Valued F) (s' : Z) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (B : L.Sub ι), c.Alg B → x (c.tr s B) = x' (c.tr s' B)

def periods (x : c.Valued F) : Subgroup Z where
  carrier := {u | ∀ ⦃ι : Type⦄ [Finite ι] (B : L.Sub ι), c.Alg B → x (c.tr u B) = x B}
  one_mem' := by simp
  mul_mem' h h' _ _ B m := by rw [← c.tr_tr, h' _ (c.alg_tr _ m), h _ m]
  inv_mem' {u} h _ _ B m := by simpa using (h _ (c.alg_tr u⁻¹ m)).symm

def stab (v : L.Place) : Subgroup Z := c.periods (c.place v)

variable {x : c.Valued F} {v : L.Place} {u z z' : Z}

theorem mem_periods : u ∈ c.periods x ↔ ∀ ⦃ι : Type⦄ [Finite ι] (B : L.Sub ι), c.Alg B → x (c.tr u B) = x B := .rfl
theorem mem_stab : u ∈ c.stab v ↔ ∀ ⦃ι : Type⦄ [Finite ι] (B : L.Sub ι), c.Alg B → val v (c.tr u B) = val v B := .rfl

theorem isClosed_periods (x : c.Valued F) : IsClosed (c.periods x : Set Z) := isClosed_of_closure_subset fun _ h _ _ B m =>
  closure_minimal (fun _ h => c.mem_periods.1 h B m) (isClosed_eq (x.continuous (c.alg_tr · m) (c.continuous_tr B)) continuous_const) h

theorem isClosed_stab (v : L.Place) : IsClosed (c.stab v : Set Z) := c.isClosed_periods _

theorem meet_self : c.Meet x z x z' ↔ z⁻¹ * z' ∈ c.periods x :=
  ⟨fun h _ _ B m => by simpa using (h _ (c.alg_tr z⁻¹ m)).symm, fun h _ _ B m => by simpa using (h _ (c.alg_tr z m)).symm⟩

theorem val_tr_mul (h : u ∈ c.stab v) (z : Z) (B : L.Sub ι) : val v (c.tr (z * u) B) = val v (c.tr z B) := by
  by_cases m : c.Alg B
  · simpa using h _ (c.alg_tr z m)
  · simp [c.tr_of_not_alg m]

end Curve

class Fibres (c : Curve L Z) [MovingDivisors c] : Prop where
  enough_sections {ι : Type} [Finite ι] {B : L.Sub ι} {ε} : c.Reg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
    ∀ᶠ k in atTop, ∀ (v : L.Place) (S) (N : (Fib v).Sub (Fin k)), On Sᶜ B → On S N →
      (rk B - ε) * corank N - ε ≤ exc (val v (c.σ.Γ k (sheaf B))) (N.left ι)
  tendsto_overlap {F : Lin} [Tensor F] {x x' : c.Valued F} {D' D E' E : c.Div} {S S' : Set Z} :
    (∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x X = x' X) → D' ≤ D → E' ≤ E → IsCompact S → IsCompact S' →
    D.EqOff D' S → E.EqOff E' S' → (∀ s ∈ S, ∀ s' ∈ S', ¬c.Meet x s x' s') →
    Tendsto (fun k => overlap (x (D'.K k)) (x (D.K k)) (x' (E'.K k)) (x' (E.K k))) atTop (𝓝 0)
  tendsto_corank {F : Lin} [Tensor F] {β : Type} [Fintype β] {x : β → c.Valued F} {D : β → c.Div} {S : β → Set Z} :
    (∀ i j, ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x i X = x j X) → (∀ i, IsCompact (S i)) → (∀ i, (D i).PureOn (S i)) →
    (Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, ¬c.Meet (x i) s (x j) s') →
    Tendsto (fun k => corank (inter fun i => x i ((D i).K k))) atTop (𝓝 (∑ i, (D i).mass))
  bounded_width {D : c.Div} {S : Set Z} (β β' : Type) [Finite β] [Finite β'] {ε} : IsCompact S → D.PureOn S → 0 < ε →
    ∃ k₀ : ℕ, ∀ᶠ y : c.Point in c.generic, ∀ (z : β → Z) (z' : β' → Z) (v : L.Place) (k : ℕ),
      corank (val v (c.σ.T k k₀) ⊔ val v ((inter fun i => c.tr (z i) (D.K k)) ⊓ inter fun i => y (c.tr (z' i) (D.K k)))) ≤ ε
  chinese_remainders {β : Type} [Fintype β] {D : β → c.Div} {S : β → Set Z} {ε} : (∀ i, IsCompact (S i)) → (∀ i, (D i).PureOn (S i)) → 0 < ε →
    ∀ᶠ k in atTop, ∀ (v : L.Place) (z : β → Z), (Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, (s * z i)⁻¹ * (s' * z j) ∉ c.stab v) →
      corank (inter fun i => val v (c.tr (z i) ((D i).K k))) ∈ Set.Icc (∑ i, (D i).mass - ε) (∑ i, (D i).mass)
  exists_near_recurrence {r : ℝ} : 0 < r → ∃ (K : L.Sub Unit) (δ : ℝ), c.Expr K ∧ On c.σ.sitesᶜ K ∧ 0 < δ ∧
    (∀ (v : L.Place) (z z'), dist (val v (c.tr z K)) (val v (c.tr z' K)) ≤ δ → ∃ u ∈ c.stab v, dist u (z⁻¹ * z') < r) ∧
    ∀ᶠ y : c.Point in c.generic, ∀ v z z', dist (val v (c.tr z K)) (val v (y (c.tr z' K))) ≤ δ → ∃ s, y.Pure v s ∧ dist s (z⁻¹ * z') < r
  isolation {r : ℝ} : 0 < r → ∃ (U : Finset Z) (δ : ℝ), 1 ∈ U ∧ 0 < δ ∧ ∀ᶠ y : c.Point in c.generic, ∀ v z z',
    (∀ u ∈ U, dist (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ δ) → ∃ s, y.Pure v s ∧ dist s (z⁻¹ * z') < r

namespace Curve
export Fibres (enough_sections tendsto_overlap tendsto_corank bounded_width chinese_remainders exists_near_recurrence isolation)

theorem tendsto_corank_val (c : Curve L Z) [MovingDivisors c] [Fibres c] {β : Type} [Fintype β] {D : β → c.Div} {S : β → Set Z} (v : L.Place)
    (hS : ∀ i, IsCompact (S i)) (hD : ∀ i, (D i).PureOn (S i)) (h : Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, s⁻¹ * s' ∉ c.stab v) :
    Tendsto (fun k => corank (inter fun i => val v ((D i).K k))) atTop (𝓝 (∑ i, (D i).mass)) :=
  c.tendsto_corank (x := fun _ => c.place v) (by simp) hS hD (by simpa only [c.meet_self])

end Curve
end GaussianFoundations
end
end

-- Orbits/ClosedOrbits.lean
section
noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Places Filter Topology Finset Orbits Subgroup
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {v : L.Place} {u : Z} {S : Set Site}

theorem mem_stab_of_expr (h : ∀ B : L.Sub Unit, c.Expr B → On c.σ.sitesᶜ B → val v (c.tr u B) = val v B) : u ∈ c.stab v := by
  replace h (B : L.Sub Unit) (m : c.Expr B) : val v (c.tr u B) = val v B := by
    obtain ⟨g, o⟩ := exists_on_compl c.σ.countable B
    simpa [val_perm] using h _ (c.C.expr_perm g m) o
  intro ι _
  replace h (B : L.Sub ι) (m : c.Expr B) : c.place v (c.tr u B) = c.place v B := by
    cases isEmpty_or_nonempty ι
    · apply GaussianFoundations.Lin.Sub.ext; intro x; simp [Subsingleton.elim x 0]
    obtain ⟨S, n, o⟩ := exists_on B
    obtain ⟨Φ, p, k, o'⟩ := c.C.ample.exists_packing ι n
    have a := c.alg_of_expr m
    have b := c.alg_of_const k
    have i := On.indep_compl o o'
    have j := On.indep_compl (c.on_tr u o) o'
    have e := h (pack Φ B) (c.Expr.pack (Class.le_adjoin _ _ k) m)
    rw [show c.tr u (pack Φ B) = pack Φ (c.tr u B) by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [pack], ← c.place_apply, ← c.place_apply,
      (c.place v).map_pack k p a i, (c.place v).map_pack k p (c.alg_tr u a) j, ← dist_eq_zero,
      ((c.place v).isPacking k p).dist_pack ((c.place v).indep (c.alg_tr u a) b j) ((c.place v).indep a b i)] at e
    simpa [Nat.card_pos.ne'] using e
  intro B m
  obtain ⟨Y, e, t⟩ := Class.closure_iff_seq.1 m
  have k := (val v).continuous (ι := ι) |>.tendsto
  exact tendsto_nhds_unique (((k _).comp (((c.tr u).tendsto_iff (.of_forall fun n => c.alg_of_expr (e n)) m).2 t)).congr fun n => h _ (e n)) ((k _).comp t)

variable (c) in
structure Family where
  ι : Type
  [fintype : Fintype ι]
  Y : ι → L.Sub Unit
  expr (i) : c.Expr (Y i)
  off (i) : On c.σ.sitesᶜ (Y i)

namespace Family
instance fgx271_1 : FoundationFieldType (@fintype) := @fintype
variable (𝒴 𝒴' : c.Family)

def span (v : L.Place) (z : Z) : (Fib v).Sub Unit := univ.sup fun i => val v (c.tr z (𝒴.Y i))

def share (v : L.Place) (z : Z) : ℝ := rk (𝒴.span v z)

def sections (u : Z) (k : ℕ) : L.Sub (Fin k) := univ.sup fun i => (c.σ.Γ k (Sheaf.Core.sheaf (c.tr u (𝒴.Y i)))).reindex (.prodPUnit _)

theorem const_sections (u k) : c.C (𝒴.sections u k) := c.C.toClass.finsetSup fun _ _ => c.C.toClass.reindex (c.σ.const_Γ ..)

theorem dom (u i) : c.σ.Dom (Sheaf.Core.sheaf (c.tr u (𝒴.Y i))) :=
  c.σ.dom_sheaf (c.reg_of_alg (c.alg_tr u (c.alg_of_expr (𝒴.expr i)))) (c.on_tr u (𝒴.off i))

theorem continuous_share (v) : Continuous (𝒴.share v) :=
  continuous_rk.comp (.finset_sup_apply fun _ _ => (val v).continuous.comp (c.continuous_tr _))

theorem share_mul (h : u ∈ c.stab v) (z) : 𝒴.share v (z * u) = 𝒴.share v z := by simp only [share, span, c.val_tr_mul h]

theorem on_span (h : ∀ i, On S (𝒴.Y i)) (v z) : On S (𝒴.span v z) := (On S).finsetSup fun i _ => on_val v (c.on_tr z (h i))

theorem exists_one : ∃ 𝒴 : c.Family, ∀ v z, 𝒴.share v z = 1 := ⟨⟨Unit, fun _ => ⊤, by simp, by simp⟩, by simp [share, span]⟩

theorem exists_copy : ∃ (𝒲 : c.Family) (S : Set Site), (∀ i, On S (𝒴.Y i)) ∧ (∀ i, On Sᶜ (𝒲.Y i)) ∧ 𝒲.share = 𝒴'.share := by
  obtain ⟨S, n, o⟩ := exists_on_family 𝒴.Y
  obtain ⟨T, n', o'⟩ := exists_on_family 𝒴'.Y
  obtain ⟨g, d⟩ := Site.exists_disjoint n' (c.σ.countable.union n)
  rw [Set.disjoint_union_left] at d
  refine ⟨⟨𝒴'.ι, fun i => perm g (𝒴'.Y i), fun i => c.C.expr_perm g (𝒴'.expr i), fun i => On.compl (On.image (o' i) g) d.1⟩, S, o,
    fun i => On.compl (On.image (o' i) g) d.2, ?_⟩
  ext; simp only [share, span, c.tr_perm, val_perm, ← Hom.map_finsetSup, Emb.rk_eq]

theorem exists_mul : ∃ 𝒲 : c.Family, (∀ v z, 𝒲.share v z = 𝒴.share v z * 𝒴'.share v z) ∧ ∀ u k, 𝒲.sections u k ≤ 𝒴.sections u k := by
  obtain ⟨𝒲, S, a, b, e⟩ := 𝒴.exists_copy 𝒴'
  let P : c.Family := ⟨𝒴.ι × 𝒲.ι, fun i => 𝒴.Y i.1 ⊓ 𝒲.Y i.2, fun _ => c.Expr.inf (𝒴.expr _) (𝒲.expr _), fun _ => (On _).inf (𝒴.off _) (𝒲.off _)⟩
  refine ⟨P, fun v z => ?_, fun u k => Finset.sup_le fun i _ => le_sup_of_le (mem_univ i.1) <| reindex_mono <|
    c.σ.Γ_mono (P.dom u i) (𝒴.dom u i.1) (Sheaf.sheaf_mono (c.isBundle_of_expr (c.expr_tr u (𝒴.expr _)))
      ((c.tr u).mono (c.alg_of_expr (P.expr i)) (c.alg_of_expr (𝒴.expr _)) inf_le_left))⟩
  rw [← e, share, share, share, ← (On.indep_compl (𝒴.on_span a v z) (𝒲.on_span b v z)).rk_inf]
  congr 1
  refine (sup_product_left univ univ _).trans (.trans (sup_congr rfl fun i _ => ?_)
    (isProduct_inf.finsetSup fun i _ => On.indep_compl (on_val v (c.on_tr z (a i))) (𝒲.on_span b v z)).symm)
  have k j := On.indep_compl (c.on_tr z (a i)) (c.on_tr z (b j))
  refine .trans (sup_congr rfl fun j _ => ?_) (isProduct_inf.flip.finsetSup fun j _ => indep_val v (k j)).symm
  simpa [P, c.alg_of_expr, 𝒴.expr, 𝒲.expr] using val_inf_pow v (k j)

theorem exists_union : ∃ 𝒲 : c.Family, ∀ v z, 𝒲.share v z = 1 - (1 - 𝒴.share v z) * (1 - 𝒴'.share v z) := by
  obtain ⟨𝒲, S, a, b, e⟩ := 𝒴.exists_copy 𝒴'
  refine ⟨⟨𝒴.ι ⊕ 𝒲.ι, Sum.elim 𝒴.Y 𝒲.Y, Sum.rec 𝒴.expr 𝒲.expr, Sum.rec 𝒴.off 𝒲.off⟩, fun v z => ?_⟩
  rw [← e, share, share, share, ← (On.indep_compl (𝒴.on_span a v z) (𝒲.on_span b v z)).rk_sup]
  exact congrArg rk (sup_disjSum univ univ _)

end Family

theorem conj_mem_stab {v' θ} (e : ∀ (𝒴 : c.Family) z, 𝒴.share v z = 𝒴.share v' (z * θ)) (h : u ∈ c.stab v) : θ⁻¹ * u * θ ∈ c.stab v' :=
  mem_stab_of_expr fun B m o => by
    have := e ⟨Bool, fun i => c.tr (cond i (θ⁻¹ * u) θ⁻¹) B, fun _ => c.expr_tr _ m, fun _ => c.on_tr _ o⟩ 1
    simp only [Family.share, Family.span, Fintype.univ_bool, sup_insert, sup_singleton, cond, c.tr_tr, mul_one, one_mul, c.val_tr_mul h,
      inv_mul_cancel, c.tr_one, rk_sup_eq_dist, Spec.rk_eq, c.rk_tr, dist_self] at this
    exact dist_eq_zero.1 (by linarith)

variable (c) in
structure Periodic where
  place : L.Place
  period : Z
  pos : 0 < Z.pos period
  stab_eq : c.stab place = zpowers period

instance Periodic.setoid : Setoid c.Periodic where
  r v v' := ∃ θ, ∀ (𝒴 : c.Family) z, 𝒴.share v.place z = 𝒴.share v'.place (z * θ)
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨θ, e⟩ => ⟨θ⁻¹, by simp [e]⟩, fun ⟨θ, e⟩ ⟨θ', e'⟩ => ⟨θ * θ', by simp [e, e', mul_assoc]⟩⟩

variable (c) in
abbrev Orbit : Type := Quotient (Periodic.setoid (c := c))

def Orbit.period (γ : c.Orbit) : Z := γ.out.period

namespace Periodic

theorem isConj {v v' : c.Periodic} : v ≈ v' → IsConj v.period v'.period := fun ⟨θ, e⟩ => by
  obtain ⟨m, a⟩ := mem_zpowers_iff.1 (v'.stab_eq ▸ conj_mem_stab e (v.stab_eq ▸ mem_zpowers v.period))
  obtain ⟨n, b⟩ := mem_zpowers_iff.1 (v.stab_eq ▸ conj_mem_stab (v' := v.place) (θ := θ⁻¹) (by simp [e]) (v'.stab_eq ▸ mem_zpowers v'.period))
  have p : m * Z.pos v'.period = Z.pos v.period := by simpa using congrArg Z.pos a
  have q : n * Z.pos v.period = Z.pos v'.period := by simpa using congrArg Z.pos b
  rw [← p, ← mul_assoc, mul_eq_right₀ v'.pos.ne'] at q
  obtain rfl := Int.eq_one_of_mul_eq_one_left (a := n) (b := m) (le_of_lt (by simpa [← p, v'.pos] using v.pos)) (mod_cast q)
  exact isConj_iff.2 ⟨θ⁻¹, by simp [← a]⟩

theorem period_mk [IsMulCommutative Z] (v : c.Periodic) : Orbit.period ⟦v⟧ = v.period := by
  obtain ⟨θ, e⟩ := isConj_iff.1 (isConj (Quotient.mk_out v))
  rwa [mul_comm' θ, mul_inv_cancel_right] at e

theorem shares : Shares fun (𝒴 : c.Family) (v : c.Periodic) => 𝒴.share v.place where
  boolean := ⟨fun _ _ => ⟨rk_nonneg _, rk_le_one _⟩, ⟨⟨Empty, nofun, nofun, nofun⟩, by simp [Family.share, Family.span]⟩,
    Family.exists_one.imp fun _ e _ => e _ _, fun 𝒴 𝒴' => (𝒴.exists_mul 𝒴').imp fun _ e _ => e.1 _ _, fun 𝒴 𝒴' => (𝒴.exists_union 𝒴').imp fun _ e _ => e _ _⟩
  continuous 𝒴 _ := 𝒴.continuous_share _
  translate 𝒴 u := ⟨⟨𝒴.ι, fun i => c.tr u (𝒴.Y i), fun i => c.expr_tr u (𝒴.expr i), fun i => c.on_tr u (𝒴.off i)⟩, by simp [Family.share, Family.span]⟩
  periodic v := ⟨v.period, v.pos, fun 𝒴 z n => 𝒴.share_mul (by simp [v.stab_eq]) z⟩

theorem eq_of_mem (v : c.Periodic) {s s' : Z} (m : s ∈ domain v.period) (m' : s' ∈ domain v.period) (h : s⁻¹ * s' ∈ c.stab v.place) : s = s' := by
  obtain ⟨n, e⟩ := mem_zpowers_iff.1 (v.stab_eq ▸ h)
  obtain rfl : n = 0 := (existsUnique_domain v.pos s).unique (by simpa [e]) (by simpa)
  exact inv_mul_eq_one.1 (by simp [← e])

end Periodic
end GaussianFoundations.Curve
end
end

-- Graphs/IsolatedCode.lean
section
noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z}

theorem exists_ht_tr_le {X : L.Sub ι} (h : c.Expr X) : ∃ C, ∀ z, ht (c.tr z X) ≤ C * Z.exp z := by
  have b {ι : Type} [Finite ι] {X : L.Sub ι} (h : c.Expr X) z := c.isBundle_of_expr (c.expr_tr z h)
  refine Class.adjoin_induction (p := fun X => ∃ C, ∀ z, ht (c.tr z X) ≤ C * Z.exp z) h (fun X h => ⟨0, fun z => ?_⟩) (fun p => ?_)
    (fun X Y h h' ⟨C, l⟩ ⟨C', l'⟩ => ⟨C + C', fun z => ?_⟩) (fun f X h ⟨C, l⟩ => ⟨C, fun z => ?_⟩) fun f X h ⟨C, l⟩ => ⟨C, fun z => ?_⟩
  · rw [c.tr_const h, c.C.ht_eq h, zero_mul]
  · obtain ⟨C, l⟩ := c.ht_le
    exact ⟨C * Z.exp p.2, fun z => by simpa [Invariant.ht_perm, mul_assoc] using l (p.2 * z)⟩
  · rw [PHom.map_inf _ (c.alg_of_expr h) (c.alg_of_expr h')]; linarith [ht_inf_le (b h z) (b h' z), l z, l' z]
  · rw [PHom.map_map _ f (c.alg_of_expr h)]; exact (ht_map_le f (b h z)).trans (l z)
  · rw [PHom.map_comap _ f (c.alg_of_expr h)]; exact (ht_comap_le f (b h z)).trans (l z)

theorem excessAtDepth_perm (g) {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) (v a) : excessAtDepth (perm g X) (perm g Y) v a = excessAtDepth X Y v a := by
  rw [excAt_eq h h', excAt_eq (Invariant.bdl_perm g h) (Invariant.bdl_perm g h'), ← move_sheaf, ← move_sheaf, ← Hom.map_sup, tail_move, Emb.rk_eq]

section
variable {S : Set Site} {X Y X' Y' : L.Sub Unit}

theorem excessAtDepth_inf_le (o : On S X) (p : On S Y) (o' : On Sᶜ X') (p' : On Sᶜ Y') (b : Bdl X) (d : Bdl Y) (b' : Bdl X') (d' : Bdl Y') (v a) :
    excessAtDepth (X ⊓ X') (Y ⊓ Y') v a ≤ excessAtDepth X Y v a + excessAtDepth X' Y' v a := by
  have h := tail_anti (show sheaf X ⊓ sheaf X' ⊔ sheaf Y ⊓ sheaf Y' ≤ (sheaf X ⊔ sheaf Y) ⊓ (sheaf X' ⊔ sheaf Y') by order) v a
  rw [tail_inf ⟨S, (Lies _).sup (lies_sheaf o) (lies_sheaf p), (Lies _).sup (lies_sheaf o') (lies_sheaf p')⟩] at h
  have e := mul_nonneg (excAt_nonneg X Y v a) (tail_nonneg (sheaf X' ⊔ sheaf Y') v a)
  have e' := mul_nonneg (excAt_nonneg X' Y' v a) (sub_nonneg.2 (rk_le_one Y))
  simp only [excAt_eq b d, excAt_eq b' d', excAt_eq (Bdl.inf b b') (Bdl.inf d d'), sheaf_inf b b', sheaf_inf d d',
    Indep.rk_inf ⟨S, p, p'⟩, Nat.card_unique, Nat.cast_one] at e e' ⊢
  linarith

theorem excess_mul_rk_le_excess_inf {L : Lin} [Tensor L] {X Y X' Y' : L.Sub Unit} (o : On S X) (p : On S Y) (o' : On Sᶜ X') :
    exc X Y * rk X' ≤ exc (X ⊓ X') (Y ⊓ Y') := by
  refine le_trans ?_ (excess_mono₃ le_rfl inf_le_left)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, Indep.rk_inf ⟨S, o, o'⟩, Indep.rk_inf ⟨S, (On _).inf o p, o'⟩, sub_mul]

end

variable (c) in
theorem exists_product (U : Finset Z) : ∃ B : L.Sub Unit, c.Expr B ∧ On c.σ.sitesᶜ B ∧ 0 < rk B ∧ ∃ k > 0, ∀ᶠ y : c.Point in c.generic,
    (∀ v z z', ∀ u ∈ U, k * exc (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ exc (val v (c.tr z B)) (val v (y (c.tr z' B)))) ∧
    ∀ v z a, excessAtDepth B (y (c.tr z B)) v a ≤ ∑ u ∈ U, excessAtDepth (c.A u) (y (c.A (u * z))) v a := by
  induction U using Finset.cons_induction with
  | empty => exact ⟨⊤, by simp, by simp, by simp, 1, one_pos, .of_forall fun y => ⟨by simp, fun _ _ _ => (excessAt_le_excess ..).trans (by simp)⟩⟩
  | cons u U _ ih =>
    obtain ⟨B, e, o, r, k, k0, h⟩ := ih
    obtain ⟨S, n, s⟩ := exists_on B
    obtain ⟨g, s'⟩ := exists_on_compl (n.union c.σ.countable) (c.A u)
    have r0 : 0 < rk (c.A u) := c.gap_pos.trans_le (c.gap_le_rk u)
    have e' := c.expr_copy g u
    have o' : On Sᶜ (perm g (c.A u)) := On.mono s' (by simp)
    have a := c.alg_of_expr e
    have a' := c.alg_of_expr e'
    refine ⟨B ⊓ perm g (c.A u), c.Expr.inf e e', (On _).inf o (On.mono s' (by simp)), by rw [Indep.rk_inf ⟨S, s, o'⟩, Emb.rk_eq]; positivity,
      min (rk B) (k * rk (c.A u)), by positivity, ?_⟩
    filter_upwards [h, c.eventually_dom a, c.eventually_dom a'] with y h d d'
    simp only [(c.tr _).map_inf a a', y.emb.map_inf (y.dom_tr _ d) (y.dom_tr _ d'), Finset.forall_mem_cons, Finset.sum_cons]
    refine ⟨fun v z z' => ⟨?_, fun w m => ?_⟩, fun v z x => ?_⟩
    rotate_left 2
    · refine (excessAtDepth_inf_le s (y.on (c.on_tr z s)) o' (y.on (c.on_tr z o')) (c.isBundle_of_expr e) (y.isBundle_point_apply _) (c.isBundle_of_expr e') (y.isBundle_point_apply _) v x).trans ?_
      rw [tr_perm, y.map_perm, excessAtDepth_perm _ (c.bdl u) (y.isBundle_point_apply _), tr_code]; linarith [h.2 v z x]
    all_goals
      have i {X Y : L.Sub Unit} (h : On S X) (h' : On Sᶜ Y) : val v (X ⊓ Y) = val v X ⊓ val v Y := by simpa using val_inf_pow v ⟨S, h, h'⟩
      rw [i (c.on_tr z s) (c.on_tr z o'), i (y.on (c.on_tr z' s)) (y.on (c.on_tr z' o'))]
    · rw [inf_comm (val v _), inf_comm (val v (y _))]
      refine le_trans ?_ (excess_mul_rk_le_excess_inf (on_val v (c.on_tr z o')) (on_val v (y.on (c.on_tr z' o'))) (by rw [compl_compl]; exact on_val v (c.on_tr z s)))
      simp only [tr_perm, y.map_perm, val_perm, Emb.excess_hom_eq, tr_code, Spec.rk_eq, rk_tr]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_left ..) (by simp)
    · refine le_trans ?_ (excess_mul_rk_le_excess_inf (on_val v (c.on_tr z s)) (on_val v (y.on (c.on_tr z' s))) (on_val v (c.on_tr z o')))
      refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by simp)).trans ?_
      rw [mul_right_comm, Spec.rk_eq, rk_tr, Emb.rk_eq]; exact mul_le_mul_of_nonneg_right (h.1 v z z' w m) r0.le

structure Isolated (c : Curve L Z) where
  B : L.Sub Unit
  t₁ : ℝ
  C₀ : ℝ
  expr : c.Expr B
  off : On c.σ.sitesᶜ B
  t₁_pos : 0 < t₁
  t₁_lt : t₁ < 1 - rk B
  C₀_pos : 0 < C₀
  ht_le (z) : ht (c.tr z B) ≤ C₀ * Z.exp z
  faithful {σ} : c.tr σ B = B → σ = 1
  cork_le (z) {Q} : c.C Q → rk Q = rk B → sheafCorank (sheaf (c.tr z B) ⊔ sheaf Q) ≤ t₁
  pure : ∀ᶠ y : c.Point in c.generic, ∀ v z z', t₁ < share (sheaf (c.tr z B) ⊔ sheaf (y (c.tr z' B))) v → ∃ s, y.Pure v s ∧ dist s (z⁻¹ * z') < 1
  excAt_le : ∃ U : Finset Z, ∀ᶠ y : c.Point in c.generic, ∀ v z a, excessAtDepth B (y (c.tr z B)) v a ≤ ∑ u ∈ U, excessAtDepth (c.A u) (y (c.A (u * z))) v a

instance [MovingDivisors c] [Fibres c] : Nonempty (Isolated c) := by
  obtain ⟨U, δ, one, hδ, iso⟩ := c.isolation one_pos
  obtain ⟨B, e, o, -, k, k0, h⟩ := exists_product c U
  have a := c.alg_of_expr e
  have b z := c.isBundle_of_expr (c.expr_tr z e)
  have key : ∀ᶠ y : c.Point in c.generic, ∀ v z z', ∀ u ∈ U,
      k * dist (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ dist (val v (c.tr z B)) (val v (y (c.tr z' B))) := by
    filter_upwards [h, c.eventually_dom a] with y h d v z z' u m
    simp only [dist_eq_two_mul_excess, Spec.rk_eq, y.emb.rk_eq (y.dom_code _), y.emb.rk_eq (y.dom_tr _ d), rk_tr, c.rk_code (u * _)]
    linarith [h.1 v z z' u m]
  have faithful {σ} (f : c.tr σ B = B) : σ = 1 := by
    obtain ⟨y, n, key, d⟩ := (c.frequently_pure.and_eventually (key.and (c.eventually_dom a))).exists
    obtain ⟨v, s, -, p⟩ := nonempty_of_measure_ne_zero n
    have := key v s⁻¹ σ 1 one
    rw [p.dist_code, p.val_tr _ d, f] at this
    exact (c.injective (by simpa using nonpos_of_mul_nonpos_right (this.trans (by simp)) k0)).symm
  have gap : 0 < dist (c.tr (Z.real 1) B) B := dist_pos.2 fun f => by simpa using congrArg Z.pos (faithful f)
  have γ0 : 0 < 1 - rk B := by
    simp only [dist_eq_two_mul_excess, rk_tr, exc] at gap; linarith [rk_le_one (c.tr (Z.real 1) B ⊔ B)]
  obtain ⟨t, l, t0, t1, t2⟩ := ((lt_mem_nhds γ0).and ((lt_mem_nhds (sub_lt_self (1 - rk B) (half_pos (half_pos gap)))).and
    (lt_mem_nhds (sub_lt_self (1 - rk B) (half_pos (mul_pos k0 hδ)))))).exists_lt
  obtain ⟨C, hC⟩ := exists_ht_tr_le e
  refine ⟨B, t, max C 1, e, o, t0, l, by simp, fun z => (hC z).trans (by have := Z.exp_pos z; gcongr; simp), faithful, fun z Q q r => ?_, ?_,
    U, h.mono fun _ h => h.2⟩
  · have := dist_triangle_right (c.tr (Z.real 1) B) B Q
    rw [c.dist_tr_const _ _ q, ← c.dist_tr_const z _ q, dist_eq_two_mul_excess _ Q, exc, rk_tr] at this
    rw [sheafCorank_unit, Hom.map_sup, sat_sheaf (b z), sat_sheaf (c.finiteHeight_of_const q)]; linarith
  · filter_upwards [iso, key, c.eventually_dom a] with y iso key d v z z' s
    rw [share_sup v (b z) (y.isBundle_point_apply _), y.emb.rk_eq (y.dom_tr _ d), rk_tr, rk_tr, Nat.card_unique, Nat.cast_one] at s
    exact iso v z z' fun u m => le_of_mul_le_mul_left (by linarith [key v z z' u m]) k0

end GaussianFoundations.Graphs
end
end

-- Orbits/WeilInequality.lean
section
noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology Finset
variable {Z : Flow} {Γ : Type*} {τ : Γ → Z} {f : Z → ℝ} {m : ℝ}

theorem tendsto_exp : Tendsto Z.exp (comap Z.pos atTop) atTop := Real.tendsto_exp_atTop.comp tendsto_comap

theorem tendsto_mul (a : Z) : Tendsto (a * ·) (comap Z.pos atTop) (comap Z.pos atTop) :=
  tendsto_comap_iff.2 <| by simpa [Function.comp_def] using tendsto_atTop_add_const_left _ (Z.pos a) tendsto_comap

theorem tendsto_real : Tendsto Z.real atTop (comap Z.pos atTop) := tendsto_comap_iff.2 <| tendsto_id.congr (by simp)

variable (τ f m) in
structure Crossings : Prop where
  pos (γ) : 0 < Z.pos (τ γ)
  continuous : Continuous f
  compact : HasCompactSupport f
  nonneg (u) : 0 ≤ f u
  one : 0 < f 1
  le : ∃ C ≥ 0, ∀ᶠ z in comap Z.pos atTop, ∀ (s : Finset Γ) (k : Γ → ℕ), (∀ γ ∈ s, f (τ γ ^ k γ * z⁻¹) ≠ 0) →
    ∑ γ ∈ s, Z.pos (τ γ) * (f (τ γ ^ k γ * z⁻¹) - C / √(Z.exp z)) ≤ m * Z.exp z + C * √(Z.exp z)

variable (τ) in
def HasOrbitSumBound (K : Set Z) : Prop := ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ s : Finset Γ, (∀ γ ∈ s, ∃ k : ℕ, τ γ ^ k * z⁻¹ ∈ K) →
  ∑ γ ∈ s, Z.pos (τ γ) ≤ C * Z.exp z

theorem sum_le_split {s : Finset Γ} {g : Γ → ℝ} {a b : ℝ} (P : Γ → Prop)
    (h : ∀ t ⊆ s, (∀ γ ∈ t, P γ) → ∑ γ ∈ t, g γ ≤ a) (k : ∀ t ⊆ s, (∀ γ ∈ t, ¬P γ) → ∑ γ ∈ t, g γ ≤ b) : ∑ γ ∈ s, g γ ≤ a + b := by
  classical
  rw [← sum_filter_add_sum_filter_not s P]
  exact add_le_add (h _ (filter_subset ..) (by simp)) (k _ (filter_subset ..) (by simp))

theorem sum_windows {ℓ : Γ → ℝ} {S : Set Γ} {a : ℝ} (ha : 0 < a) (low : ∀ L, ∃ C, ∀ s : Finset Γ, (∀ γ ∈ s, ℓ γ ≤ L) → ∑ γ ∈ s, ℓ γ ≤ C)
    (h : ∃ C, ∀ᶠ t in atTop, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ∈ Set.Icc t (t + 1)) → ∑ γ ∈ s, ℓ γ ≤ C * Real.exp (a * t)) :
    ∃ C ≥ 0, ∀ L ≥ 0, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ≤ L) → ∑ γ ∈ s, ℓ γ ≤ C * Real.exp (a * L) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨t, h⟩ := eventually_atTop.1 h
  obtain ⟨B, low⟩ := low (max 0 (t + 1))
  have e : 0 < Real.exp a - 1 := by simpa
  obtain ⟨D, D₀, BD, CD⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop B).and (eventually_ge_atTop (C / (Real.exp a - 1))))).exists
  rw [div_le_iff₀ e] at CD
  have small (n : ℕ) : B ≤ D * Real.exp (a * n) := BD.trans (le_mul_of_one_le_right D₀ (Real.one_le_exp (by positivity)))
  have key (n : ℕ) : ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ≤ n) → ∑ γ ∈ s, ℓ γ ≤ D * Real.exp (a * n) := by
    induction n with
    | zero => exact fun s _ l => (low s fun γ m => (l γ m).trans (by simp)).trans (small _)
    | succ n ih =>
      intro s hs l
      push_cast at l
      obtain c | c := le_total (n : ℝ) t
      · exact (low s fun γ m => le_max_of_le_right (by linarith [l γ m])).trans (small _)
      refine (sum_le_split (ℓ · ≤ n) (fun u hu => ih u fun _ m => hs (hu m)) fun u hu k =>
        h n c u (fun _ m => hs (hu m)) fun γ m => ⟨le_of_not_ge (k γ m), l γ (hu m)⟩).trans ?_
      push_cast; rw [mul_add, mul_one, Real.exp_add]; nlinarith [Real.exp_pos (a * n)]
  refine ⟨D * Real.exp a, by positivity, fun L L₀ s hs l => (key ⌈L⌉₊ s hs fun γ m => (l γ m).trans (Nat.le_ceil _)).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]; gcongr; nlinarith [Nat.ceil_lt_add_one L₀]

theorem card_of_sum {ℓ : Γ → ℝ} {S : Set Γ} {a : ℝ} (ha : 0 < a)
    (h : ∃ C ≥ 0, ∀ L ≥ 0, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ≤ L) → ∑ γ ∈ s, ℓ γ ≤ C * Real.exp (a * L)) :
    ∃ C, ∀ L ≥ 0, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ∈ Set.Icc 1 L) → #s * L ≤ C * Real.exp (a * L) := by
  obtain ⟨C, C₀, h⟩ := h
  refine ⟨2 / a * C + 2 * C, fun L L₀ s hs l => ?_⟩
  rw [← nsmul_eq_mul, ← sum_const, add_mul]
  refine sum_le_split (ℓ · ≤ L / 2) (fun t ht k => ?_) fun t ht k => ?_
  · have : L ≤ 2 / a * Real.exp (a * (L / 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith [Real.add_one_le_exp (a * (L / 2))]
    calc ∑ _ ∈ t, L ≤ L * ∑ γ ∈ t, ℓ γ := by rw [mul_sum]; exact sum_le_sum fun γ m => le_mul_of_one_le_right L₀ (l γ (ht m)).1
      _ ≤ L * (C * Real.exp (a * (L / 2))) := by gcongr; exact h _ (by linarith) t (fun _ m => hs (ht m)) k
      _ ≤ 2 / a * Real.exp (a * (L / 2)) * (C * Real.exp (a * (L / 2))) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
  · calc ∑ _ ∈ t, L ≤ 2 * ∑ γ ∈ t, ℓ γ := by rw [mul_sum]; exact sum_le_sum fun γ m => by linarith [not_le.1 (k γ m)]
      _ ≤ _ := by linarith [h L L₀ t (fun _ m => hs (ht m)) fun γ m => (l γ (ht m)).2]

def Sparse (ℓ : Γ → ℝ) (S : Set Γ) : Prop :=
  ∃ C, ∀ L ≥ 0, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ≤ L) → #s * L ≤ C * Real.exp (L / 2)

theorem Sparse.union {ℓ : Γ → ℝ} {S T : Set Γ} : Sparse ℓ S → Sparse ℓ T → Sparse ℓ (S ∪ T) := fun ⟨C, h⟩ ⟨D, k⟩ =>
  ⟨C + D, fun L L₀ s hs l => by
    rw [← nsmul_eq_mul, ← sum_const, add_mul]
    exact sum_le_split (· ∈ S) (fun t ht m => by simpa using h L L₀ t m fun γ m => l γ (ht m))
      fun t ht n => by simpa using k L L₀ t (fun γ m => (hs (ht m)).resolve_left (n γ m)) fun γ m => l γ (ht m)⟩

theorem Sparse.mono {ℓ : Γ → ℝ} {S T : Set Γ} (h : Sparse ℓ T) (l : S ⊆ T) : Sparse ℓ S :=
  h.imp fun _ h L L₀ s hs => h L L₀ s (hs.trans l)

theorem Sparse.of_finite {ℓ : Γ → ℝ} {S : Set Γ} (h : S.Finite) : Sparse ℓ S :=
  ⟨#h.toFinset * 2, fun L L₀ s hs _ => by
    rw [mul_assoc]; gcongr
    · simpa
    · linarith [Real.add_one_le_exp (L / 2)]⟩

theorem Sparse.sum_le {S : Set Γ} (h : Sparse (Z.pos <| τ ·) S) (c : Continuous f) (k : HasCompactSupport f) (n : ∀ u, 0 ≤ f u) :
    ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ s : Finset Γ, ↑s ⊆ S → ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) ≤ C * √(Z.exp z) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨b, hb⟩ := k.bddAbove_image Z.continuous_pos.continuousOn
  obtain ⟨u, hu⟩ := c.exists_forall_ge_of_hasCompactSupport k
  refine ⟨C * Real.exp (b / 2) * f u, (tendsto_comap.eventually_ge_atTop (-b)).mono fun z hz s hs => ?_⟩
  refine (sum_le_split (fun γ => f (τ γ * z⁻¹) = 0) (fun t _ e => sum_nonpos fun γ m => by simp [e γ m]) fun t ht e => ?_).trans_eq (zero_add _)
  have l γ (m : γ ∈ t) : Z.pos (τ γ) ≤ b + Z.pos z := by simpa using hb ⟨_, subset_tsupport _ (e γ m), rfl⟩
  calc _ ≤ ∑ _ ∈ t, (b + Z.pos z) * f u := sum_le_sum fun γ m => mul_le_mul (l γ m) (hu _) (n _) (by linarith)
    _ = #t * (b + Z.pos z) * f u := by simp [mul_assoc]
    _ ≤ C * Real.exp ((b + Z.pos z) / 2) * f u := mul_le_mul_of_nonneg_right (h _ (by linarith) t (fun _ m => hs (ht m)) l) (n u)
    _ = _ := by rw [add_div, Real.exp_add, Flow.exp, ← Real.exp_half]; ring

namespace Crossings
variable (h : Crossings τ f m)
include h

theorem hasOrbitSumBound_of_isCompact {K : Set Z} (c : IsCompact K) : HasOrbitSumBound τ K := by
  refine c.induction_on ⟨0, .of_forall fun z s e => by simpa using sum_nonpos fun γ m => by simpa using e γ m⟩
    (fun K K' l ⟨C, h⟩ => ⟨C, h.mono fun z h s e => h s fun γ m => (e γ m).imp fun _ m => l m⟩)
    (fun K K' ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, ?_⟩) fun a _ => ?_
  · filter_upwards [h, k] with z h k s e
    rw [add_mul]
    exact sum_le_split _ (fun t _ => h t) fun t ht n => k t fun γ m => (e γ (ht m)).imp fun j o => o.resolve_left fun i => n γ m ⟨j, i⟩
  obtain ⟨C, C₀, le⟩ := h.le
  have one := h.one
  refine ⟨{u | f 1 / 2 < f (u * a⁻¹)}, mem_nhdsWithin_of_mem_nhds <|
    (isOpen_lt continuous_const (h.continuous.comp (by fun_prop))).mem_nhds (by simpa), (m + C) * Z.exp a / (f 1 / 4), ?_⟩
  have small := ((Real.tendsto_sqrt_atTop.comp (tendsto_exp (Z := Z))).const_div_atTop C).eventually_le_const (u := f 1 / 4) (by positivity)
  filter_upwards [(tendsto_mul a).eventually (le.and (small.and (tendsto_exp.eventually_ge_atTop 1)))] with z ⟨le, small, big⟩ s e
  choose! k e using e
  replace e γ (m : γ ∈ s) : f 1 / 2 < f (τ γ ^ k γ * (a * z)⁻¹) := by simpa [mul_assoc] using e γ m
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_mul, mul_assoc, ← Z.exp_mul, add_mul]
  refine le_trans (sum_le_sum fun γ m => mul_le_mul_of_nonneg_left ?_ (h.pos γ).le)
    ((le s k fun γ m => by linarith [e γ m]).trans ?_)
  · dsimp at small; linarith [e γ m]
  · gcongr; exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem sum_pow_le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ (s : Finset Γ) (k : Γ → ℕ),
    ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ ^ k γ * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z) := by
  obtain ⟨C, C₀, le⟩ := h.le
  obtain ⟨D, few⟩ := h.hasOrbitSumBound_of_isCompact h.compact
  refine ⟨C + D * C, ?_⟩
  filter_upwards [le, few] with z le few s k
  refine (sum_le_split (fun γ => f (τ γ ^ k γ * z⁻¹) = 0) (fun t _ e => sum_nonpos fun γ m => by simp [e γ m]) fun t _ e => ?_).trans_eq (zero_add _)
  have a := le t k e
  have b := mul_le_mul_of_nonneg_right (few t fun γ m => ⟨_, subset_tsupport _ (e γ m)⟩) (a := C / √(Z.exp z)) (by positivity)
  have : D * Z.exp z * (C / √(Z.exp z)) = D * C * (Z.exp z / √(Z.exp z)) := by ring
  rw [Real.div_sqrt] at this
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at a
  linarith

theorem sum_le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ s : Finset Γ, ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z) :=
  h.sum_pow_le.imp fun _ h => h.mono fun _ h s => by simpa using h s 1

theorem sum_short (L : ℝ) : ∃ C, ∀ s : Finset Γ, (∀ γ ∈ s, Z.pos (τ γ) ≤ L) → ∑ γ ∈ s, Z.pos (τ γ) ≤ C := by
  obtain ⟨C, few⟩ := h.hasOrbitSumBound_of_isCompact (Z.isCompact_setOf_pos_mem_Icc 0 L)
  obtain ⟨z, few, z₀⟩ := (tendsto_real.eventually (few.and (tendsto_comap.eventually_ge_atTop 0))).exists
  refine ⟨_, fun s l => few s fun γ m => ⟨⌈z / Z.pos (τ γ)⌉₊, ?_⟩⟩
  have p := h.pos γ
  rw [Z.pos_real] at z₀
  have a := (div_le_iff₀ p).1 (Nat.le_ceil (z / Z.pos (τ γ)))
  have b := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg z₀ p.le)) p
  rw [add_mul, div_mul_cancel₀ _ p.ne'] at b
  constructor <;> simp only [Z.pos_mul, Z.pos_pow, Z.pos_inv, Z.pos_real] <;> linarith [l γ m]

theorem card_le : ∃ C, ∀ L ≥ 0, ∀ s : Finset Γ, (∀ γ ∈ s, Z.pos (τ γ) ∈ Set.Icc 1 L) → #s * L ≤ C * Real.exp L := by
  obtain ⟨C, few⟩ := h.hasOrbitSumBound_of_isCompact (Z.isCompact_setOf_pos_mem_Icc 0 1)
  simpa using card_of_sum (S := .univ) one_pos <| sum_windows one_pos h.sum_short ⟨C, (tendsto_real.eventually few).mono fun t h s _ l => by
    simpa using h s fun γ m => ⟨1, by simpa [add_comm 1 t] using l γ m⟩⟩

end Crossings

variable {π : Primes Z}

theorem eq_of_powers (i : π.Independent) {p q : π.P} {z : Z} {k l : ℕ} (a : π.cls p = z ^ k) (b : π.cls q = z ^ l) : p = q :=
  i p q l k (Nat.pos_of_ne_zero fun e => by simpa [b, e] using π.pos_pos q) (by rw [a, b, pow_right_comm])

namespace Crossings
variable (h : Crossings τ f m) (i : π.Independent) (on : ∀ᶠ p in cofinite, ∃ γ, 1 < Z.pos (τ γ) ∧ ∃ k : ℕ, π.cls p = τ γ ^ k)
include h i on

theorem sparse : Sparse (Z.pos <| π.cls ·) {p | ¬∃ γ, 1 < Z.pos (τ γ) ∧ τ γ = π.cls p} := by
  classical
  obtain ⟨C, le⟩ := h.card_le
  refine ((Sparse.of_finite on).union (T := {p | ∃ γ, 1 < Z.pos (τ γ) ∧ ∃ k ≥ 2, π.cls p = τ γ ^ k}) ⟨2 * C, fun L L₀ s hs l => ?_⟩).mono fun p n => ?_
  · choose γ one k two e using fun p : s => hs p.2
    have inj : γ.Injective := fun p q a => Subtype.ext (eq_of_powers i (e p) (a ▸ e q))
    have := le (L / 2) (by linarith) (univ.map ⟨γ, inj⟩) <| forall_mem_map.2 fun p _ => by
      have a := l p p.2
      have : (2 : ℝ) ≤ k p := mod_cast two p
      simp only [e, Z.pos_pow] at a
      exact ⟨(one p).le, by dsimp; nlinarith [one p]⟩
    simp only [card_map, card_univ, Fintype.card_coe] at this
    linarith
  · refine or_iff_not_imp_left.2 fun m => ?_
    obtain ⟨γ, one, k, e⟩ := not_not.1 m
    refine ⟨γ, one, k, ?_, e⟩
    obtain _ | _ | k := k
    · simpa [e] using π.pos_pos p
    · exact (n ⟨γ, one, by simp [e]⟩).elim
    · omega

theorem primes_le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∑' p, Z.pos (π.cls p) * f (π.cls p * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z) := by
  obtain ⟨C, a⟩ := h.sum_le
  obtain ⟨D, b⟩ := (h.sparse i on).sum_le h.continuous h.compact h.nonneg
  refine ⟨C + D, ?_⟩
  filter_upwards [a, b] with z a b
  rw [add_mul, ← add_assoc]
  refine Real.tsum_le_of_sum_le (fun p => mul_nonneg (π.pos_pos p).le (h.nonneg _)) fun s => sum_le_split _ (fun t _ e => ?_) fun t _ => b t
  choose γ _ e using fun p : t => e p p.2
  have inj : γ.Injective := fun p q a => Subtype.ext (i p q 1 1 one_pos (by rw [← e, a, e]))
  have := a (univ.map ⟨γ, inj⟩)
  rw [← sum_coe_sort]
  simpa [e] using this

end Crossings
end GaussianFoundations.Orbits
end
end

-- Orbits/Converse.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Finset MeasureTheory
variable {Z : Flow} {Γ Γ' : Type*} {τ : Γ → Z} {f : Z → ℝ} {m : ℝ} {π : Primes Z}

def Primes.error (π : Primes Z) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' p, Z.pos (π.cls p) * g (Z.pos (π.cls p) - t) - Real.exp t * ∫ u, Real.exp u * g u

def Primes.Riemann (π : Primes Z) : Prop := ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → 0 ≤ g →
  (∃ C, ∀ᶠ t in atTop, π.error g t ≤ C * Real.exp (t / 2)) → ∃ C, ∀ᶠ T in atTop, -(C * Real.exp (T / 2)) ≤ ∫ t in T..T + 1, π.error g t

namespace Orbits

theorem Sparse.of_rel {ℓ : Γ → ℝ} {ℓ' : Γ' → ℝ} {T : Set Γ'} (h : Sparse ℓ' T) (R : Γ → Γ' → Prop) (le : ∀ {a b}, R a b → ℓ' b ≤ ℓ a)
    (inj : ∀ {a a' b}, R a b → R a' b → a = a') : Sparse ℓ {a | ∃ b ∈ T, R a b} := h.imp fun C h L L₀ s hs l => by
  choose b m r using fun a : s => hs a.2
  have i : b.Injective := fun a a' e => Subtype.ext (inj (r a) (e ▸ r a'))
  simpa using h L L₀ (univ.map ⟨b, i⟩) (forall_mem_map.2 fun a _ => m a) (forall_mem_map.2 fun a _ => (le (r a)).trans (l a a.2))

def tentFunction₄ (t : ℝ) : ℝ := max (2 - |t|) 0

theorem continuous_tentFunction₂ : Continuous tentFunction₄ := by unfold tentFunction₄; fun_prop
theorem tentFunction_nonneg₂ (t) : 0 ≤ tentFunction₄ t := le_max_right ..
theorem tent_ne_zero_iff_abs_lt_two {t} : tentFunction₄ t ≠ 0 ↔ |t| < 2 := by simp [tentFunction₄]
theorem hasCompactSupport_tentFunction : HasCompactSupport tentFunction₄ := .of_support_subset_isCompact isCompact_Icc fun _ h => abs_le.1 (tent_ne_zero_iff_abs_lt_two.1 h).le

theorem integrable_mul_tentFunction {F : Z → ℝ} (c : Continuous F) (t) : Integrable fun z => F z * tentFunction₄ (Z.pos z - t) :=
  Continuous.integrable_of_hasCompactSupport (by (have mathRule0 := @GaussianFoundations.Orbits.continuous_tentFunction₂; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))) <| .of_support_subset_isCompact (Z.isCompact_preimage_pos (isCompact_closedBall t 2))
    fun _ h => (tent_ne_zero_iff_abs_lt_two.1 (right_ne_zero_of_mul h)).le

theorem integral_exp_mul_tent_sub (a t : ℝ) : ∫ s, Real.exp (s / a) * tentFunction₄ (s - t) = Real.exp (t / a) * ∫ s, Real.exp (s / a) * tentFunction₄ s := by
  rw [← integral_add_left_eq_self _ t, ← integral_const_mul]; simp [add_div, Real.exp_add, mul_assoc]

theorem integral_exp_pos_mul_tent_sub (a t : ℝ) : ∫ z, Real.exp (Z.pos z / a) * tentFunction₄ (Z.pos z - t) = Real.exp (t / a) * ∫ s, Real.exp (s / a) * tentFunction₄ s := by
  rw [← integral_exp_mul_tent_sub, ← Z.measurePreserving_pos.map_eq, integral_map (by (have mathRule0 := @GaussianFoundations.Orbits.continuous_tentFunction₂; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))) (by (have mathRule0 := @GaussianFoundations.Orbits.continuous_tentFunction₂; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)))]

def smooth (f : Z → ℝ) (t : ℝ) : ℝ := ∫ u, f u * tentFunction₄ (t - Z.pos u)

theorem integral_eq_smooth (a : Z) (t) : ∫ z, f (a * z⁻¹) * tentFunction₄ (Z.pos z - t) = smooth f (Z.pos a - t) := by
  rw [smooth, ← integral_div_left_eq_self (fun u => f u * tentFunction₄ (Z.pos a - t - Z.pos u)) volume a]; simp [← div_eq_mul_inv]

theorem exists_finset_primes {g : ℝ → ℝ} (k : HasCompactSupport g) (T : ℝ) : ∃ s : Finset π.P, ∀ t ≤ T,
    π.error g t = ∑ p ∈ s, Z.pos (π.cls p) * g (Z.pos (π.cls p) - t) - Real.exp t * ∫ u, Real.exp u * g u := by
  obtain ⟨b, h⟩ := IsCompact.bddAbove k
  refine ⟨(eventually_cofinite.1 (π.tendsto_pos.eventually_gt_atTop (T + b))).toFinset, fun t l => ?_⟩
  rw [Primes.error, tsum_eq_sum fun p n => ?_]
  rw [image_eq_zero_of_notMem_tsupport (f := g) fun m => n (by simp; linarith [h m]), mul_zero]

namespace Crossings
variable (h : Crossings τ f m)
include h

theorem compact_pair : HasCompactSupport fun p : ℝ × Z => f p.2 * tentFunction₄ (p.1 - Z.pos p.2) :=
  .of_support_subset_isCompact ((IsCompact.prod hasCompactSupport_tentFunction h.compact).image (f := fun p => (p.1 + Z.pos p.2, p.2)) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))) fun p n =>
    ⟨(_, _), ⟨subset_tsupport tentFunction₄ (right_ne_zero_of_mul n), subset_tsupport f (left_ne_zero_of_mul n)⟩, by simp⟩

theorem compact_smooth : HasCompactSupport (smooth f) := .intro (IsCompact.image h.compact_pair continuous_fst) fun t k =>
  integral_eq_zero_of_ae <| .of_forall fun u => by_contra fun n => k ⟨(t, u), subset_tsupport _ n, rfl⟩

theorem continuous_smooth : Continuous (smooth f) := continuousOn_univ.1 <| continuousOn_integral_of_compact_support h.compact
  (Continuous.continuousOn (by have := h.continuous; (have mathRule0 := @GaussianFoundations.Orbits.continuous_tentFunction₂; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)))) fun _ _ _ h => by simp [image_eq_zero_of_notMem_tsupport h]

theorem integral_smooth : ∫ t, Real.exp t * smooth f t = (∫ u, Z.exp u * f u) * ∫ t, Real.exp t * tentFunction₄ t := by
  have := h.continuous
  simp only [smooth, ← integral_const_mul (Real.exp _)]
  rw [integral_integral_swap (f := fun t u => Real.exp t * (f u * tentFunction₄ (t - Z.pos u)))
    (Continuous.integrable_of_hasCompactSupport (by (have mathRule0 := @GaussianFoundations.Orbits.continuous_tentFunction₂; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))) (h.compact_pair.mono fun _ => right_ne_zero_of_mul)), ← integral_mul_const]
  congr 1; ext u
  have := integral_exp_mul_tent_sub 1 (Z.pos u)
  simp only [div_one] at this
  simp only [mul_left_comm _ (f u), integral_const_mul, this, Flow.exp, mul_assoc]

set_option maxHeartbeats 2400000 in
theorem sparse_rest (e : ∫ u, Z.exp u * f u = m) (rh : π.Riemann) {U : Set Γ} (one : ∀ γ ∈ U, 1 ≤ Z.pos (τ γ))
    (le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ (s : Finset Γ) (r : Finset π.P), ↑s ⊆ U →
      ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) + ∑ p ∈ r, Z.pos (π.cls p) * f (π.cls p * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z)) :
    Sparse (Z.pos <| τ ·) U := by
  have c := h.continuous
  have cg := h.continuous_smooth
  obtain ⟨C, upper⟩ : ∃ C, ∀ᶠ t in atTop, ∀ s : Finset Γ, ↑s ⊆ U →
      ∑ γ ∈ s, Z.pos (τ γ) * smooth f (Z.pos (τ γ) - t) + π.error (smooth f) t ≤ C * Real.exp (t / 2) := by
    obtain ⟨C, le⟩ := le
    obtain ⟨a, le⟩ := eventually_atTop.1 (eventually_comap.1 le)
    refine ⟨C * ∫ s, Real.exp (s / 2) * tentFunction₄ s, (eventually_ge_atTop (a + 2)).mono fun t l s hs => ?_⟩
    obtain ⟨r, k⟩ := exists_finset_primes (π := π) h.compact_smooth t
    have := integral_mono (integrable_mul_tentFunction (F := fun z => ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) + ∑ p ∈ r, Z.pos (π.cls p) * f (π.cls p * z⁻¹))
      (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) t) (integrable_mul_tentFunction (F := fun z => m * Real.exp (Z.pos z / 1) + C * Real.exp (Z.pos z / 2)) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) t) fun z => by
        obtain o | n := eq_or_ne (tentFunction₄ (Z.pos z - t)) 0
        · simp [o]
        refine mul_le_mul_of_nonneg_right ?_ (tentFunction_nonneg₂ _)
        rw [div_one, Real.exp_half]; exact le _ (by linarith [(abs_lt.1 (tent_ne_zero_iff_abs_lt_two.1 n)).1]) z rfl s r hs
    simp only [add_mul] at this
    rw [integral_add (integrable_mul_tentFunction (by fun_prop) t) (integrable_mul_tentFunction (by fun_prop) t),
      integral_add (integrable_mul_tentFunction (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) t) (integrable_mul_tentFunction (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) t)] at this
    simp only [sum_mul] at this
    rw [integral_finsetSum _ fun _ _ => integrable_mul_tentFunction (by fun_prop) t, integral_finsetSum _ fun _ _ => integrable_mul_tentFunction (by fun_prop) t] at this
    simp only [mul_assoc, integral_const_mul, integral_eq_smooth, integral_exp_pos_mul_tent_sub] at this
    simp only [div_one] at this
    rw [k t le_rfl, h.integral_smooth, e]; linarith
  obtain ⟨D, lower⟩ := rh _ cg h.compact_smooth (fun t => integral_nonneg fun u => mul_nonneg (h.nonneg u) (tentFunction_nonneg₂ _))
    ⟨C, upper.mono fun t k => by simpa using k ∅⟩
  obtain ⟨b, b₀, low⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_forall_le' (a := 0) cg.continuousOn fun t m =>
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by (have mathRule0 := @GaussianFoundations.Orbits.continuous_tentFunction₂; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))) h.compact.mul_right
      (fun u => mul_nonneg (h.nonneg u) (tentFunction_nonneg₂ _)) (mul_ne_zero h.one.ne' (tent_ne_zero_iff_abs_lt_two.2 (by simpa using (abs_le.2 m).trans_lt one_lt_two)))
  have half : (0 : ℝ) < 2⁻¹ := by simp
  refine (card_of_sum (S := U) half <| sum_windows half h.sum_short ⟨(|C| * Real.exp (1 / 2) + D) / b, ?_⟩).imp fun C k L L₀ s hs l => by
    simpa only [inv_mul_eq_div] using k L L₀ s hs fun γ m => ⟨one γ (hs m), l γ m⟩
  filter_upwards [eventually_forall_ge_atTop.2 upper, lower] with T upper lower s hs l
  obtain ⟨r, k⟩ := exists_finset_primes (π := π) h.compact_smooth (T + 1)
  have := lower.trans <| intervalIntegral.integral_mono_on (g := fun _ => |C| * Real.exp ((T + 1) / 2) - ∑ γ ∈ s, Z.pos (τ γ) * b) (by simp)
    (ContinuousOn.intervalIntegrable_of_Icc (by simp) (.congr (by fun_prop) fun t m => k t m.2)) intervalIntegrable_const fun t m => by
      refine (le_sub_iff_add_le'.2 (upper t m.1 s hs)).trans ?_
      gcongr with γ n
      exacts [le_abs_self C, m.2, (h.pos γ).le, low _ ⟨by linarith [(l γ n).1, m.2], by linarith [(l γ n).2, m.1]⟩]
  rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul, ← sum_mul, add_div, Real.exp_add] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ b₀, inv_mul_eq_div]; linarith

end Crossings

variable (τ) in
def Good (p : π.P) (γ : Γ) : Prop := 1 < Z.pos (τ γ) ∧ τ γ = π.cls p ∧ ∀ γ', 1 < Z.pos (τ γ') → π.cls p ∈ Subgroup.zpowers (τ γ') → γ' = γ

theorem exists_pow {a b : Z} (p : 0 < Z.pos a) (q : 0 < Z.pos b) (m : a ∈ Subgroup.zpowers b) : ∃ k : ℕ, a = b ^ k := by
  obtain ⟨k, rfl⟩ := m
  lift k to ℕ using le_of_lt (by simpa [q] using p)
  exact ⟨k, by simp⟩

theorem Crossings.good (h : Crossings τ f m) (e : ∫ u, Z.exp u * f u = m) (rh : π.Riemann) (i : π.Independent)
    (on : ∀ᶠ p in cofinite, ∃ γ, 1 < Z.pos (τ γ) ∧ ∃ k : ℕ, π.cls p = τ γ ^ k) :
    Sparse (Z.pos <| π.cls ·) {p | ¬∃ γ, Good τ p γ} ∧ Sparse (Z.pos <| τ ·) {γ | 1 < Z.pos (τ γ) ∧ ¬∃ p : π.P, Good τ p γ} := by
  classical
  have exc := h.sparse i on
  let N p := ∃ γ, 1 < Z.pos (τ γ) ∧ τ γ = π.cls p
  choose γ one eq using fun p : Subtype N => p.2
  have inj : γ.Injective := fun p q a => Subtype.ext (i p q 1 1 one_pos (by rw [← eq, a, eq]))
  have rest : Sparse (Z.pos <| τ ·) {x | 1 < Z.pos (τ x) ∧ x ∉ Set.range γ} := h.sparse_rest e rh (fun _ m => m.1.le) <| by
    obtain ⟨C, a⟩ := h.sum_le
    obtain ⟨D, b⟩ := exc.sum_le h.continuous h.compact h.nonneg
    refine ⟨C + D, ?_⟩
    filter_upwards [a, b] with z a b s r hs
    specialize a (s ∪ (r.subtype N).map ⟨γ, inj⟩)
    rw [sum_union (disjoint_right.2 <| forall_mem_map.2 fun p _ m => (hs m).2 ⟨p, rfl⟩), sum_map] at a
    simp only [Function.Embedding.coeFn_mk, eq] at a
    rw [sum_subtype_eq_sum_filter fun p => Z.pos (π.cls p) * f (π.cls p * z⁻¹)] at a
    rw [← sum_filter_add_sum_filter_not r N]
    linarith [b (r.filter (¬N ·)) fun _ m => (mem_filter.1 m).2]
  have bad : Sparse (Z.pos <| π.cls ·) {p | ¬∃ γ, Good τ p γ} := by
    refine (exc.union (rest.of_rel (fun p x => ∃ k : ℕ, π.cls p = τ x ^ k) ?_ fun ⟨_, a⟩ ⟨_, b⟩ => eq_of_powers i a b)).mono fun p n => ?_
    · rintro p x ⟨_ | k, e⟩
      · simpa [e] using π.pos_pos p
      · simp [e, h.pos x]
    refine imp_iff_not_or.1 fun m => by_contra fun no => n ⟨γ ⟨p, m⟩, one _, eq _, fun x l z => ?_⟩
    obtain ⟨k, z⟩ := exists_pow (π.pos_pos p) (h.pos x) z
    obtain ⟨q, rfl⟩ : x ∈ Set.range γ := by_contra fun r => no ⟨x, ⟨l, r⟩, k, z⟩
    exact congrArg γ (Subtype.ext (eq_of_powers i (k := 1) (by simp [eq]) z))
  refine ⟨bad, (rest.union (bad.of_rel (fun x p => ∃ m, x = γ ⟨p, m⟩) (fun ⟨_, e⟩ => by simp [e, eq]) fun ⟨_, a⟩ ⟨_, b⟩ => a.trans b.symm)).mono ?_⟩
  intro x ⟨l, n⟩
  obtain ⟨p, rfl⟩ | r := em (x ∈ Set.range γ)
  · exact .inr ⟨p, fun ⟨y, g⟩ => n ⟨p, g.2.2 _ l (by simp [eq]) ▸ g⟩, p.2, rfl⟩
  · exact .inl ⟨l, r⟩

end GaussianFoundations.Orbits
end
end

-- Orbits/Integrals.lean
section
noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology MeasureTheory Set Metric Bornology
variable {Z : Flow} {ψ ψ' : Z → ℝ} {B : Set Z}

def crossing (C : ℝ) (ψ ψ' : Z → ℝ) (π σ : Z) : ℝ := (ψ σ * ψ' (σ * π) - C * ψ' (σ * π) ^ 2 - C * (Z.exp π)⁻¹ * ψ σ ^ 2) * Z.exp σ

structure Stairs (ψ ψ' : Z → ℝ) (π : Z) (B : Set Z) extends Packing B where
  (a b ν ν' : ι → ℝ)
  δ : ℝ
  pos : 0 < δ
  a_nonneg (j) : 0 ≤ a j
  b_nonneg (j) : 0 ≤ b j
  near (j) : ∀ s ∈ set j, ∀ σ, dist σ s < δ → a j ≤ Z.exp σ * ψ σ ∧ b j ≤ ψ' (σ * π) ∧ Z.exp σ ≤ ν j ∧ (Z.exp (σ * π))⁻¹ ≤ ν' j

def Stairs.area {π} (P : Stairs ψ ψ' π B) (C : ℝ) : ℝ := ∑ j, P.vol j * (P.a j * P.b j - C * P.ν j * P.b j ^ 2 - C * P.ν' j * P.a j ^ 2)

set_option maxHeartbeats 2400000 in
theorem exists_stairs (c : Continuous ψ) (c' : Continuous ψ') (n : ∀ σ, 0 ≤ ψ σ) (n' : ∀ σ, 0 ≤ ψ' σ) (m : MeasurableSet B) (b : IsBounded B)
    {C t π} (lt : t < ∫ σ in B, crossing C ψ ψ' π σ) : ∃ P : Stairs ψ ψ' π B, t < P.area C := by
  let x (η : ℝ) σ := max (Z.exp σ * ψ σ - η) 0
  let y (η : ℝ) σ := max (ψ' (σ * π) - η) 0
  let G η σ := x η σ * y η σ - C * (Z.exp σ + η) * y η σ ^ 2 - C * (Z.exp (σ * π)⁻¹ + η) * x η σ ^ 2
  have cG : Continuous G.uncurry := by simp only [Function.uncurry_def, G, x, y]; (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)
  have k := continuous_parametric_integral_of_continuous (μ := volume.restrict B) cG b.isCompact_closure
  rw [Measure.restrict_restrict' m, inter_eq_right.2 subset_closure] at k
  have e : crossing C ψ ψ' π = G 0 := funext fun σ => by
    have := Z.exp_pos σ
    simp [G, x, y, crossing, n', mul_nonneg this.le (n σ)]; field_simp
  rw [e] at lt
  obtain ⟨η, η₀, lt⟩ := ((k.tendsto 0).eventually_const_lt lt).exists_gt
  obtain ⟨δ, δ₀, near⟩ := mem_uniformity_dist.1 <| b.isCompact_closure.uniformContinuousAt_of_continuousAt
    (fun σ => (Z.exp σ * ψ σ, ψ' (σ * π), Z.exp σ, Z.exp (σ * π)⁻¹)) (fun _ _ => by have he := Z.continuous_exp; fun_prop) (dist_mem_uniformity η₀)
  have := fine_neBot m b
  obtain ⟨P, lt, f⟩ := (((tendsto_sum b (cG.uncurry_left η)).eventually_const_lt lt).and (eventually_fine (half_pos δ₀))).exists
  refine ⟨⟨P, (x η <| P.pt ·), (y η <| P.pt ·), fun j => Z.exp (P.pt j) + η, fun j => Z.exp (P.pt j * π)⁻¹ + η, _, half_pos δ₀,
    fun _ => le_max_right .., fun _ => le_max_right .., fun j s h σ d => ?_⟩, lt⟩
  have := near (a := P.pt j) (b := σ) (by linarith [dist_triangle σ s (P.pt j), dist_comm σ (P.pt j), mem_ball.1 (f.2 j h)])
    (subset_closure (P.subset j (P.pt_mem j)))
  simp only [mem_ofPred_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := this
  rw [← Z.exp_inv]
  exact ⟨max_le (by linarith) (mul_nonneg (Z.exp_pos σ).le (n σ)), max_le (by linarith) (n' _), by linarith, by linarith⟩

def corr (ψ : Z → ℝ) (u : Z) : ℝ := ∫ σ, Z.exp σ * ψ σ * ψ (σ * u)

theorem corr_nonneg_of_nonneg (n : ∀ σ, 0 ≤ ψ σ) (u) : 0 ≤ corr ψ u := integral_nonneg fun σ => mul_nonneg (mul_nonneg (Z.exp_pos σ).le (n σ)) (n _)

variable (c : Continuous ψ) (k : HasCompactSupport ψ)

include k in
theorem compact_pair : HasCompactSupport fun p : Z × Z => Z.exp p.2 * ψ p.2 * ψ (p.2 * p.1) :=
  .intro ((IsCompact.mul (IsCompact.inv k) k).prod k) fun p h => by_contra fun n => h <|
    have a := subset_tsupport ψ (right_ne_zero_of_mul (left_ne_zero_of_mul n))
    ⟨⟨_, Set.inv_mem_inv.2 a, _, subset_tsupport ψ (right_ne_zero_of_mul n), inv_mul_cancel_left ..⟩, a⟩

include k in
theorem hasCompactSupport_weightedAutocorrelation : HasCompactSupport (corr ψ) := .intro (IsCompact.image (compact_pair k) continuous_fst) fun u h =>
  integral_eq_zero_of_ae <| .of_forall fun σ => by_contra fun n => h ⟨(u, σ), subset_tsupport _ n, rfl⟩

include c k

theorem continuous_weightedAutocorrelation : Continuous (corr ψ) := continuousOn_univ.1 <|
  continuousOn_integral_of_compact_support k (Continuous.continuousOn (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop))) fun _ _ _ h => by simp [image_eq_zero_of_notMem_tsupport h]

theorem integral_exp_mul_corr : ∫ u, Z.exp u * corr ψ u = (∫ σ, ψ σ) * ∫ σ, Z.exp σ * ψ σ := by
  simp only [corr, ← integral_const_mul (Z.exp _)]
  rw [integral_integral_swap (f := fun u σ => Z.exp u * (Z.exp σ * ψ σ * ψ (σ * u)))
    (Continuous.integrable_of_hasCompactSupport (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) ((compact_pair k).mono fun _ => right_ne_zero_of_mul)), ← integral_mul_const]
  congr 1; ext σ
  rw [← integral_mul_left_eq_self (fun σ => Z.exp σ * ψ σ) σ, ← integral_const_mul]
  congr 1; ext u; rw [Z.exp_mul]; ring

theorem le_integral_crossing {C : ℝ} (C₀ : 0 ≤ C) (h : ℝ) (π z : Z) :
    h * corr ψ (π * z⁻¹) - C * (h ^ 2 * (Z.exp (π * z⁻¹))⁻¹ + (Z.exp π)⁻¹) * corr ψ 1 ≤
      ∫ σ in tsupport ψ, crossing C ψ (fun σ => h * ψ (σ * z⁻¹)) π σ := by
  have i u : Integrable fun σ => Z.exp σ * ψ σ * ψ (σ * u) := Continuous.integrable_of_hasCompactSupport (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) k.mul_left.mul_right
  have a := ((i 1).comp_mul_right (π * z⁻¹)).const_mul (C * h ^ 2 * (Z.exp (π * z⁻¹))⁻¹)
  have b := (i 1).const_mul (C * (Z.exp π)⁻¹)
  have l := setIntegral_le_integral (s := tsupport ψ) (a.add b) (.of_forall fun σ => by
    simp only [Pi.add_apply, Pi.zero_apply, mul_one, mul_assoc _ (ψ _), ← sq, Flow.exp]; positivity)
  rw [integral_add' a b, integral_const_mul, integral_const_mul, integral_mul_right_eq_self fun σ => Z.exp σ * ψ σ * ψ (σ * 1)] at l
  have e := integral_sub (((i (π * z⁻¹)).const_mul h).restrict (s := tsupport ψ)) (a.add b).restrict
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun σ => Z.exp σ * ψ σ * ψ (σ * (π * z⁻¹)))
    fun _ h => by simp [image_eq_zero_of_notMem_tsupport h]] at e
  refine le_trans ?_ (e.ge.trans_eq ?_)
  · unfold corr; linarith
  · congr 1; ext σ
    have := Z.exp_pos π; have := Z.exp_pos z
    simp only [crossing, Pi.add_apply, mul_one, mul_assoc σ, Z.exp_mul, Z.exp_inv]; field_simp; ring

omit c in
theorem eventually_disjoint : ∀ᶠ z in comap Z.pos atTop, ∀ σ, ψ σ = 0 ∨ ψ (σ * z⁻¹) = 0 := by
  obtain ⟨R, b⟩ := IsCompact.exists_bound_of_continuousOn k Z.continuous_pos.continuousOn
  refine (tendsto_comap.eventually_gt_atTop (2 * R)).mono fun z l σ => ?_
  by_contra! n
  have := (abs_le.1 (b _ (subset_tsupport _ n.2))).1
  rw [Z.pos_mul, Z.pos_inv] at this
  linarith [(abs_le.1 (b _ (subset_tsupport _ n.1))).2]

theorem crossings_of_bezout {Γ : Type*} {τ : Γ → Z} (pos : ∀ γ, 0 < Z.pos (τ γ)) (n : ∀ σ, 0 ≤ ψ σ) (ne : ψ ≠ 0) {C D μ : ℝ} (C₀ : 0 ≤ C)
    (le : ∀ h > 0, ∀ z, (∀ σ, ψ σ = 0 ∨ ψ (σ * z⁻¹) = 0) → ∀ (s : Finset Γ) (j : Γ → ℕ),
      ∑ γ ∈ s, Z.pos (τ γ) * ∫ σ in tsupport ψ, crossing C ψ (fun σ => h * ψ (σ * z⁻¹)) (τ γ ^ j γ) σ ≤
        (1 + h) * μ ^ 2 + D + h * Z.exp z * ((1 + h) * μ ^ 2 + D * h)) : Crossings τ (corr ψ) (μ ^ 2) := by
  refine ⟨pos, continuous_weightedAutocorrelation c k, hasCompactSupport_weightedAutocorrelation k, corr_nonneg_of_nonneg n, ?_, ?_⟩
  · obtain ⟨σ, ne⟩ := Function.ne_iff.1 ne
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := σ) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) k.mul_left.mul_right
      (fun σ => mul_nonneg (mul_nonneg (Z.exp_pos σ).le (n σ)) (n _)) (by simpa [(Z.exp_pos σ).ne'] using ne)
  obtain ⟨R, b⟩ := IsCompact.bddAbove_image (f := fun u => 2 * C * Z.exp u⁻¹ * corr ψ 1) (hasCompactSupport_weightedAutocorrelation k) ((continuous_const.mul (Z.continuous_exp.comp continuous_inv)).mul continuous_const).continuousOn
  obtain ⟨E, E₀, RE, DE⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop R).and (eventually_ge_atTop (3 * μ ^ 2 + 2 * D)))).exists
  refine ⟨E, E₀, ?_⟩
  filter_upwards [eventually_disjoint k, tendsto_exp.eventually_ge_atTop 1] with z d one s j m
  have sq := (Real.sq_sqrt (Z.exp_pos z).le).symm
  replace one := Real.one_le_sqrt.2 one
  generalize √(Z.exp z) = r at sq one
  have r₀ : 0 < r := by linarith
  refine le_of_mul_le_mul_left (le_trans ?_ ((le _ (inv_pos.2 r₀) z d s j).trans ?_)) (inv_pos.2 r₀)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ i => ?_
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_integral_crossing c k C₀ ..)) (pos γ).le
    rw [mul_sub]; refine sub_le_sub_left ?_ _
    calc _ = r⁻¹ * (2 * C * Z.exp (τ γ ^ j γ * z⁻¹)⁻¹ * corr ψ 1 / r) := by simp only [Z.exp_inv, Z.exp_mul, sq]; field_simp; ring
      _ ≤ _ := by gcongr; exact (b ⟨_, subset_tsupport _ (m γ i), rfl⟩).trans RE
  · rw [sq]; field_simp; nlinarith [sq_nonneg μ]

end GaussianFoundations.Orbits
end
end

-- Fibres/SortedChains.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Filter Topology Finset Equiv
variable {L F : Lin} [World L] [Tensor F] {ι α : Type} [Finite ι]

theorem ht_sorted_le {B : ℕ → L.Sub Unit} {p e : ℝ} (b : ∀ i, Bdl (B i)) (I : Pairwise fun i j => Indep (B i) (B j))
    (hp : ∀ i, rk (B i) = p) (he : ∀ i, ht (B i) = e) (m r : ℕ) : ht (sorted B (m + 1) r) ≤ (m + 1) * (1 - binTail p m r) * e := by
  have p0 : 0 ≤ p := hp 0 ▸ rk_nonneg _
  have p1 : p ≤ 1 := hp 0 ▸ rk_le_one _
  have e0 : 0 ≤ e := he 0 ▸ ht_nonneg (b 0)
  have step m r : ht (sorted B (m + 1) (r + 1)) ≤
      (1 - p) * ht (sorted B m (r + 1)) + p * ht (sorted B m r) + (1 - binTail p m (r + 1)) * e := by
    simp only [← rk_sorted I hp, sorted_eq_atLeast (I.set_pairwise _)]
    rw [range_add_one, ht_atLeast_insert (fun i _ => b i) notMem_range_self (b m) fun i h => I (mem_range.1 h).ne, hp, he]
    gcongr; exact rk_le_one _
  induction m generalizing r with
  | zero => cases r <;> [simp; exact (step ..).trans (by cases ‹ℕ› <;> simp)]
  | succ m ih =>
    cases r; · simp
    grw [step, ih, ih]
    · rw [binTail_succ]; push_cast; linarith

theorem exists_level {p ε : ℝ} (e : ℝ) (e0 : 0 ≤ e) (hε : 0 < ε) (l : ε ≤ p) (p1 : p ≤ 1) : ∃ m r : ℕ, (p - ε) * (m + 1) ≤ r ∧ r ≤ m + 1 ∧
    1 - binTail p (m + 1) r ≤ ε ∧ (m + 1) * (1 - binTail p m r) * e ≤ ε := by
  have t : Tendsto (fun m : ℕ => (m + 1) * Real.exp (-2 * (ε / 2) ^ 2 * m) * e) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * (ε / 2) ^ 2) (by positivity)).comp tendsto_natCast_atTop_atTop
    simpa [add_mul] using (this.add (tendsto_hoeffding (half_pos hε))).mul_const e
  obtain ⟨m, h, h', big⟩ := ((t.eventually_le_const hε).and <|
    (((tendsto_hoeffding hε).comp (tendsto_add_atTop_nat 1)).eventually_le_const hε).and <|
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 2).exists
  have c := (Nat.ceil_lt_add_one (a := (p - ε) * (m + 1)) (mul_nonneg (by linarith) (by positivity))).le
  refine ⟨m, _, Nat.le_ceil _, Nat.ceil_le.2 ?_, (one_sub_binTail_hoeffding (by linarith) p1 hε.le (by simpa using c)).trans h', ?_⟩
  · push_cast; exact mul_le_of_le_one_left (by positivity) (by linarith)
  · grw [one_sub_binTail_hoeffding (by linarith) p1 (half_pos hε).le (by linarith), h]

variable [Sheaves L] {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) {B B' : L.Sub Unit} {k : ℕ} {S T : Set Site} {g : Perm Site}

def Off : Class L := C.regular A ⊓ (Bdl ⊓ On σ.sitesᶜ)

def sec (k : ℕ) (B : L.Sub Unit) : L.Sub (Fin k) := (σ.Γ k (sheaf B)).reindex (.prodPUnit _)

theorem const_sec (k B) : C (sec σ k B) := Class.reindex _ (σ.const_Γ ..)
@[simp] theorem sec_top : sec σ k ⊤ = ⊤ := by simp [sec]
@[simp] theorem sec_bot : sec σ k ⊥ = ⊥ := by simp [sec]
theorem sec_perm (h : ∀ s ∈ σ.sites, g s = s) (k B) : sec σ k (perm g B) = perm g (sec σ k B) := by
  rw [sec, ← move_sheaf, σ.Γ_move _ _ h, sec, Lax.map_reindex]
theorem on_sec (h : On S B) : On (σ.sites ∪ S) (sec σ k B) := Class.reindex _ (σ.on_Γ (lies_sheaf h))

variable {σ}

theorem Off.dom {B : L.Sub ι} (h : Off σ B) : σ.Dom (sheaf B) := σ.dom_sheaf h.1 h.2.2
theorem Off.const {B : L.Sub ι} (h : C B) (o : On σ.sitesᶜ B) : Off σ B := ⟨C.regular_const h, C.bundle_of_constant h, o⟩
theorem Off.copy {B : L.Sub ι} (h : Off σ B) (e : ∀ s ∈ σ.sites, g s = s) : Off σ (perm g B) :=
  ⟨C.regular_perm g h.1, (subbundle_perm_iff g).2 h.2.1, by simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix e] using On.image h.2.2 g⟩

theorem sec_inf (h : Off σ B) (h' : Off σ B') : sec σ k (B ⊓ B') = sec σ k B ⊓ sec σ k B' := by
  simp only [sec, sheaf_inf h.2.1 h'.2.1, σ.Γ_inf k (Off.dom h) (Off.dom h'), reindex_inf]

theorem sec_mono (h : Off σ B) (h' : Off σ B') (l : B ≤ B') : sec σ k B ≤ sec σ k B' := by
  rw [← inf_eq_left, ← sec_inf h h', inf_eq_left.2 l]

theorem sorted_sec_le {B : ℕ → L.Sub Unit} (h : ∀ i, Off σ (B i)) (j r) : sorted (fun i => sec σ k (B i)) j r ≤ sec σ k (sorted B j r) :=
  (sorted_rel (X := B) (fun a b => Off σ a ∧ b ≤ sec σ k a) (by simp) (by simp)
    (fun h h' => have s := Class.sup _ h.1 h'.1
      ⟨s, sup_le (h.2.trans (sec_mono h.1 s le_sup_left)) (h'.2.trans (sec_mono h'.1 s le_sup_right))⟩)
    (fun h h' => ⟨Class.inf _ h.1 h'.1, (inf_le_inf h.2 h'.2).trans (sec_inf h.1 h'.1).ge⟩) (fun i _ => ⟨h i, le_rfl⟩) r).2

theorem sec_pack_le {B : L.Sub ι} {Φ : L.Sub (ι ⊕ Unit)} (h : Off σ B) (p : IsPacking Φ) (m : C Φ) (o : On σ.sitesᶜ Φ) :
    sec σ k (pack Φ B) ≤ pack (packAlong (Fin k) Φ) (σ.Γ k (sheaf B)) := fun y hy => by
  have h' := (Off σ).pack (Off.const m o) h
  have l : (pack Φ B).comap .snd ⊓ Φ ≤ B.comap .fst := fun z ⟨a, b⟩ => by
    simpa using (p.packs.mem_pack_iff (x := fun i => z (.inl i)) (y := fun i => z (.inr i)) (by convert! b; ext (_ | _) <;> rfl)).1
      (by simpa using Lin.Sub.mem_comap.1 a)
  replace l := sheaf_mono (Bdl.comap h.2.1) l
  rw [sheaf_inf (Bdl.comap h'.2.1) (C.bundle_of_constant m), sheaf_comap _ h'.2.1, sheaf_comap _ h.2.1] at l
  replace l := σ.Γ_mono (k := k) (Class.inf _ (Class.comap _ (Off.dom h')) (σ.dom_const m o)) (Class.comap _ (Off.dom h)) l
  rw [σ.Γ_inf_const (Class.comap _ (Off.dom h')) m o, σ.Γ_comap _ _ (Off.dom h'), σ.Γ_comap _ _ (Off.dom h)] at l
  obtain ⟨z, hz⟩ := (p.along (Fin k)).target y
  refine mem_pack.2 ⟨z, ?_, hz⟩
  simpa using @l (fun q => Sum.elim (fun i => z (q.1, i)) (fun _ => y q.1) q.2)
    (by simpa using ⟨by simpa [sec] using hy, mem_packAlong.1 hz⟩)

variable {P : Class L} (x : PPoint C.toClass P F) {N : F.Sub (Fin k)}

theorem exc_sec_perm (o : On T B) (c : T.Countable) (d : Disjoint σ.sites T) (e : ∀ s ∈ σ.sites, g s = s) (n : On (T ∪ g '' T)ᶜ N) :
    exc (x (sec σ k (perm g B))) N = exc (x (sec σ k B)) N := by
  obtain ⟨S, l, c', n⟩ := On.exists_countable n
  have d' : Disjoint σ.sites (g '' T) := by rwa [← Site.image_of_fix e, Set.disjoint_image_iff g.injective]
  obtain ⟨h, f, f'⟩ := Site.exists_glue₂ (σ.countable.union c') c 1 g (by grind) (by rw [Perm.coe_one, Set.image_id]; grind)
  rw [← On.congr o f', sec_perm σ fun s m => f s (.inl m), x.map_perm _ (x.le (const_sec ..)), ← (perm h).excess_hom_eq (x _),
    On.fixed n fun s m => f s (.inr m)]

theorem sheaf_sorted_succ {B : ℕ → L.Sub Unit} (b : ∀ i, Bdl (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (j r) :
    sheaf (sorted B (j + 1) (r + 1)) = sheaf (sorted B j (r + 1)) ⊔ sheaf (sorted B j r ⊓ B j) := by
  have s r : Bdl (sorted B j r) := Class.sorted _ fun i _ => b i
  have i r : Indep (sorted B j r) (B j) := .sorted fun i h => I h.ne
  have t := Bdl.inf (s r) (b j)
  have e := ht_atLeast_insert (fun i _ => b i) notMem_range_self (b j) (fun i h => I (mem_range.1 h).ne) r
  simp only [← range_add_one, ← sorted_eq_atLeast (I.set_pairwise _)] at e
  have := sheaf_sat_eq_iff (F := sheaf (sorted B j (r + 1)) ⊔ sheaf (sorted B j r ⊓ B j))
  rw [Hom.map_sup, sat_sheaf (s _), sat_sheaf t, ← sorted_succ] at this
  rw [this, height_sheaf_sup (s _) t, ← inf_assoc, inf_eq_left.2 (sorted_antitone B j r.le_succ), (i _).ht_inf (s _) (b j),
    (i _).ht_inf (s _) (b j), e]
  linarith

theorem tendsto_sorted_sec {B : ℕ → L.Sub Unit} (h : ∀ i, Off σ (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (j r) :
    Tendsto (fun k => exc (sec σ k (sorted B j r)) (sorted (fun i => sec σ k (B i)) j r)) atTop (𝓝 0) := by
  have o j r : Off σ (sorted B j r) := Class.sorted _ fun i _ => h i
  induction j generalizing r with
  | zero => cases r <;> simp
  | succ j ih =>
    rcases r with _ | r; · simp
    have o' := Class.inf _ (o j r) (h j)
    have t := ((tendsto_H1 (bot_le (a := sheaf (sorted B j (r + 1)) ⊓ sheaf (sorted B j r ⊓ B j)))).comp tendsto_natCast_atTop_atTop).add
      ((ih (r + 1)).add (ih r))
    simp only [add_zero] at t
    refine squeeze_zero (by simp) (fun k => ?_) t
    refine (excess_triangle₄ _ (sec σ k (sorted B j (r + 1)) ⊔ sec σ k (sorted B j r ⊓ B j)) _).trans (add_le_add ?_ ?_)
    · simp only [sec, ← reindex_sup, excess_reindex, sheaf_sorted_succ (fun i => (h i).2.1) I]
      exact σ.excess_sections_sup_le (Off.dom (o ..)) (Off.dom o')
    · grw [sorted_succ, excess_sup_sup, sec_inf (o ..) (h j), excess_inf_right_le]

end GaussianFoundations.Fibres
end
end

-- Fibres/EnoughSections.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Filter Topology Finset Equiv
variable {L F : Lin} [World L] [Sheaves L] [Tensor F] {ι α : Type} [Finite ι] {C : Constants L} {A : α → L.Sub Unit} {σ : Sections C A}
  {B : L.Sub Unit} {k : ℕ} {S : Set Site} {P : Class L} {ε : ℝ}

theorem rank_mul_corank_sub_height_le_excess (x : PPoint C.toClass P F) {N : F.Sub (Fin k)} (h : Off σ B) (o : On Sᶜ B) (n : On S N) :
    rk B * corank N - ht B ≤ exc (x (sec σ k B)) N := by
  have r {B} (h : Off σ B) : k * rk B - ht B ≤ rk (x (sec σ k B)) ∧ rk (x (sec σ k B)) ≤ k * rk B := by
    rw [x.rk_const (const_sec ..)]
    simpa [sec, show Bdl B from h.2.1] using And.intro (σ.le_rk_Γ (k := k) (Off.dom h)) (σ.rk_Γ_le (k := k) (Off.dom h))
  suffices rk (x (sec σ k B) ⊓ N) ≤ rk B * rk N by rw [excess_eq_rank_sub_rank_inf₂, corank, Nat.card_fin]; linarith [(r h).1]
  obtain ⟨S', l, c', n⟩ := On.exists_countable n
  obtain ⟨T, l', c, o⟩ := On.exists_countable (On.inter o h.2.2)
  obtain ⟨g, cp, -⟩ := exists_copies ℕ (σ.countable.union c') c c (by grind)
  have fix i s (m : s ∈ σ.sites) := cp.fix i s (.inl m)
  have h' i := Off.copy h (fix i)
  have same i : rk (x (sec σ k (perm (g i) B)) ⊓ N) = rk (x (sec σ k B) ⊓ N) := by
    rw [← (perm (g i)).rk_eq (x (sec σ k B) ⊓ N), Hom.map_inf, sec_perm σ (fix i), x.map_perm _ (x.le (const_sec ..)),
      On.fixed n fun s m => cp.fix i s (.inr m)]
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => (rk B + ε) * rk N + ε * k)
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨j, hj, j0⟩ := ((eventually_sum_min_binTail hε).and (eventually_gt_atTop 0)).exists
  refine le_of_mul_le_mul_left (le_trans ?_ (hj _ _ _ (rk_nonneg _) (rk_le_one _) (rk_nonneg _) k.cast_nonneg)) (Nat.cast_pos.2 j0)
  have := sum_rk_sorted (fun i => x (sec σ k (perm (g i) B)) ⊓ N) j
  simp only [same, sum_const, card_range, nsmul_eq_mul] at this
  refine this.ge.trans (sum_le_sum fun a _ => le_min (rk_mono (sorted_le (fun _ _ => inf_le_right) a.succ_pos)) ?_)
  refine le_trans (rk_mono (sorted_mono (fun _ _ => inf_le_left) (a + 1))) ?_
  grw [← x.map_sorted (fun _ => const_sec ..), ← cp.rk_sorted o,
    rk_mono (x.const.mono (Class.sorted _ fun _ _ => const_sec ..) (const_sec ..) (sorted_sec_le h' ..) |>.trans_eq' x.const_apply)]
  exact (r (Class.sorted _ fun i _ => h' i)).2

theorem sharp (h : Off σ B) (hε : 0 < ε) : ∃ T : Set Site, T.Countable ∧ Disjoint σ.sites T ∧ ∀ᶠ k in atTop,
    ∀ {F : Lin} [Tensor F] {P : Class L} (x : PPoint C.toClass P F) (N : F.Sub (Fin k)), On Tᶜ N →
      (rk B - 2 * ε) * corank N - 2 * ε ≤ exc (x (sec σ k B)) N := by
  obtain big | small := le_total (rk B) ε
  · exact ⟨∅, by simp, by simp, .of_forall fun k F _ P x N _ => by nlinarith [corank_nonneg N, exc_nonneg (x (sec σ k B)) N]⟩
  obtain ⟨T, l, c, o⟩ := On.exists_countable h.2.2
  obtain ⟨g, cp, -⟩ := exists_copies ℕ σ.countable c c (by grind)
  obtain ⟨m, r, lo, hi, hr, hh⟩ := exists_level (ht B) (ht_nonneg h.2.1) hε small (rk_le_one B)
  have h' i := Off.copy h (cp.fix i)
  refine ⟨T ∪ ⋃ i, g i '' T, c.union (Set.countable_iUnion fun _ => c.image _),
    cp.disjoint.union_right (Set.disjoint_iUnion_right.2 cp.shared), ?_⟩
  filter_upwards [(tendsto_sorted_sec h' (cp.indep o o) (m + 1) r).eventually_le_const hε] with k hk F _ P x N n
  have a := rank_mul_corank_sub_height_le_excess x (Class.sorted _ (j := m + 1) (k := r) fun i _ => h' i)
    (Class.sorted _ fun i _ => On.mono (On.image o _) (by rw [compl_compl]; exact (Set.subset_iUnion (g · '' T) i).trans (by simp))) n
  have b := (ht_sorted_le (fun i => (h' i).2.1) (cp.indep o o) (fun _ => Emb.rk_eq ..) (fun _ => ht_perm _ h.2.1) m r).trans hh
  replace hk := (x.exc_point_le₂ (x.le (const_sec ..)) (x.le (Class.sorted _ fun _ _ => const_sec ..))).trans hk
  rw [x.map_sorted fun _ => const_sec ..] at hk
  set G := fun i => x (sec σ k (perm (g i) B))
  have one : (1 - ε) * corank N - 2 * ε ≤ exc (sorted G (m + 1) r) N := by
    grw [excess_triangle₄ _ (sorted G (m + 1) r) N, cp.rk_sorted o] at a
    nlinarith [corank_nonneg N]
  have same i : exc (G i) N = exc (x (sec σ k B)) N :=
    exc_sec_perm x o c cp.disjoint (cp.fix i) (On.mono n (by gcongr; exact Set.subset_iUnion (g · '' T) i))
  have two : r * exc (sorted G (m + 1) r) N ≤ (m + 1) * exc (x (sec σ k B)) N := calc
    _ = ∑ _ ∈ range r, exc (sorted G (m + 1) r) N := by simp
    _ ≤ ∑ a ∈ range r, exc (sorted G (m + 1) (a + 1)) (sorted (fun _ => N) (m + 1) (a + 1)) :=
      sum_le_sum fun a h => excess_mono₃ (sorted_antitone _ _ (mem_range.1 h)) (sorted_le (by simp) a.succ_pos)
    _ ≤ _ := by grw [sum_le_sum_of_subset_of_nonneg (range_mono hi) (by simp), sum_excess_sorted_le₂]; simp [same]
  have three : (rk B - ε) * exc (sorted G (m + 1) r) N ≤ exc (x (sec σ k B)) N :=
    le_of_mul_le_mul_left (a := (m + 1 : ℝ)) (by nlinarith [exc_nonneg (sorted G (m + 1) r) N]) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left one (by linarith)).trans three)
  have := corank_nonneg N
  have : 0 ≤ (1 - rk B + ε) * (ε * (corank N + 2)) := mul_nonneg (by linarith [rk_le_one B]) (by positivity)
  linarith

theorem enough {B : L.Sub ι} (h : Off σ B) (hε : 0 < ε) : ∀ᶠ k in atTop,
    ∀ {F : Lin} [Tensor F] {P : Class L} (x : PPoint C.toClass P F) (S) (N : F.Sub (Fin k)), On Sᶜ B → On S N →
      (rk B - ε) * corank N - ε ≤ exc (x (σ.Γ k (sheaf B))) (N.left ι) := by
  cases isEmpty_or_nonempty ι
  · refine .of_forall fun k F _ P x S N _ _ => le_trans ?_ (exc_nonneg ..)
    have : rk B ≤ 0 := by simpa using rk_le_card B
    nlinarith [corank_nonneg N]
  have pos : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨T, c, o⟩ := exists_on B
  obtain ⟨Φ, p, m, oΦ⟩ := C.ample.exists_packing ι (σ.countable.union c)
  obtain ⟨U, lU, cU, oU⟩ := On.exists_countable oΦ
  have oσ : On σ.sitesᶜ Φ := On.mono oΦ (by simp)
  obtain ⟨V, cV, dV, H⟩ := sharp ((Off σ).pack (Off.const m oσ) h) (ε := ε / 2 / Nat.card ι) (by positivity)
  filter_upwards [H] with k H F _ P x S N oB n
  have cΓ := σ.const_Γ k (sheaf B)
  have main (N : F.Sub (Fin k)) (n : On (U ∪ V)ᶜ N) : (rk B - ε) * corank N - ε ≤ exc (x (σ.Γ k (sheaf B))) (N.left ι) := by
    have p' := x.isPacking m p
    have i : Indep N (x Φ) := On.indep n (x.on (x.le m) oU) (by grind)
    have a := H x N (On.mono n (by simp))
    have e := (p'.along (Fin k)).excess_pack_eq_mul_rank (X' := N.left ι)
      (On.indep_compl (x.on (x.le cΓ) (σ.on_Γ (lies_sheaf o))) (x.on (x.le m) oΦ)).base (Indep.base (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))))
    rw [p'.pack_left i, p'.rk_base, ← x.map_packAlong m, ← x.map_pack_const (Class.packAlong _ m) cΓ] at e
    grw [excess_mono₃ (x.mono (x.le (const_sec ..)) (x.le (Class.pack _ (Class.packAlong _ m) cΓ)) (sec_pack_le h p m oσ)) le_rfl, e,
      p.rk_pack (On.indep_compl (On.inr o) oΦ), le_mul_inv_iff₀ pos] at a
    exact a.trans_eq' (by field_simp)
  obtain ⟨S', l, c', n⟩ := On.exists_countable n
  obtain ⟨T', l', c, o⟩ := On.exists_countable oB
  obtain ⟨g, fix, d⟩ := exists_copy (σ.countable.union c) (c'.mono (Set.sdiff_subset (t := σ.sites))) (cU.union cV) (by grind)
  have fix' s (m : s ∈ σ.sites) := fix s (.inl m)
  have := main (perm g N) (On.mono (On.copy (T := S' \ σ.sites) (On.mono n (by simp)) fix')
    (Set.union_subset (by grind) d.subset_compl_left))
  rw [← (perm g).excess_hom_eq, ← x.map_perm g (x.le cΓ), ← σ.Γ_move _ _ fix', move_sheaf, On.fixed o fun s m => fix s (.inr m)]
  simpa [corank] using this

theorem enough_at {B : L.Sub ι} (h : Off σ B) (x : PPoint C.toClass P F) : Enough (fun k => x (σ.Γ k (sheaf B))) (rk B) σ.sites :=
  fun ε hε => (enough h hε).mono fun k H N n => by rw [defect]; linarith [H x _ N h.2.2 n]

end GaussianFoundations.Fibres
end
end

-- Fibres/PlacesAsConstants.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset MeasureTheory
variable {L : Lin} [World L] [Sheaves L] {ι κ α β : Type} [Finite ι] [Finite κ] {C : Constants L} {A : α → L.Sub Unit} {σ : Sections C A}
  {s : Finset β} {k : ℕ} {X : L.Sub Unit}

theorem Γ_inf_pow {Q : L.Sub κ} (h : C Q) (o : On σ.sitesᶜ Q) (x : Off σ X) : σ.Γ k (sheaf (X.pow κ ⊓ Q)) = (sec σ k X).tens Q := by
  rw [sheaf_inf (Bdl.pow x.2.1) (C.bundle_of_constant h), sheaf_pow x.2.1, σ.Γ_inf_const (Class.pow _ (Off.dom x)) h o, tens]
  congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [σ.mem_Γ_pow (Off.dom x), sec]

theorem sec_const (h : C X) (o : On σ.sitesᶜ X) : sec σ k X = X.pow (Fin k) := by rw [sec, σ.Γ_const k h o, pow_eq_right]

theorem map_sumFst_finset {L : Lin} (s : Finset β) (F : β → L.Sub ι) : (Lin.Sub.pi fun a : s => F a).map (.sumFst s) = s.sup F := by
  rw [map_sumFst_pi]; exact sup_attach ..

theorem map_Γ_pi_le {F : β → L.Sheaf ι} (h : ∀ a ∈ s, σ.Dom (F a)) :
    (σ.Γ k (.pi fun a : s => F a)).map ((Mat.sumFst s).right (Fin k)) ≤ s.sup fun a => σ.Γ k (F a) := by
  rintro _ ⟨x, m, rfl⟩
  simpa using fun_sum_mem (X := s.sup fun a => σ.Γ k (F a)) (s := univ) fun (a : s) _ =>
    le_sup (f := fun a => σ.Γ k (F a)) a.2 ((σ.mem_Γ_pi fun a : s => h a a.2).1 m a)

theorem generation_sup {Y : β → L.Sub ι} {N : L.Sub ι} {w : ℝ} (h : ∀ a ∈ s, Off σ (Y a)) (H : ∀ a ∈ s, H1 ⊥ (sheaf (Y a)) w ≤ 0)
    (n : C N) (o : On σ.sitesᶜ N) (p : 0 ≤ w) (l : w ≤ k) :
    (k - w) * exc (s.sup Y) N ≤ exc (s.sup fun a => σ.Γ k (sheaf (Y a))) ((σ.T k w).left ι ⊔ N.right (Fin k)) := by
  have := σ.generation_mod (F := .pi fun a : s => sheaf (Y a)) (.sumFst s) n o (Class.pi _ fun a => Off.dom (h a a.2)) p l le_rfl
  have e := H1_pi (F' := fun _ : s => ⊥) (F := fun a => sheaf (Y a)) (by simp) w
  rw [pi_bot] at e
  grw [σ.Γw_self, excess_mono₃ (map_Γ_pi_le fun a m => Off.dom (h a m)) le_rfl, e, sum_nonpos fun (a : s) _ => H a a.2] at this
  simpa only [Lax.map_pi, fun a : s => sat_sheaf (h a a.2).2.1, map_sumFst_finset, sub_zero] using this

theorem H1_inf_pow {Q : L.Sub κ} {a w : ℝ} (b : Bdl X) (n : Neutral Q) (i : Indep X Q) (H : SlopesGe 0 ⊥ X a) (l : -w ≤ a) :
    H1 ⊥ (sheaf (X.pow κ ⊓ Q)) w ≤ 0 := by
  rw [← above_sheaf ⟨Bdl.bot, b, bot_le⟩, sheaf_bot] at H
  have := H.smul (F := sheaf Q) (b := 0) fun G _ _ => by simp [height_neutral n]
  rw [sheaf_smul (apart_sheaf i), above_iff bot_le, ← sheaf_pow b, ← sheaf_inf n.1 (Bdl.pow b), inf_comm] at this
  exact (H1_anti bot_le (by linarith)).trans this

variable [Places L] {J : L.Place → ℝ} {F : L.Sheaf ι} {θ : ℝ}

theorem le_lenMod (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (h : ∀ᵐ v, J v ≠ 0 → share F v ≤ θ) :
    (Nat.card ι - θ) * ∫ v, J v ≤ lenMod J F := by
  rw [← integral_const_mul]
  refine integral_mono_ae (i.const_mul _) (integrable_lenTo F i) ?_
  filter_upwards [p, h] with v (p : 0 ≤ J v) h
  by_cases e : J v = 0; · simp [e]
  grw [← le_lenTo F v p, tail_le_share, h e, mul_comm]

variable [RegularDivisors L]

theorem lenMod_le_excess_add {Y : β → L.Sub Unit} (h : ∀ a ∈ s, Off σ (Y a)) (r : C.Regular A J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, lenMod J (s.sup fun a => sheaf (Y a)) ≤ exc (s.sup fun a => sec σ k (Y a)) (σ.van k J) + ε := by
  have d a m := Off.dom (h a m)
  have t := (σ.tendsto_excess_sections_map (.sumFst s) (Class.pi _ fun a : s => d a a.2)).add <|
    (tendsto_H1 (bot_le (a := s.sup fun a => sheaf (Y a)))).comp (tendsto_atTop_add_const_right _ (-∫ v, J v) tendsto_natCast_atTop_atTop)
  rw [add_zero, map_sumFst_finset s fun a => sheaf (Y a)] at t
  filter_upwards [t.eventually_le_const hε] with k t
  grw [← excess_mono₃ le_rfl (map_Γ_pi_le d), Function.comp, ← sub_eq_add_neg] at t
  have e a : (sec σ k (Y a)).left Unit = σ.Γ k (sheaf (Y a)) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [sec, Unique.forall_iff]
  have := excess_left₂ (κ := Unit) (s.sup fun a => sec σ k (Y a)) (σ.van k J)
  simp only [left_finsetSup, e, Nat.card_unique, Nat.cast_one] at this
  grw [σ.vanLaws.lenMod_le (Class.finsetSup _ d) r k, excess_triangle₄ _ (s.sup fun a => σ.Γ k (sheaf (Y a)))]
  linarith

theorem share_le_of_regular {Z : Flow} (c : Curve L Z) [MovingDivisors c] [PurePlaces c] (f : c.CurveSheaves F)
    (h : ∀ J, c.Regular J → (Nat.card ι - θ) * ∫ v, J v ≤ lenMod J F) (v) : share F v ≤ θ := by
  have l : sheafCorank F ≤ θ := by
    obtain ⟨D, _, p, -⟩ := c.exists_pure (z := 1) univ_mem
    obtain ⟨y, e⟩ := D.mass_eq.exists
    have := le_of_mul_le_mul_right ((h _ (D.regular y)).trans (lenMod_le_rk (D.integrable y) (.of_forall (D.nonneg y)) F)) (e ▸ p)
    rw [sheafCorank]; linarith
  refine le_of_forall_gt_imp_ge_of_dense fun t lt => ?_
  replace l := l.trans_lt lt
  have i := integrable_quantile l
  have a : lenMod (quantile F t) F ≤ (Nat.card ι - t) * ∫ v, quantile F t v := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_lenTo F i) (i.const_mul _) fun v => ?_
    dsimp only
    rw [lenTo, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_mono_on ((integrableOn_sub_tail ..).mono_set Set.Ioo_subset_Ioc_self) (by simp) measurableSet_Ioo
      fun a m => sub_le_sub_left (lt_tail_of_lt_quantile m.1.le m.2).le _).trans ?_
    simp [quantile_nonneg, mul_comm]
  have z := (integral_eq_zero_iff_of_nonneg (quantile_nonneg F t) i).1 <|
    le_antisymm (by nlinarith [h _ (c.C.regularLaws.quantile f l)]) (integral_nonneg (quantile_nonneg F t))
  refine closure_minimal le_rfl (isClosed_le (continuous_share F) continuous_const) (Measure.dense_of_ae (μ := volume) ?_ v)
  filter_upwards [z, ae_lt_quantile_iff F, ae_tail_zero F] with v z q e
  rw [← e, ← not_lt, ← q t l 0 le_rfl, z]; simp

end GaussianFoundations.Fibres
end
end

-- Fibres/Overlap.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset

theorem exists_sum_pos {T J : Type} [TopologicalSpace T] {K : Set T} (k : IsCompact K) {f : J → T → ℝ} (c : ∀ j, Continuous (f j))
    (n : ∀ j p, 0 ≤ f j p) (h : ∀ p ∈ K, ∃ j, f j p ≠ 0) : ∃ t : Finset J, ∃ d > 0, ∀ p ∈ K, d ≤ ∑ j : t, f j p := by
  obtain ⟨t, l⟩ := k.elim_finite_subcover (fun j => {p | f j p ≠ 0}) (fun j => isOpen_ne_fun (c j) continuous_const)
    fun p m => by simpa using h p m
  refine ⟨t, k.exists_forall_le' (by fun_prop) fun p m => ?_⟩
  obtain ⟨j, m, e⟩ := Set.mem_iUnion₂.1 (l m)
  exact sum_pos' (fun _ _ => n ..) ⟨⟨j, m⟩, mem_univ _, (n ..).lt_of_ne' e⟩

variable {L F : Lin} [World L] [Sheaves L] [Places L] [Tensor F] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {C P : Class L}
  {B : L.Sub ι} {S S' : Set Z}

def shift (z : Z) (x : c.Valued F) : c.Valued F :=
  x.comp (.ofPEmb (c.tr z) x.le (by simp)) (by simp +contextual) (by simp)

@[simp] theorem shift_apply (z : Z) (x : c.Valued F) : shift z x B = x (c.tr z B) := rfl

def genericAt (y : c.Point) (v : L.Place) : PPoint (y.Dom ⊓ c.C.toClass) y.Dom (Fib v) :=
  (c.place v).comp (.ofPEmb y.emb inf_le_left fun g _ _ => y.map_perm g _) (fun _ _ _ _ => y.const _) fun _ _ _ _ => c.alg_of_const (y.const _)

@[simp] theorem genericAt_apply (y : c.Point) (v : L.Place) : genericAt y v B = val v (y B) := rfl

def Agree (x : c.Valued F) (x' : PPoint C P F) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x X = x' X

def IsFlat (x : c.Valued F) (N : ∀ k : ℕ, F.Sub (Fin k)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃B : L.Sub ι⦄, Off c.σ B → Flat (fun k => x (c.σ.Γ k (sheaf B))) (rk B) c.σ.sites N

theorem exists_expr_ne {x x' : c.Valued F} {s s'} (h : ¬c.Meet x s x' s') :
    ∃ (ι : Type) (_ : Finite ι) (B : L.Sub ι), (c.Expr B ∧ On c.σ.sitesᶜ B) ∧ x (c.tr s B) ≠ x' (c.tr s' B) := by
  contrapose! h
  intro ι _ B a
  obtain ⟨Y, e, t⟩ := Class.closure_iff_seq.1 a
  have m : ∀ᶠ n in atTop, c.Alg (Y n) := .of_forall fun n => c.alg_of_expr (e n)
  refine tendsto_nhds_unique (((shift s x).tendsto m a t).congr fun n => ?_) ((shift s' x').tendsto m a t)
  obtain ⟨g, o⟩ := exists_on_compl c.σ.countable (Y n)
  have := h _ _ _ ⟨c.C.expr_perm g (e n), o⟩
  simpa [PPoint.map_perm, c.alg_of_expr (e n)] using this

variable [RegularDivisors L] [MovingDivisors c] {D D' E E' : c.Div}

theorem corank_K (x : PPoint C P F) {k} (h : P (D.K k)) : corank (x (D.K k)) = min D.mass k := by
  rw [corank, x.rk_eq h, D.rk_K, Nat.card_fin]; grind

theorem flat_K {x : c.Valued F} {x' : PPoint C P F} (a : Agree x x') (o : Off c.σ B) (hΓ : ∀ k, P (c.σ.Γ k (sheaf B))) (h : ∀ k, P (D.K k)) :
    Flat (fun k => x (c.σ.Γ k (sheaf B))) (rk B) c.σ.sites fun k => x' (D.K k) where
  on k := x'.on (h k) (D.on_K k)
  bounded := ⟨D.mass, fun k => by simp [corank_K x' (h k)]⟩
  small ε hε := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop D.mass] with k l
    grw [defect, corank_K x' (h k), min_eq_left l, a _ (c.σ.const_Γ ..), ← x'.map_left (h k), x'.exc_point_le₂ (hΓ k) (P.left (h k)),
      (D.exc_sections_mem_Icc₂ o.1 o.2.1 o.2.2 k).2, sub_self, hε]

theorem layer_le {x : c.Valued F} {x' : PPoint C P F} (a : Agree x x') (o : Off c.σ B) (hΓ : ∀ k, P (c.σ.Γ k (sheaf B)))
    (h' : ∀ k, P (D'.K k)) (h : ∀ k, P (D.K k)) {X : L.Sub ι} (hX : P X) (oX : On c.σ.sitesᶜ X) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
    exc (x (c.σ.Γ k (sheaf B)) ⊓ (x' (D'.K k)).left ι) ((x' (D.K k)).left ι ⊔ (x' X).right (Fin k)) ≤ D'.layer D B X k + ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop D'.mass,
    ((flat_K a o hΓ h').tendsto (enough_at o x)).eventually_const_le (neg_lt_zero.2 hε)] with k l t
  have p := P.inf (hΓ k) (P.left (κ := ι) (h' k))
  have b := (D'.exc_sections_mem_Icc₂ o.1 o.2.1 o.2.2 k).2
  have i := x'.inf_le (hΓ k) (P.left (h' k))
  rw [x'.map_left (h' k)] at i
  rw [defect_eq, corank_K x' (h' k), min_eq_left l, a _ (c.σ.const_Γ ..), x'.rk_eq (hΓ k)] at t
  rw [a _ (c.σ.const_Γ ..), ← x'.map_left_sup_right (h k) hX (On.indep_compl (D.on_K k) oX)]
  refine (excess_triangle₄ _ (x' (c.σ.Γ k (sheaf B) ⊓ (D'.K k).left ι)) _).trans ?_
  grw [excess_of_ge₂ i, x'.exc_point_le₂ p (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), x'.rk_eq p, Curve.Div.layer]
  rw [excess_eq_rank_sub_rank_inf₂] at b; linarith

variable [PurePlaces c]

theorem exists_layered (l : D' ≤ D) (k : IsCompact S) (e : D.EqOff D' S) : ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧
    ∀ {F : Lin} [Tensor F] {C P : Class L} {x : c.Valued F} {x' : PPoint C P F} {ι : Type} [Finite ι] {B : L.Sub ι}, Agree x x' →
      c.Alg B → Off c.σ B → (∀ k, P (c.σ.Γ k (sheaf B))) → (∀ E ∈ 𝒟, ∀ k, P (E.K k)) → (∀ s, P (c.tr s B)) →
      Layered (fun k => x (c.σ.Γ k (sheaf B))) (rk B) c.σ.sites (fun k => x' (D'.K k)) (fun k => x' (D.K k))
        ((fun s => x' (c.tr s B)) '' S) := by
  obtain ⟨𝒟, n, H⟩ := c.exists_chain l k e
  refine ⟨𝒟, n, @fun F _ C P x x' ι _ B a alg o hΓ hK hB ε hε => ?_⟩
  obtain ⟨n, E, s, mono, rfl, rfl, m, ms, H⟩ := H alg o.2.1 o.2.2 (half_pos hε)
  have p i := hK _ (m i)
  refine ⟨n, fun i k => x' ((E i).K k), fun i => x' (c.tr (s i) B), rfl, rfl,
    fun i j l k => x'.mono (p j k) (p i k) (Curve.Div.K_anti (mono l) k), fun i => flat_K a o hΓ (p i), fun i h => ⟨_, ms i h, rfl⟩, ?_⟩
  filter_upwards [(eventually_all_finset (range n)).2 fun i _ =>
    layer_le a o hΓ (p i) (p (i + 1)) (hB (s i)) (c.on_tr _ o.2.2) (ε := ε / 2 / (n + 1)) (by positivity)] with k h
  grw [sum_le_sum h, sum_add_distrib, H k, sum_const, card_range, nsmul_eq_mul]
  field_simp; linarith

theorem overlap_of_family (l : D' ≤ D) (l' : E' ≤ E) (k : IsCompact S) (k' : IsCompact S') (e : D.EqOff D' S) (e' : E.EqOff E' S') :
    ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧ ∀ {F : Lin} [Tensor F] {C P : Class L} (x : c.Valued F) (x' : PPoint C P F) {J : Type} {ι : J → Type}
      [∀ j, Finite (ι j)] (B : ∀ j, L.Sub (ι j)), Agree x x' → (∀ j, c.Expr (B j) ∧ On c.σ.sitesᶜ (B j)) →
      (∀ (t : Finset J) k, P (c.σ.Γ k (sheaf (.sigma fun j : t => B j)))) → (∀ E ∈ 𝒟, ∀ k, P (E.K k)) → (∀ j s, P (c.tr s (B j))) →
      (∀ s ∈ S, ∀ s' ∈ S', ∃ j, x (c.tr s (B j)) ≠ x' (c.tr s' (B j))) → ∀ R, IsFlat x R →
      Tendsto (fun k => overlap (x (D'.K k) ⊓ R k) (x (D.K k) ⊓ R k) (x' (E'.K k)) (x' (E.K k))) atTop (𝓝 0) := by
  obtain ⟨_, -, H⟩ := exists_layered l k e
  obtain ⟨𝒟, n, H'⟩ := exists_layered l' k' e'
  refine ⟨𝒟, n, @fun F _ C P x x' J ι _ B a ex hΓ hK hB ne R fl => ?_⟩
  have alg j := c.alg_of_expr (ex j).1
  obtain ⟨t, d, d0, hd⟩ := exists_sum_pos (k.prod k') (f := fun j p => exc (x (c.tr p.1 (B j))) (x' (c.tr p.2 (B j))))
    (fun j => continuous_excess₃ (x.continuous (fun _ => c.alg_tr _ (alg j)) (c.continuous_tr _).fst')
      (x'.continuous (fun _ => hB ..) (c.continuous_tr _).snd'))
    (by simp) fun p m => (ne _ m.1 _ m.2).imp fun j n e => n <|
      eq_of_le_of_rk_le (excess_eq_zero₂.1 e) (by simp [x.rk_eq, x'.rk_eq, hB, alg])
  have eB : c.Expr (.sigma fun j : t => B j) := Class.sigma _ fun j => (ex j).1
  have o : Off c.σ (.sigma fun j : t => B j) := ⟨c.C.regular_of_expr eB, c.isBundle_of_expr eB, Class.sigma _ fun j => (ex j).2⟩
  have aB := c.alg_of_expr eB
  have tr s := (c.tr s).map_sigma fun j : t => alg j
  have p s : P (c.tr s (.sigma fun j : t => B j)) := by rw [tr]; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have oX s := x.on (c.alg_tr s aB) (c.on_tr s o.2.2)
  refine ((H (x := x) (x' := x) (fun _ _ _ _ => rfl) aB o (fun _ => x.le (c.σ.const_Γ ..)) (by simp) (c.alg_tr · aB)).inf (fl o)
    (enough_at o x) (by simp [oX])).tendsto_overlap (H' a aB o (hΓ t) hK p) (enough_at o x)
    (Set.forall_mem_image.2 fun s _ => ⟨oX s, by rw [x.rk_eq (c.alg_tr s aB), c.rk_tr]⟩)
    (Set.forall_mem_image.2 fun s _ => x'.on (p s) (c.on_tr s o.2.2)) d0 ?_
  rintro _ ⟨s, m, rfl⟩ _ ⟨s', m', rfl⟩
  dsimp only
  rw [tr, tr, x.map_sigma fun _ => c.alg_tr _ (alg _), x'.map_sigma fun _ => hB .., excess_sigma]
  exact hd (s, s') ⟨m, m'⟩

omit [PurePlaces c] in
theorem isFlat_K {x x' : c.Valued F} (a : Agree x x') (D : c.Div) : IsFlat x fun k => x' (D.K k) :=
  fun _ _ _ o => flat_K a o (fun _ => x.le (c.σ.const_Γ ..)) D.alg_K

omit [PurePlaces c] in
theorem isFlat_top (x : c.Valued F) : IsFlat x fun _ => ⊤ := by simpa using isFlat_K (x := x) (x' := x) (fun _ _ _ _ => rfl) 0

theorem overlap_points {x x' : c.Valued F} (a : Agree x x') (l : D' ≤ D) (l' : E' ≤ E) (k : IsCompact S) (k' : IsCompact S')
    (e : D.EqOff D' S) (e' : E.EqOff E' S') (h : ∀ s ∈ S, ∀ s' ∈ S', ¬c.Meet x s x' s') {R} (f : IsFlat x R) :
    Tendsto (fun k => overlap (x (D'.K k) ⊓ R k) (x (D.K k) ⊓ R k) (x' (E'.K k)) (x' (E.K k))) atTop (𝓝 0) := by
  obtain ⟨_, -, H⟩ := overlap_of_family l l' k k' e e'
  choose ι _ B ex ne using fun p : S × S' => exists_expr_ne (h _ p.1.2 _ p.2.2)
  exact H x x' B a ex (fun _ _ => x.le (c.σ.const_Γ ..)) (by simp) (fun j s => c.alg_tr s (c.alg_of_expr (ex j).1))
    (fun s m s' m' => ⟨_, ne (⟨s, m⟩, ⟨s', m'⟩)⟩) R f

theorem overlap_generic (l : D' ≤ D) (l' : E' ≤ E) (k : IsCompact S) (k' : IsCompact S') (e : D.EqOff D' S) (e' : E.EqOff E' S') :
    ∀ᶠ y : c.Point in c.generic, ∀ v z z', (∀ s ∈ S, ∀ s' ∈ S', ¬y.Pure v ((s * z)⁻¹ * (s' * z'))) → Tendsto (fun k =>
      overlap (val v (c.tr z (D'.K k))) (val v (c.tr z (D.K k))) (val v (y (c.tr z' (E'.K k)))) (val v (y (c.tr z' (E.K k))))) atTop (𝓝 0) := by
  obtain ⟨𝒟, n, H⟩ := overlap_of_family l l' k k' e e'
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq Z
  have h : ∀ᶠ y in c.generic, ∀ (t : Finset ℕ) k, y.Dom (c.σ.Γ k (sheaf (.sigma fun j : t => c.A (u j)))) := by
    simp only [eventually_countable_forall]; exact fun _ _ => c.eventually_dom (c.alg_of_const (c.σ.const_Γ ..))
  filter_upwards [h, (eventually_countable_ball n).2 fun E _ => eventually_countable_forall.2 fun k => c.eventually_dom (E.alg_K k)]
    with y hΓ hK v z z' np
  refine (H (shift z (c.place v)) (genericAt (z' • y) v) (fun j => c.A (u j)) (fun _ _ _ h => by simp [h]) (by simp [c.off]) hΓ hK
    (by simp [y.dom_code]) (fun s m s' m' => ?_) _ (isFlat_top _)).congr (by simp)
  specialize np s m s' m'
  contrapose! np
  have := dense.equalizer (g := fun a => val v (c.A (a * (s * z)))) (h := fun a => val v (y (c.A (a * (s' * z')))))
    ((val v).continuous.comp (c.uniformContinuous.continuous.comp (continuous_id.mul continuous_const))) ((val v).continuous.comp (y.continuous_code.comp (continuous_id.mul continuous_const))) (funext (by simpa [mul_assoc] using np))
  exact fun a => by simpa [mul_assoc] using congrFun this (a * (s * z)⁻¹)

theorem corank_points {β : Type} {x : β → c.Valued F} {D : β → c.Div} {S : β → Set Z} (a : ∀ i j, Agree (x i) (x j))
    (k : ∀ i, IsCompact (S i)) (p : ∀ i, (D i).PureOn (S i)) (h : Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, ¬c.Meet (x i) s (x j) s')
    (t : Finset β) : Tendsto (fun k => corank (t.inf fun i => x i ((D i).K k))) atTop (𝓝 (∑ i ∈ t, (D i).mass)) := by
  have flat j (t : Finset β) : IsFlat (x j) fun k => t.inf fun i => x i ((D i).K k) := by
    induction t using Finset.cons_induction with
    | empty => exact isFlat_top _
    | cons i t n ih => simp only [inf_cons]; exact fun _ _ _ o => (isFlat_K (a j i) (D i) o).inf (ih o) (enough_at o _)
  have small j (t : Finset β) (n : j ∉ t) :
      Tendsto (fun k => overlap ⊤ (t.inf fun i => x i ((D i).K k)) ⊤ (x j ((D j).K k))) atTop (𝓝 0) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons i t _ ih =>
      have := (ih (by grind)).add (overlap_points (a i j) (D i).zero_le (D j).zero_le (k i) (k j) (p i) (p j) (h (by grind)) (flat i t))
      rw [add_zero] at this
      refine this.congr fun k => ?_
      simp only [Curve.Div.K_zero, PPoint.map_top, top_inf_eq, overlap_eq le_top le_top, overlap_eq inf_le_right le_top, inf_cons]
      ring
  induction t using Finset.cons_induction with
  | empty => simp
  | cons j t n ih =>
    rw [sum_cons, ← sub_zero (_ + _)]
    refine ((ih.const_add _).sub (small j t n)).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (D j).mass] with k l
    have := corank_sup_add_inf (x j ((D j).K k)) (t.inf fun i => x i ((D i).K k))
    rw [corank_K _ ((D j).alg_K k), min_eq_left l, corank, sup_comm] at this
    rw [inf_cons, overlap_top, rk_top]; linarith

end GaussianFoundations.Fibres
end
end

-- Fibres/LeadingCoefficients.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset MeasureTheory Equiv
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {P β : Type} {T : Set Site} {g : P → Perm Site}

def Letter (c : Curve L Z) (X : L.Sub Unit) : Prop := ∃ z, X = c.A z ∨ ∃ y : c.Point, X = y (c.A z)

section
variable {X : L.Sub Unit} (h : Letter c X)
include h

theorem Letter.on (o : ∀ z, On T (c.A z)) : On T X := by obtain ⟨z, rfl | ⟨y, rfl⟩⟩ := h; exacts [o z, y.on (o z)]
theorem Letter.alg : c.Alg X := by obtain ⟨z, rfl | ⟨y, rfl⟩⟩ := h; exacts [c.alg_code z, c.alg_of_const (y.const _)]
theorem Letter.isBundle_subspace : Bdl X := by obtain ⟨z, rfl | ⟨y, rfl⟩⟩ := h <;> simp

theorem Letter.far {x : c.Point} {v} (d : x.Dom X) (n : ¬x.Near v) : rk (c.A 1) + c.gap / 4 ≤ rk (val v (x (c.A 1)) ⊔ val v X) := by
  suffices rk X = rk (c.A 1) ∧ c.gap / 2 ≤ dist (val v X) (val v (x (c.A 1))) by
    rw [rk_sup_eq_dist, Spec.rk_eq, Spec.rk_eq, x.emb.rk_eq (x.dom_code 1), dist_comm]; linarith
  obtain ⟨z, rfl | ⟨y, rfl⟩⟩ := h
  · exact ⟨c.rk_code z, not_lt.1 fun h => n ⟨_, _, h⟩⟩
  · rw [c.dist_val_const v (y.const _) (x.const _), ← x.map_const (y.const _), x.emb.dist_eq d (x.dom_code 1), x.emb.rk_eq d, dist_comm]
    exact ⟨(y.emb.rk_eq (y.dom_code z)).trans (c.rk_code z), (half_le_self c.gap_pos.le).trans (c.gap_le 1 (y.const _))⟩

end

theorem off_copy {τ : Sections c.C c.A} {X : L.Sub Unit} {g : Perm Site} (r : c.Reg X) (b : Bdl X) (o : On T X)
    (d : Disjoint τ.sites (g '' T)) : Off τ (perm g X) := ⟨c.C.regular_perm g r, (subbundle_perm_iff g).2 b, On.compl (On.image o g) d⟩

theorem image_finsetSup {ι : Type} [Finite ι] (v : L.Place) (s : Finset β) {Y : β → L.Sub ι} (b : ∀ a, Bdl (Y a)) :
    Places.image v (s.sup fun a => sheaf (Y a)) = s.sup fun a => val v (Y a) := by
  induction s using Finset.cons_induction <;> simp [*]

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c] [Fintype P] [DecidableEq P] [Fintype β] {B : β → Finset P} {j : ℕ}
  {X : P → L.Sub Unit} (cp : Copies c.σ.sites T g) (o : ∀ z, On T (c.A z)) (hX : ∀ p, Letter c (X p))
  (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (hj : ∀ i, #(B i) = j)
include cp o hX hB hj

theorem words_full {τ : Sections c.C c.A} (d : ∀ p, Disjoint τ.sites (g p '' T)) {J} (r : c.Regular J) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (1 - Fintype.card β * (1 - binTail (rk (c.A 1) + c.gap / 4) j K)) * ∫ v, J v ≤
      exc (wordSpan B K (fun s => (s.inf fun p => perm (g p) (c.A 1)).pow (Fin k)) fun t => sec τ k (t.inf fun p => perm (g p) (X p)))
        (τ.van k J) + ε := by
  have e : ∀ᶠ x in c.generic, (∀ p, x.Dom (X p)) ∧ (∀ p, x.Dom (perm (g p) (c.A 1))) ∧ (∀ k, x.Dom (τ.van k J)) ∧
      ∀ k (t : Finset P), x.Dom (sec τ k (t.inf fun p => perm (g p) (X p))) := by
    simp only [eventually_and, eventually_countable_forall]
    exact ⟨fun p => c.eventually_dom (hX p).alg, fun p => c.eventually_dom (by simp),
      fun k => c.eventually_dom (c.alg_of_const (τ.vanLaws.const ..)), fun k t => c.eventually_dom (c.alg_of_const (const_sec ..))⟩
  obtain ⟨x, ⟨dX, dA, dV, dS⟩, near⟩ := (e.and (c.regular_near r)).exists
  set a := fun p => perm (g p) (x (c.A 1))
  set b := fun p => perm (g p) (X p)
  have oa p : On (g p '' T) (a p) := On.image (x.on (o 1)) _
  have ob p : On (g p '' T) (b p) := On.image ((hX p).on o) _
  have ca p : c.C (a p) := c.const_perm.2 (x.const _)
  have ab p : c.Alg (b p) := c.alg_perm.2 (hX p).alg
  have fa (s : Finset P) : Off τ (s.inf a) := Class.finsetInf _ fun p _ => Off.const (ca p) (On.compl (oa p) (d p))
  have fb (s : Finset P) : Off τ (s.inf b) := Class.finsetInf _ fun p _ => off_copy (c.reg_of_alg (hX p).alg) (hX p).isBundle_subspace ((hX p).on o) (d p)
  have f (w : Finset P × Finset P) := Class.inf _ (fa w.1) (fb w.2)
  filter_upwards [lenMod_le_excess_add (s := level B K) (fun w _ => f w) r hε] with k h
  refine le_trans ?_ (h.trans_eq ?_)
  · obtain ⟨_, -, t⟩ := r
    refine (le_lenMod t.integrable t.nonneg (θ := Fintype.card β * (1 - binTail (rk (c.A 1) + c.gap / 4) j K))
      (near.mono fun v z n => ?_)).trans_eq' (by simp)
    refine (corank_wordSpan_le (k := K) cp.pairwise (fun p => on_val v (oa p)) (fun p => on_val v (ob p)) hB hj
      (add_nonneg (rk_nonneg _) (by linarith [c.gap_pos])) fun p => ?_).trans_eq' ?_
    · simpa only [a, b, val_perm, ← Hom.map_sup, Emb.rk_eq] using (hX p).far (dX p) (mt z n)
    rw [share, image_finsetSup v _ fun w => (f w).2.1, corank, wordSpan]
    congr 2; refine sup_congr rfl fun w m => ?_
    have i : Indep (w.1.inf a) (w.2.inf b) := .finsetInf fun p hp => .symm <| .finsetInf fun q hq =>
      On.indep (ob q) (oa p) (cp.pairwise ((mem_level.1 m).1.symm.forall_ne_finset hq hp))
    have aa p := c.alg_of_const (ca p)
    simp only [← c.place_apply]
    rw [PPoint.map_inf_of_indep _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) i, PPoint.map_finsetInf _ aa fun p q n => On.indep (oa p) (oa q) (cp.pairwise n),
      PPoint.map_finsetInf _ ab fun p q n => On.indep (ob p) (ob q) (cp.pairwise n)]
  · rw [wordSpan, eq_comm, ← x.emb.exc_apply_apply (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (dV k), x.map_const (τ.vanLaws.const ..), x.emb.map_finsetSup (by intros; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
    congr 2; refine sup_congr rfl fun w _ => ?_
    rw [x.emb.map_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (dS ..), x.map_const (const_sec ..), x.emb.map_pow (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), x.emb.map_finsetInf fun p _ => dA p,
      sec_inf (fa _) (fb _), sec_const (X := w.1.inf a) (Class.finsetInf _ fun p _ => ca p) (fa _).2.2]
    simp only [x.map_perm, a]

theorem leading (cT : T.Countable) (K n : ℕ) {h w₀ : ℝ} {w : ℕ} (h0 : 0 ≤ h) (big : Fintype.card P * h ≤ w₀) (l : w₀ ≤ w) (v : L.Place) :
    corank (val v (c.σ.T w w₀) ⊔
      val v (wordSpan B K (fun s => sec c.σ w (s.inf fun p => perm (g p) (c.A 1))) fun t => (t.inf fun p => perm (g p) (X p)).pow (Fin w))) ≤
    (w - w₀) * (Fintype.card β * (1 - binTail (rk (c.A 1) + c.gap / 4) j (K + n)) +
      (1 + 2 * (rk (c.A 1) - rk (step ⊥ (c.A 1) (-h)))) ^ Fintype.card P / 2 ^ n) := by
  obtain ⟨g', d⟩ := c.σ.exists_copy (c.σ.countable.union (Set.countable_iUnion fun p => cT.image (g p)))
  generalize c.σ.copy g' = τ at d
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  have w0 : 0 ≤ w₀ := le_trans (by positivity) big
  have q : IsSubbundlePair ⊥ (c.A 1) := ⟨Bdl.bot, c.bdl 1, bot_le⟩
  have os := on_step q (Class.bot _) (o 1) (-h)
  have full {J} (r : c.Regular J) {ε} := words_full cp o hX hB hj d.2 r (K + n) (ε := ε)
  set θ := Fintype.card β * (1 - binTail (rk (c.A 1) + c.gap / 4) j (K + n))
  set a := fun p => perm (g p) (c.A 1)
  set a' := fun p => perm (g p) (step ⊥ (c.A 1) (-h))
  set b := fun p => perm (g p) (X p)
  have oa p : On (g p '' T) (a p) := On.image (o 1) _
  have oa' p : On (g p '' T) (a' p) := On.image os _
  have ob p : On (g p '' T) (b p) := On.image ((hX p).on o) _
  have le p : a' p ≤ a p := (perm _).mono (step_le q _)
  have fa (s : Finset P) : Off c.σ (s.inf a) := Class.finsetInf _ fun p _ => off_copy (by simp) (c.bdl 1) (o 1) (cp.shared p)
  have fa'' p : Off c.σ (a' p) := off_copy (c.C.regular_step q (by simp) (by simp) _) (bundle_step q _) os (cp.shared p)
  have fa' (s : Finset P) : Off c.σ (s.inf a') := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have fb (s : Finset P) : Off τ (s.inf b) := Class.finsetInf _ fun p _ => off_copy (c.reg_of_alg (hX p).alg) (hX p).isBundle_subspace ((hX p).on o) (d.2 p)
  have sa (s : Finset P) : On τ.sitesᶜ (sec c.σ w (s.inf a)) :=
    On.mono (on_sec _ (Class.finsetInf _ fun p _ => On.compl (oa p) (d.2 p))) (Set.union_subset d.1.subset_compl_left le_rfl)
  have sb k (t : Finset P) {S} (d : Disjoint τ.sites S) (h : ∀ p ∈ t, Disjoint S (g p '' T)) : On Sᶜ (sec τ k (t.inf b)) :=
    On.mono (on_sec _ (Class.finsetInf _ fun p m => On.compl (ob p) (h p m))) (Set.union_subset d.subset_compl_right le_rfl)
  have oT := On.compl (c.σ.on_T w w₀) d.1
  have fG (u : Finset P × Finset P) : Off τ (sec c.σ w (u.1.inf a) ⊓ (u.2.inf b).pow (Fin w)) :=
    Class.inf _ (Off.const (const_sec ..) (sa _)) (Class.pow _ (fb _))
  have dT := τ.dom_const (c.σ.const_T ..) oT
  have dF := Class.sup _ dT (Class.finsetSup _ (s := level B K) fun u _ => Off.dom (fG u))
  refine le_trans ?_ (share_le_of_regular c dF.1 (fun J r => ?_) v)
  · rw [share, image_sup, image_finsetSup v _ fun u => (fG u).2.1, image_sheaf v (c.C.bundle_of_constant (c.σ.const_T ..))]
    exact corank_anti (sup_le_sup_left (Finset.sup_le fun u m => (val v).mono (by unfold wordSpan; exact le_sup_of_le m le_rfl)) _)
  set F := sheaf (c.σ.T w w₀) ⊔ _
  set θ' := (1 + 2 * (rk (c.A 1) - rk (step ⊥ (c.A 1) (-h)))) ^ Fintype.card P / 2 ^ n
  refine le_of_tendsto (x := 𝓝[>] 0) (f := fun ε => (w - w₀) * ((1 - θ - θ') * (∫ v, J v) - ε) + w₀ * ∫ v, J v)
    ((Continuous.tendsto' (by fun_prop) 0 _ (by rw [Nat.card_fin]; ring)).mono_left inf_le_left)
    (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨k, one, lk⟩ := ((full r hε).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J v))).exists
  have oN := τ.vanLaws.on k J
  have rN : corank (τ.van k J) = ∫ v, J v := by simp [corank, τ.vanLaws.rk_eq r, lk]
  have sb' t := sb k t d.1 fun p _ => cp.shared p
  set W := wordSpan B K (fun s => (s.inf a').pow (Fin k)) fun t => sec τ k (t.inf b)
  have two : _ ≤ _ * θ' := excess_wordSpan_le (B := B) (k := K) cp.pairwise oa oa' le
    (fun t p n => sb k t (d.2 p) fun q m => cp.pairwise (ne_of_mem_of_not_mem m n).symm)
    (sub_nonneg.2 (rk_mono (step_le q (-h)))) (by simp [a, a']) n fun p => On.compl oN (d.2 p).symm
  replace two : (1 - θ - θ') * (∫ v, J v) - ε ≤ exc W (τ.van k J) := by
    grw [excess_triangle₄ _ (W ⊔ τ.van k J), two, excess_sup_le₂, excess_self₃, rN] at one; linarith
  have three := generation_sup (σ := c.σ) (s := level B K) (Y := fun u => (u.1.inf a').pow (Fin k) ⊓ sec τ k (u.2.inf b))
    (fun u _ => Class.inf _ (Class.pow _ (fa' _)) (Off.const (const_sec ..) (sb' _))) (fun u m => by
      have i : Indep (u.1.inf a') (sec τ k (u.2.inf b)) := .finsetInf fun p hp => On.indep_compl (oa' p) <|
        sb k _ (d.2 p) fun q hq => cp.pairwise ((mem_level.1 m).1.forall_ne_finset hp hq)
      refine H1_inf_pow (fa' _).2.1 (c.C.neutral (const_sec ..)) i (SlopesGe.product_sub (fun p _ => (fa'' p).2.1)
        ((cp.indep os os).set_pairwise _) (a := fun _ => -h) fun p _ => ?_) ?_
      · simpa [a', ← step_perm _ q] using slopesGe_step (Y' := ⊥) (Y := perm (g p) (c.A 1)) ⟨Bdl.bot, by simp, bot_le⟩ (-h)
      · grw [← big, ← card_le_univ u.1]; simp)
    (τ.vanLaws.const k J) (On.compl oN d.1.symm) w0 l
  simp only [Γ_inf_pow (const_sec ..) (sb' _) (fa' _)] at three
  set M := (level B K).sup fun u => (sec c.σ w (u.1.inf a')).tens (sec τ k (u.2.inf b))
  have sub : M ⊔ (c.σ.T w w₀).left (Fin k) ≤ (τ.Γ k F).reindex (prodComm ..) := by
    refine sup_le (Finset.sup_le fun u m => ?_) ?_
    · grw [← Lin.Sub.reindex_mono (τ.Γ_mono (Off.dom (fG u)) dF (le_sup_of_le_right (le_sup_of_le m le_rfl))), inf_comm, Γ_inf_pow (const_sec ..) (sa _) (fb _),
        tens_comm, Lin.Sub.tens_mono (sec_mono (fa' _) (fa u.1) (inf_mono_fun fun p _ => le p)) le_rfl]
    · grw [← Lin.Sub.reindex_mono (τ.Γ_mono dT dF le_sup_left), τ.Γ_const k (c.σ.const_T ..) oT, left_eq_right]
  have four := (excess_mono₃ sub (le_refl ((τ.van k J).right (Fin w)))).trans <| (τ.vanLaws.excess_le_lenMod dF r k).trans_eq' <| by
    rw [← excess_reindex _ _ (prodComm ..), ← tens_top, tens_comm, top_tens]
  have five := rk_left_sup_right (On.indep (c.σ.on_T w w₀) oN d.1.symm)
  rw [← corank.eq_1 (τ.van k J), rN, c.σ.rk_T w0 l] at five
  rw [exc, sup_assoc, rk_right, show rk (τ.van k J) = k - ∫ v, J v by simp [← rN, corank]] at four
  replace three := (mul_le_mul_of_nonneg_left two (sub_nonneg.2 l)).trans three
  rw [exc, five] at three
  simp only [Nat.card_fin] at three four
  linarith

end GaussianFoundations.Fibres
end
end

-- Fibres/Vanishing.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset MeasureTheory Equiv
open scoped ENNReal

theorem pi_count (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (m k : ℕ) :
    (Measure.pi fun _ : Fin m => μ).real {e | k ≤ #{i | a < e i}} = binTail (μ.real (.Ioi a)) m k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    rcases k with _ | k; · simp
    have ms k : MeasurableSet {e : Fin m → ℝ≥0∞ | k ≤ #{i | a < e i}} := by
      simp only [card_filter]
      exact measurableSet_le measurable_const (measurable_sum _ fun i _ =>
        .ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const)
    have := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).measureReal_preimage
      (((measurableSet_Ioi (a := a)).compl.prod (ms (k + 1))).union ((measurableSet_Ioi (a := a)).prod (ms k))).nullMeasurableSet
    rw [measureReal_union (Set.disjoint_prod.2 (.inl disjoint_compl_left)) (measurableSet_Ioi.prod (ms k)), measureReal_prod_prod, measureReal_prod_prod,
      ih, ih, probReal_compl_eq_one_sub measurableSet_Ioi] at this
    rw [binTail_succ, ← this]
    congr 1; ext e
    by_cases h : a < e 0 <;> simp [Fin.card_filter_univ_succ, h, -Set.compl_Ioi, Fin.tail] <;> rfl

theorem le_wordOrder {m k n : ℕ} {a : ℝ≥0∞} {e : Fin m → ℝ≥0∞} (h : m + n - k ≤ #{i | a < e i}) : n * a ≤ wordOrder k e :=
  le_wordOrder_iff.2 fun t ht => by
    set u : Finset (Fin m) := {i | a < e i}
    have : n ≤ #(t ∩ u) := by have := card_union_add_card_inter t u; have := card_finset_fin_le (t ∪ u); omega
    grw [this, ← sum_le_sum_of_subset (inter_subset_left (s₂ := u)), ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (by simp +contextual [u, le_of_lt])

variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem lenTo_words_le {I : L.Sheaf Unit} {g : ℕ → Perm Site} {j : ℕ} (s : Separate (fun i => move (g i) I) j) {t : ℝ} (t0 : 0 ≤ t) (K n : ℕ) (v) :
    lenTo (words (fun i => move (g i) I) j K) v (n * quantile I t v) ≤ (1 - binTail t j (j + n - K)) * (n * quantile I t v) := by
  rw [lenTo, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_mono_on (g := fun _ => 1 - binTail t j (j + n - K)) ((integrableOn_sub_tail ..).mono_set Set.Ioo_subset_Ioc_self)
    (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun b ⟨b0, l⟩ => ?_).trans (by simp [mul_nonneg, quantile_nonneg, mul_comm])
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (b0.trans l) (quantile_nonneg ..)
  obtain ⟨a, lo, hi⟩ := exists_between ((div_lt_iff₀' n0).2 l)
  have a0 : 0 < a := lt_trans (by positivity) lo
  grw [binTail_mono t0 (lt_tail_of_lt_quantile a0.le hi).le measureReal_le_one]
  rw [tail, tail, law_words s, ← pi_count, map_measureReal_apply (Places.measurable_wordOrder _) measurableSet_Ioi]
  simp only [law_move, Nat.card_unique, Nat.cast_one]
  refine sub_le_sub_left (measureReal_mono fun e h => lt_of_lt_of_le ?_ (le_wordOrder h)) _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n0.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact (div_lt_iff₀' n0).1 lo

theorem sheaf_word_le {P : Type} [DecidableEq P] {a b : P → L.Sub Unit} {S : P → Set Site} (hS : Pairwise fun p q => Disjoint (S p) (S q))
    (ha : ∀ p, Bdl (a p) ∧ On (S p) (a p)) (hb : ∀ p, Bdl (b p) ∧ On (S p) (b p)) {Y : L.Sheaf Unit} (u : Finset P)
    (h : ∀ p ∈ u, Y ≤ sheaf (a p) ∨ Y ≤ sheaf (b p)) : Y ≤ ∏ p ∈ u, (sheaf (a p) ⊔ sheaf (b p)) := by
  have l p := Class.sup _ (lies_sheaf (ha p).2) (lies_sheaf (hb p).2)
  induction u using Finset.cons_induction with
  | empty => exact le_top
  | cons q u n ih =>
    rw [forall_mem_cons] at h
    have ap {F : L.Sheaf Unit} (f : Lies (S q) F) : Sheaf.Apart F (∏ p ∈ u, (sheaf (a p) ⊔ sheaf (b p))) :=
      .prod_right fun p m => Lies.apart f (l p) (hS (ne_of_mem_of_not_mem m n).symm)
    have pa := ap (lies_sheaf (ha q).2)
    have pb := ap (lies_sheaf (hb q).2)
    rw [prod_cons, pa.sup_mul pb, sheaf_mul pa, sheaf_mul pb]
    have := ih h.2
    obtain h | h := h.1 <;> order

variable [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] {r : ℝ}

theorem words_vanish {T : Set Site} {g : ℕ → Perm Site} (cp : Copies c.σ.sites T g) (o : On T (c.A 1)) (r0 : 0 < r) (l : r < c.gap) {j K : ℕ} (lK : K ≤ j) (n w : ℕ) :
    ∃ G, c.Alg G ∧ exc G ((n • c.N r 1 1).K w) ≤ binTail (rk (c.A 1) + r / 2) j (K - n) * (n • c.N r 1 1).mass ∧
      ∀ s ⊆ range j, ∀ t ⊆ range j, K ≤ #(s ∪ t) →
        sec c.σ w (s.inf fun i => perm (g i) (c.A 1)) ⊓ (t.inf fun i => perm (g i) (c.A 1)).pow (Fin w) ≤ G := by
  set a := fun i => perm (g i) (c.A 1)
  set D := n • c.N r 1 1
  have e : ∀ᶠ y in c.generic, (∀ i, y.Dom (a i)) ∧ ∀ s : Finset ℕ, y.Dom (sec c.σ w (s.inf a)) := by
    simp only [eventually_and, eventually_countable_forall]
    exact ⟨fun i => c.eventually_dom (by simp [a]), fun s => c.eventually_dom (c.alg_of_const (const_sec ..))⟩
  obtain ⟨y, ⟨dA, dS⟩, good, mul, q⟩ := (e.and (D.good.and (((c.N r 1 1).coe_nsmul n).and (c.coe_N l 1 1)))).exists
  let W := {u ∈ (range j).powerset ×ˢ (range j).powerset | K ≤ #(u.1 ∪ u.2)}
  have d : y.Dom (W.sup fun u => sec c.σ w (u.1.inf a) ⊓ (u.2.inf a).pow (Fin w)) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  refine ⟨_, y.alg d, ?_, fun s hs t ht h => le_sup_of_le (b := (s, t)) (by simp [W, *]) le_rfl⟩
  let I := sheaf (c.A 1) ⊔ sheaf (y (c.A 1))
  have eI i : move (g i) I = sheaf (a i) ⊔ sheaf (y (a i)) := by simp [I, a]
  have lI : Lies T I := Class.sup _ (lies_sheaf o) (lies_sheaf (y.on o))
  have sep : Separate (fun i => move (g i) I) j := ⟨_, fun i _ => Lies.image lI (g i), fun _ _ _ h => cp.pairwise h.ne⟩
  have fa i : Off c.σ (a i) := Off.copy ⟨by simp, c.bdl 1, c.off 1⟩ (cp.fix i)
  have fb i : Off c.σ (y (a i)) := Off.const (y.const _) (y.on (fa i).2.2)
  have dom : c.σ.Dom (words (fun i => move (g i) I) j K) := words_rel (I' := 1) (fun F _ => c.σ.Dom F) (Class.top _) (Class.bot _)
    (Class.sup _) (fun h h' => ⟨c.C.sheaves_mul h.1 h'.1, Lies.mul h.2 h'.2⟩) (fun i _ => eI i ▸ Class.sup _ (Off.dom (fa i)) (Off.dom (fb i))) K
  have sub : y (W.sup fun u => sec c.σ w (u.1.inf a) ⊓ (u.2.inf a).pow (Fin w)) ≤
      (c.σ.Γ w (words (fun i => move (g i) I) j K)).reindex (.prodPUnit _) := by
    rw [y.emb.map_finsetSup (by intros; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
    refine Finset.sup_le fun u m => ?_
    simp only [W, mem_filter, mem_product, mem_powerset] at m
    have f : Off c.σ (u.2.inf fun i => y (a i)) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
    rw [y.emb.map_inf (dS _) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), y.map_const (const_sec ..), y.emb.map_pow (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), y.emb.map_finsetInf fun i _ => dA i,
      ← sec_const (Class.finsetInf _ fun _ _ => y.const _) f.2.2, ← sec_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) f]
    refine reindex_mono (c.σ.Γ_mono (Off.dom (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))) dom (le_trans ?_ (prod_le_words sep (union_subset m.1.1 m.1.2) m.2)))
    simp only [eI]
    exact sheaf_word_le cp.pairwise (fun i => ⟨(fa i).2.1, On.image o _⟩) (fun i => ⟨y.isBundle_point_apply _, y.on (On.image o _)⟩) _ fun i m =>
      (mem_union.1 m).imp (fun m => sheaf_mono (fa i).2.1 (inf_le_of_left_le (inf_le m)))
        fun m => sheaf_mono (y.isBundle_point_apply _) (inf_le_of_right_le (inf_le m))
  rw [← y.emb.exc_apply_apply d (good.dom w), good.apply_K, ← good.mass_eq, ← integral_const_mul,
    show c.σ.van w (D y) = ((c.σ.van w (D y)).left Unit).reindex (.prodPUnit _) by apply Lin.Sub.ext; intro; simp]
  grw [excess_mono₃ sub le_rfl, excess_reindex, c.σ.vanLaws.excess_le_lenMod dom (D.regular y)]
  refine integral_mono_ae (integrable_lenTo _ (D.integrable y)) ((D.integrable y).const_mul _) ?_
  filter_upwards [mul, q] with v mul q
  have t0 : 0 ≤ 1 - rk (c.A 1) - r / 2 := by linarith [c.gap_le_one_sub_rk 1, c.gap_pos]
  grw [mul, q, lenTo_words_le sep t0, one_sub_binTail, sub_sub, sub_sub_cancel]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg n.cast_nonneg (quantile_nonneg ..))
  exact binTail_antitone (by linarith [rk_nonneg (c.A 1)]) (by linarith) j (by omega)

theorem exists_cover {D : c.Div} {S : Set Z} (k : IsCompact S) (p : D.PureOn S) (r0 : 0 < r) (l : r < c.gap) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Finset Z) (n : ℕ), ∀ w, exc (U.inf fun u => c.tr u ((n • c.N r 1 1).K w)) (D.K w) ≤ ε := by
  obtain ⟨U, cover⟩ := k.elim_finite_subcover (fun u => {s | dist (c.A s) (c.A u) < r}) (fun u => isOpen_lt (c.uniformContinuous.continuous.dist continuous_const) continuous_const)
    fun s _ => Set.mem_iUnion.2 ⟨s, by simpa⟩
  let E (n : ℕ) := U.sup fun u => n • c.N r 1 u
  have e : ∀ᶠ y in c.generic, ∀ n : ℕ, (∫ v, (E n ⊓ D) y v = (E n ⊓ D).mass) ∧ (E n ⊓ D) y =ᵐ[volume] E n y ⊓ D y ∧
      ∀ u : U, ∀ᵐ v, n * c.N r 1 u y v ≤ E n y v := by
    refine eventually_countable_forall.2 fun n => (Curve.Div.mass_eq _).and <| ((E n).coe_inf D).and <| eventually_all.2 fun u => ?_
    filter_upwards [(c.N r 1 u).coe_nsmul n, Curve.Div.le_iff.1 (le_sup (f := fun u => n • c.N r 1 u) u.2)] with y a b
    filter_upwards [a, b] with v a b using a ▸ b
  obtain ⟨y, e, pos, p, zero, mass⟩ := (e.and <| (eventually_all.2 fun u : U => c.N_pos l 1 u).and <|
    Eventually.and p (Curve.Div.coe_zero.and D.mass_eq)).exists
  have t : Tendsto (fun n => (E n ⊓ D).mass) atTop (𝓝 D.mass) := by
    simp only [← mass, ← fun n => (e n).1]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (Curve.Div.integrable ..).1) (D.integrable y)
      (fun n => (e n).2.1.mono fun v h => by rw [Real.norm_of_nonneg (by simp), h]; exact inf_le_right) ?_
    filter_upwards [ae_all_iff.2 fun n => (e n).2.1, ae_all_iff.2 fun n => ae_all_iff.2 (e n).2.2, ae_all_iff.2 pos, p, zero]
      with v inf le pos p zero
    refine tendsto_nhds_of_eventually_eq ?_
    simp only [inf, Pi.inf_apply, inf_eq_right]
    by_cases m : v ∈ y.Ω S
    · obtain ⟨s, m, pure⟩ := m
      obtain ⟨u, m, h⟩ := Set.mem_iUnion₂.1 (cover m)
      exact ((tendsto_natCast_atTop_atTop.atTop_mul_const ((pos ⟨u, m⟩).2 (by simpa [pure.dist_code] using h))).eventually_ge_atTop _).mono
        fun n h => le_trans h (le n _)
    · simp [p m, zero]
  obtain ⟨n, h⟩ := (t.eventually_const_le (sub_lt_self _ hε)).exists
  refine ⟨U, n, fun w => le_trans ?_ ((Curve.Div.excess_kernel_le_mass_sub (E n) D w).trans (by linarith [(E n).mass_sup_add_inf D]))⟩
  simp only [E, Curve.Div.K_finsetSup, ← Curve.Div.K_tr, Curve.Div.tr_nsmul, c.N_tr l, one_mul, le_rfl]

end GaussianFoundations.Fibres
end
end

