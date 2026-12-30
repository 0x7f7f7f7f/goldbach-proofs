import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L016

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Sheaves/Construction/FormalImages.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf.Build
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

variable (L) in
abbrev Test := L.Div → AddSubgroup ((ℕ → L.M) → L.M)

def vanishing (V : L.Div) : AddSubgroup (Test L → (ℕ → L.M) → L.M) := ⨅ U ≤ V, .pi .univ fun t => t U

theorem mem_vanishing {V : L.Div} {x} : x ∈ vanishing V ↔ ∀ U ≤ V, ∀ t, x t ∈ t U := by
  simp only [vanishing, AddSubgroup.mem_iInf, AddSubgroup.mem_pi, Set.mem_univ, true_implies]

variable (L) in
abbrev All : Lin := ⟨vanishing (0 : L.Div), fun _ => True, trivial, fun _ => id, fun _ _ => id, fun _ _ => id⟩

def eval (t : Test L) (ω : ℕ → L.M) : (All L).M →+ L.M := .mk' (·.1 t ω) fun _ _ => rfl

def values (X : L.Sub ι) : (All L).Sub ι := ⟨⨅ (t) (ω), X.group.comap ((eval t ω).compLeft ι), trivial⟩

def order (V : L.Div) : (All L).Sub Unit := ⟨(vanishing V).comap ((AddSubgroup.subtype _).comp (Pi.evalAddMonoidHom _ ())), trivial⟩

theorem mem_values {X : L.Sub ι} {x} : x ∈ values X ↔ ∀ t ω, (fun i => eval t ω (x i)) ∈ X := by simp [values]; rfl
theorem mem_order {V : L.Div} {x} : x ∈ order V ↔ ∀ U ≤ V, ∀ t, (eval t · (x ())) ∈ t U := mem_vanishing

theorem eq_zero_iff {x : (All L).M} : x = 0 ↔ ∀ t ω, eval t ω x = 0 := by simp only [Subtype.ext_iff, funext_iff]; rfl

@[simp] theorem values_top : values (⊤ : L.Sub ι) = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_values]
@[simp] theorem values_bot : values (⊥ : L.Sub ι) = ⊥ := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_values, mem_bot, funext_iff, Pi.zero_apply]
  exact ⟨fun h _ => eq_zero_iff.2 fun _ _ => h .., fun h _ _ i => eq_zero_iff.1 (h i) ..⟩
@[simp] theorem values_inf (X Y : L.Sub ι) : values (X ⊓ Y) = values X ⊓ values Y := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_values, forall_and]
@[simp] theorem values_comap (f : Mat κ ι) (X : L.Sub ι) : values (X.comap f) = (values X).comap f := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_values, mem_comap, ← Mat.app_natural]
@[simp] theorem values_prod (X : L.Sub ι) (Y : L.Sub κ) : values (X.prod Y) = (values X).prod (values Y) := by simp [prod]
@[simp] theorem order_zero : order (0 : L.Div) = ⊤ := top_le_iff.1 fun x _ => (x ()).2
theorem order_anti {V V' : L.Div} (h : V ≤ V') : order V' ≤ order V := fun _ m => mem_order.2 fun U l => mem_order.1 m U (l.trans h)

def image (p : Pres L ι) : (All L).Sub ι := (values p.X ⊓ box fun k => order (p.V k)).map p.f

theorem image_map (p : Pres L ι) (f : Mat ι κ) : image (p.map f) = (image p).map f := (Lin.Sub.map_map ..).symm
theorem image_top : image (.of (⊤ : L.Sub ι) Bdl.top) = ⊤ := by simp [image]

theorem image_fibre (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : image (p.fibre g q) = image p ⊓ (image q).comap g := by
  simp only [image, ← map_fibre]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp; tauto

theorem factors {p q : Pres L ι} (h : image p ≤ image q) : p.Factors q := by
  classical
  have := Fintype.ofFinite p.κ
  obtain ⟨π, onto⟩ : ∃ π : (ℕ → L.M) → p.X, π.Surjective := by
    obtain ⟨e, i⟩ := Countable.exists_injective_nat p.κ
    exact ⟨_, (Function.invFun_surjective Subtype.val_injective).comp i.surjective_comp_right⟩
  let row : (p.κ → ℤ) →+ (ℕ → L.M) → L.M := .mk' (fun r ω => ∑ k, r k • (π ω).1 k) fun _ _ => by ext; simp [add_smul, Finset.sum_add_distrib]
  let t : Test L := fun U => (AddSubgroup.pi {k | ¬U ≤ p.V k} fun _ => ⊥).map row
  have v k : Pi.single t (fun ω => (π ω).1 k) ∈ vanishing (p.V k) := mem_vanishing.2 fun U l s => by
    obtain rfl | n := eq_or_ne s t
    · exact ⟨Pi.single k 1, fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj l) _, by ext; simp [row, Pi.single_apply]⟩
    · simp [n]
  let x k : (All L).M := ⟨_, mem_vanishing.2 fun U l => mem_vanishing.1 (v k) U (l.trans (p.nonneg k))⟩
  have ev s ω k : eval s ω (x k) = if s = t then (π ω).1 k else 0 := by simp [eval, x, Pi.single_apply, ite_apply]
  obtain ⟨y, hy, e⟩ := mem_map.1 <| h <| mem_map_of_mem (x := x) p.f <|
    mem_inf.2 ⟨mem_values.2 fun s ω => by by_cases n : s = t <;> simp [ev, n], mem_box.2 v⟩
  choose r zero hr using fun j => mem_order.1 (mem_box.1 hy.2 j) _ le_rfl t
  refine ⟨.ofEntries r, fun j z hz => ?_, fun z m => ?_⟩
  · rw [Mat.ofEntries_app]
    exact Finset.sum_eq_zero fun k _ => if l : q.V j ≤ p.V k then by simp [hz k (neg_le_neg l)] else by simp [show r j k = 0 from zero j k l]
  obtain ⟨ω, hω⟩ := onto ⟨z, m⟩
  have : (Mat.ofEntries r).app z = fun j => eval t ω (y j) := funext fun j => by simpa [row, hω] using congrFun (hr j) ω
  refine this ▸ ⟨mem_values.1 hy.1 t ω, funext fun i => ?_⟩
  rw [Mat.app_natural, e, ← Mat.app_natural]; simp [ev, hω]

variable (L) in
def presented : Class (All L) where
  Mem A := ∃ p, image p = A
  top := ⟨_, image_top⟩
  inf := fun ⟨p, e⟩ ⟨q, e'⟩ => ⟨p.fibre 1 q, by rw [image_fibre, e, e', comap_one]⟩
  map {_ _ _ _ f _} := fun ⟨p, e⟩ => ⟨p.map f, by rw [image_map, e]⟩
  comap {_ _ _ _ f _} := fun ⟨p, e⟩ => ⟨(Pres.of ⊤ Bdl.top).fibre f p, by rw [image_fibre, e, image_top, top_inf_eq]⟩

def formal (p : Pres L ι) : (presented L).lin.Sub ι := (presented L).toLin (image p) ⟨p, rfl⟩

theorem exists_formal (A : (presented L).lin.Sub ι) : ∃ p, formal p = A :=
  let ⟨p, e⟩ := (presented L).incl_mem A; ⟨p, (presented L).incl_eq_iff.1 e⟩

theorem formal_le {p q : Pres L ι} : formal p ≤ formal q ↔ image p ≤ image q := .rfl
@[simp] theorem incl_formal (p : Pres L ι) : (presented L).incl (formal p) = image p := rfl
theorem formal_top : formal (.of (⊤ : L.Sub ι) Bdl.top) = ⊤ := (presented L).incl_eq_iff.1 image_top
theorem formal_map (p : Pres L ι) (f : Mat ι κ) : formal (p.map f) = (formal p).map f := (presented L).incl_eq_iff.1 (image_map p f)
theorem formal_fibre (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : formal (p.fibre g q) = formal p ⊓ (formal q).comap g :=
  (presented L).incl_eq_iff.1 (image_fibre p g q)

structure PresentationReading (L : Lin) [World L] (L' : Lin) where
  val {ι : Type} [Finite ι] : Pres L ι → L'.Sub ι
  top {ι : Type} [Finite ι] : val (.of (⊤ : L.Sub ι) Bdl.top) = ⊤
  map {ι κ : Type} [Finite ι] [Finite κ] (p : Pres L ι) (f : Mat ι κ) : val (p.map f) = (val p).map f
  fibre {ι κ : Type} [Finite ι] [Finite κ] (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : val (p.fibre g q) = val p ⊓ (val q).comap g

theorem PresentationReading.inf {L' : Lin} (R : PresentationReading L L') (p q : Pres L ι) : R.val (p.fibre 1 q) = R.val p ⊓ R.val q := by rw [R.fibre, comap_one]

theorem PresentationReading.exists_hom {L' L'' : Lin} (R : PresentationReading L L') (S : PresentationReading L L'') (onto : ∀ {ι : Type} [Finite ι] (A : L'.Sub ι), ∃ p, R.val p = A)
    (h : ∀ {ι : Type} [Finite ι] (p q : Pres L ι), R.val p ≤ R.val q → S.val p ≤ S.val q) :
    ∃ φ : Hom L' L'', ∀ {ι : Type} [Finite ι] (p : Pres L ι), φ (R.val p) = S.val p := by
  obtain ⟨F, e⟩ : ∃ F : ∀ {ι : Type} [Finite ι], L'.Sub ι → L''.Sub ι, ∀ {ι : Type} [Finite ι] (p : Pres L ι), F (R.val p) = S.val p :=
    ⟨fun A => S.val (onto A).choose, fun p => (h _ _ (onto _).choose_spec.le).antisymm (h _ _ (onto _).choose_spec.ge)⟩
  refine ⟨.mk' F (fun A B => ?_) (fun f A => ?_) fun f A => ?_, e⟩ <;> obtain ⟨p, rfl⟩ := onto A
  · obtain ⟨q, rfl⟩ := onto B; rw [← R.inf, e, e, e, S.inf]
  · rw [← R.map, e, e, S.map]
  · rw [← top_inf_eq (comap f _), ← R.top, ← R.fibre, e, e, S.fibre, S.top, top_inf_eq]

theorem exists_sat : ∃ σ : Hom (presented L).lin L, ∀ {ι : Type} [Finite ι] (p : Pres L ι), σ (formal p) = p.X.map p.f :=
  PresentationReading.exists_hom ⟨formal, formal_top, formal_map, formal_fibre⟩
    ⟨fun p => p.X.map p.f, by simp, fun _ _ => (Lin.Sub.map_map ..).symm, fun _ _ _ => map_fibre ..⟩ exists_formal
    fun _ _ h => (factors h).map_le

def euler (A : (presented L).lin.Sub ι) : ℝ := (exists_formal A).choose.euler

theorem euler_formal (p : Pres L ι) : euler (formal p) = p.euler :=
  have e := (exists_formal (formal p)).choose_spec
  have h := factors (formal_le.1 e.le)
  have h' := factors (formal_le.1 e.ge)
  (h'.euler_le h.map_le).antisymm (h.euler_le h'.map_le)

theorem euler_exact (f : Mat ι κ) (A : (presented L).lin.Sub ι) : euler (A ⊓ ker f) + euler (A.map f) = euler A := by
  obtain ⟨p, rfl⟩ := exists_formal A
  have : formal p ⊓ ker f = formal ⟨p.κ, p.V, (p.map f).K, p.f, p.nonneg, (p.map f).bundle_presentation_subspace⟩ := (presented L).incl_eq_iff.1 <| by
    simp only [Hom.map_inf, incl_formal, image, Hom.map_comap, Lax.map_bot, Pres.K, values_inf, values_comap, values_bot]
    rw [← map_inf_comap, comap_comap, inf_right_comm]
  have k : p.X ⊓ ker (f.comp p.f) ⊓ ker p.f = p.X ⊓ ker p.f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp +contextual
  rw [this, ← formal_map]; simp only [euler_formal, Pres.euler, Pres.K, k]; ring

end GaussianFoundations.Sheaf.Build
end
end

-- Sheaves/Construction/Existence.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf.Build
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

def formalIdeal (V : L.Div) : (presented L).lin.Sub Unit := formal (.of ⊤ Bdl.top fun _ => V ⊔ 0)

@[simp] theorem incl_formalIdeal (V : L.Div) : (presented L).incl (formalIdeal V) = order (V ⊔ 0) := by simp [formalIdeal, image]

theorem euler_of (X : L.Sub ι) (b V n) : euler (formal (.of X b V n)) = -deg (fun i => -V i) X := by simp [euler_formal, Pres.euler, Pres.K, deg_bot]

theorem formal_of {X : L.Sub ι} {V : ι → L.Div} (b n) : (formal (.of X b) ⊓ box fun i => formalIdeal (V i)) = formal (.of X b V n) :=
  (presented L).incl_eq_iff.1 (by simp [image, n])

theorem euler_ideal_inf (V V' : L.Div) : euler (formalIdeal (V ⊔ V')) = euler (formalIdeal V ⊓ formalIdeal V') := by
  let p : Pres L Unit := (Pres.of ⊤ Bdl.top fun _ => V ⊔ 0).fibre (1 : Mat Unit Unit) (.of ⊤ Bdl.top fun _ => V' ⊔ 0)
  have e : formalIdeal V ⊓ formalIdeal V' = formal p := by rw [formal_fibre, comap_one]; rfl
  have x : p.X = ker (.fst - .snd) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [p, sub_eq_zero]; exact eq_comm
  have k : p.K = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp +contextual [p, funext_iff, sub_eq_zero]; grind
  have d : (fun k => -p.V k) = Sum.elim (fun _ => -(V ⊔ 0)) fun _ => -(V' ⊔ 0) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have v := Degrees.vol_add (fun _ => 0) (-(V ⊔ V' ⊔ 0)) (⊤ : L.Sub Unit)
  rw [e, euler_formal p, Pres.euler, k, deg_bot, x, d, deg, Degrees.vol_diagonal, Neutral.ht_eq (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), formalIdeal, euler_of, deg,
    ← neg_sup, ← sup_sup_distrib_right]
  simp_all [Degrees.vol_zero, Degrees.ht_top]

theorem nonempty_core (L : Lin) [World L] : Nonempty (Core L) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_sat (L := L)
  have anti {ι : Type} [Finite ι] {A B : (presented L).lin.Sub ι} (l : A ≤ B) (s : σ B ≤ σ A) : euler B ≤ euler A := by
    obtain ⟨p, rfl⟩ := exists_formal A
    obtain ⟨q, rfl⟩ := exists_formal B
    simp only [hσ, euler_formal] at s ⊢; exact (factors l).euler_le s
  obtain ⟨N, hN⟩ := exists_null (fun A => toLex (rk (σ A), -euler A))
    (fun f A => by rw [← toLex_add, Prod.mk_add_mk, ← neg_add, euler_exact]; simp [rk_exact])
    fun l => Prod.Lex.toLex_le_toLex'.2 ⟨rk_mono (σ.mono l), fun e => neg_le_neg (anti l (eq_of_le_of_rk_le (σ.mono l) e.ge).ge)⟩
  obtain ⟨Q, π, onto, hπ⟩ := N.exists_quotient
  have le {ι : Type} [Finite ι] (A B : (presented L).lin.Sub ι) : π A ≤ π B ↔ σ A ≤ σ B ∧ euler (A ⊓ B) = euler A := by
    rw [hπ, hN, toLex_inj, Prod.mk.injEq, neg_inj, ← excess_eq_zero₂, excess_eq_rank_sub_rank_inf₂, sub_eq_zero, Hom.map_inf, eq_comm]
  obtain ⟨s, hs⟩ := π.exists_hom onto σ fun A B h => ((le A B).1 h).1
  obtain ⟨H, hH⟩ : ∃ H : ∀ {ι : Type} [Finite ι], Q.Sub ι → ℝ, ∀ {ι : Type} [Finite ι] (A : (presented L).lin.Sub ι), H (π A) = euler A :=
    ⟨fun F => euler (onto F).choose, fun A => by
      have e := (onto (π A)).choose_spec
      dsimp only; rw [← ((le ..).1 e.le).2, inf_comm, ((le ..).1 e.ge).2]⟩
  have twist {ι : Type} [Finite ι] {X : L.Sub ι} {V : ι → L.Div} (b n) :
      (π (formal (.of X b)) ⊓ box fun i => π (formalIdeal (V i))) = π (formal (.of X b V n)) := by rw [← formal_of b n]; simp
  exact ⟨{
    lin := Q
    sat := s
    sheaf X := if b : Bdl X then π (formal (.of X b)) else ⊥
    height := H
    ideal V := π (formalIdeal V)
    isBundle_sat F := by obtain ⟨A, rfl⟩ := onto F; obtain ⟨p, rfl⟩ := exists_formal A; rw [hs, hσ]; exact Bdl.map p.bdl
    sat_sheaf b := by simp [b, hs, hσ]
    le_sheaf {_ _ F X} b l := by
      obtain ⟨A, rfl⟩ := onto F; obtain ⟨p, rfl⟩ := exists_formal A
      rw [hs, hσ, map_le_iff, ← inf_eq_left] at l
      simp only [b, dite_true]
      refine π.mono (formal_le.2 (map_le_iff.2 (inf_le_left.trans ?_)))
      simpa [image] using congrArg values l
    sheaf_of_not_isBundle b := by simp [b]
    height_exact f F := by
      obtain ⟨A, rfl⟩ := onto F
      rw [show π A ⊓ ker f = π (A ⊓ ker f) by simp, ← π.map_map, hH, hH, hH, euler_exact]
    height_lt {_ _ F G} l e := by
      obtain ⟨A, rfl⟩ := onto F; obtain ⟨B, rfl⟩ := onto G
      rw [hs, hs] at e; rw [hH, hH, ← ((le A B).1 l.le).2, inf_comm]
      exact (anti inf_le_left (by simpa)).lt_of_ne fun h => l.not_ge ((le B A).2 ⟨e, h.symm⟩)
    sat_ideal V := by simp [formalIdeal, hs, hσ]
    ideal_zero := by rw [show formalIdeal (0 : L.Div) = ⊤ from (presented L).incl_eq_iff.1 (by simp), π.map_top]
    ideal_sup V V' := by
      have a {V V' : L.Div} (l : V ≤ V') : formalIdeal V' ≤ formalIdeal V :=
        (presented L).incl_le_iff.1 (by simpa only [incl_formalIdeal] using order_anti (sup_le_sup_right l 0))
      have l := le_inf (a (le_sup_left : V ≤ V ⊔ V')) (a le_sup_right)
      rw [← π.map_inf]
      exact (π.mono l).antisymm ((le ..).2 ⟨by simp [formalIdeal, hσ], by rw [inf_eq_right.2 l, euler_ideal_inf]⟩)
    height_sheaf_inf_box n b := by simp only [b, dite_true]; rw [twist b n, hH, euler_of]
    exists_image F := by
      obtain ⟨A, rfl⟩ := onto F; obtain ⟨p, rfl⟩ := exists_formal A
      refine ⟨p.κ, p.finite, p.V, p.X, p.f, p.nonneg, p.bdl, ?_⟩
      simp only [p.bdl, dite_true]; rw [twist p.bdl p.nonneg, ← π.map_map]
      exact congrArg _ ((presented L).incl_eq_iff.1 (by simp [image])) }⟩

end GaussianFoundations.Sheaf.Build
end
end

-- Sheaves/Construction/Embeddings.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub Build
variable {L L' : Lin} [World L] [World L'] [Core L] [Core L'] {ι κ : Type} [Finite ι] [Finite κ]

theorem Pres.val_fibre (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : (p.fibre g q).val = p.val ⊓ q.val.comap g := by
  simp only [val, ← Build.map_fibre]
  rw [sheaf_inf (Bdl.prod p.bdl q.bdl) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_ker, sheaf_prod p.bdl q.bdl, ideals_elim, prod_inf, inf_right_comm]

variable (L) in
def Build.reading : PresentationReading L (Core.lin L) := ⟨fun p => p.val, by simp [Pres.val], fun p => p.val_map, fun p => p.val_fibre⟩

theorem exists_transport (φ : Hom L L') (δ : L.Div →+ L'.Div) (c : ℝ) (pos : ∀ V, δ (V ⊔ 0) = δ V ⊔ 0)
    (b : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → Bdl (φ X))
    (d : ∀ {ι : Type} [Finite ι] (D) {X : L.Sub ι}, Bdl X → deg (fun i => δ (D i)) (φ X) = c * deg D X) :
    ∃ ψ : Hom (Core.lin L) (Core.lin L'), (∀ V, ψ (ideal V) = ideal (δ V)) ∧ ∀ {ι : Type} [Finite ι],
      (∀ X : L.Sub ι, Bdl X → ψ (sheaf X) = sheaf (φ X)) ∧ ∀ F : L.Sheaf ι, sat (ψ F) = φ (sat F) ∧ height (ψ F) = c * height F := by
  have n V (h : 0 ≤ V) : 0 ≤ δ V := by simpa [h] using pos V
  let T {ι : Type} (p : Pres L ι) : Pres L' ι := ⟨p.κ, δ ∘ p.V, φ p.X, p.f, fun k => n _ (p.nonneg k), b p.bdl⟩
  have s {ι : Type} [Finite ι] (p : Pres L ι) : sat (T p).val = φ (sat p.val) := by rw [Pres.sat_val]; simp [T]
  have h {ι : Type} [Finite ι] (p : Pres L ι) : height (T p).val = c * height p.val := by
    rw [Pres.height_val, p.height_val, mul_sub, ← d _ p.bdl, ← d _ p.bundle_presentation_subspace]; simp [T, Pres.K]
  let S : PresentationReading L (Core.lin L') := ⟨fun p => (T p).val, by simp [T, Pres.val, Function.comp_def], fun p => (T p).val_map, fun p g q => by
    rw [← Pres.val_fibre]; simp [T, Pres.val, Sum.comp_elim]⟩
  obtain ⟨ψ, e⟩ := (reading L).exists_hom S exists_pres fun p q l => by
    have e : (p.fibre 1 q).val = p.val := ((reading L).inf p q).trans (inf_eq_left.2 l)
    have e' : (T (p.fibre 1 q)).val = (T p).val ⊓ (T q).val := S.inf p q
    exact inf_eq_left.1 (eq_of_le (F := (T p).val ⊓ (T q).val) (G := (T p).val) inf_le_left (by rw [← e', s, s, e]) (by rw [← e', h, h, e]))
  replace e {ι : Type} [Finite ι] (p : Pres L ι) : ψ p.val = (T p).val := e p
  refine ⟨ψ, fun V => ?_, ⟨fun X b => by simpa [T, Pres.val, Function.comp_def] using e (.of X b), fun F => ?_⟩⟩
  · simpa [T, Pres.val, Function.comp_def, pos, ideal_sup] using e (.of (⊤ : L.Sub Unit) Bdl.top fun _ => V ⊔ 0)
  · obtain ⟨p, rfl⟩ := exists_pres F
    rw [e]; exact ⟨s p, h p⟩

variable (L) in
theorem Build.nonempty_moves : Nonempty (Moves L) := by
  choose ψ i h using fun g => exists_transport (perm (L := L) g).toHom (.id _) 1 (fun _ => rfl) (Invariant.bdl_perm g)
    fun D _ b => by simp [deg, Invariant.vol_perm, Invariant.ht_perm, b]
  refine ⟨⟨ψ, fun g X => ?_, i⟩⟩
  by_cases b : Bdl X
  · exact (h g).1 X b
  · simp [sheaf_of_not_isBundle, b]

end GaussianFoundations.Sheaf
end
end

-- Sheaves/Main.lean
section
namespace GaussianFoundations

noncomputable instance (priority := 50) World.sheaves (L : Lin) [World L] : Sheaves L :=
  let _ := (Sheaf.Build.nonempty_core L).some
  let _ := (Sheaf.Build.nonempty_moves L).some
  Classical.choice ⟨Sheaf.Build.sheaves L⟩

end GaussianFoundations
end

-- CodesAndCurves/Length.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Lin.Sub
variable {L : Lin} [World L] {ι α β : Type} [Finite ι] {V V' : L.Div} {X Y B : L.Sub ι} {s t : ℝ}

instance : IsOrderedModule ℝ L.Div where
  smul_le_smul_of_nonneg_left _ h _ _ l := Lin.Div.le_def.2 fun x => mul_le_mul_of_nonneg_left (Lin.Div.le_def.1 l x) h
  smul_le_smul_of_nonneg_right _ h _ _ l := Lin.Div.le_def.2 fun x => mul_le_mul_of_nonneg_right l (Lin.Div.le_def.1 h x)

def lenDist (V : L.Div) (X Y : L.Sub ι) : ℝ := ddeg V * distAt V X Y

def loss (V : L.Div) (X Y : L.Sub ι) : ℝ := ddeg V * dist X Y - lenDist V X Y

structure Separate (V : α → L.Div) : Prop where
  nonneg (i) : 0 ≤ V i
  inf : Pairwise fun i j => ddeg (V i ⊓ V j) = 0

theorem smul_inf (p : 0 ≤ t) (V V' : L.Div) : t • V ⊓ t • V' = t • (V ⊓ V') := by ext; simp [mul_min_of_nonneg _ _ p]

theorem smul_inf_le (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 0 ≤ V) (h' : 0 ≤ V') : s • V ⊓ t • V' ≤ (s + t) • (V ⊓ V') := by
  rw [← smul_inf (add_nonneg hs ht)]
  exact inf_le_inf (smul_le_smul_of_nonneg_right (by simpa) h) (smul_le_smul_of_nonneg_right (by simpa) h')

theorem smul_inf_smul (hs : 0 ≤ s) (ht : 0 ≤ t) (h : V ⊓ V' = 0) : s • V ⊓ t • V' = 0 :=
  have ⟨a, b⟩ := le_inf_iff.1 h.ge
  ((smul_inf_le hs ht a b).trans (by simp [h])).antisymm (le_inf (smul_nonneg hs a) (smul_nonneg ht b))

theorem sum_inf_sum {s : Finset α} {t : Finset β} {V : α → L.Div} {V' : β → L.Div} (h : ∀ i, 0 ≤ V i) (h' : ∀ j, 0 ≤ V' j)
    (d : ∀ i ∈ s, ∀ j ∈ t, V i ⊓ V' j = 0) : (∑ i ∈ s, V i) ⊓ ∑ j ∈ t, V' j = 0 :=
  Reduction.inf_sum_eq_zero (Finset.sum_nonneg fun i _ => h i) fun j hj => (inf_comm ..).trans <|
    Reduction.inf_sum_eq_zero (h' j) fun i hi => (inf_comm ..).trans (d i hi j hj)

theorem distAt_congr (p : 0 ≤ V) (l : V ≤ V') (e : ddeg V = ddeg V') (X Y : L.Sub ι) : distAt V X Y = distAt V' X Y := by
  have := lenAt_sub_le (.fst + .snd) (X.prod Y) p l
  rw [distAt, e, (lenAt_mono _ _ l).antisymm (by simpa [e] using this), distAt]

theorem lenDist_eq (h : 0 ≤ V) (X Y : L.Sub ι) : lenDist V X Y = ddeg V * dist (red V X) (red V Y) := by
  obtain e | e := (divisor_degree_nonneg h).eq_or_lt
  · simp [lenDist, ← e]
  · rw [lenDist, distAt_eq ⟨h, e⟩]

theorem lenDist_comm (h : 0 ≤ V) (X Y : L.Sub ι) : lenDist V X Y = lenDist V Y X := by simp only [lenDist_eq h, dist_comm]
theorem lenDist_nonneg (h : 0 ≤ V) (X Y : L.Sub ι) : 0 ≤ lenDist V X Y := lenDist_eq h X Y ▸ mul_nonneg (divisor_degree_nonneg h) dist_nonneg
theorem lenDist_le (h : 0 ≤ V) (X Y : L.Sub ι) : lenDist V X Y ≤ ddeg V * dist X Y := mul_distAt_le X Y h

theorem lenDist_triangle (h : 0 ≤ V) (X Y B : L.Sub ι) : lenDist V X B ≤ lenDist V X Y + lenDist V Y B := by
  simp only [lenDist_eq h, ← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle ..) (divisor_degree_nonneg h)

theorem lenDist_le_add (h : 0 ≤ V) (X Y B : L.Sub ι) : lenDist V X B ≤ lenDist V X Y + ddeg V * dist Y B := by
  linarith [lenDist_triangle h X Y B, lenDist_le h Y B]

theorem distAt_pi_perm [Fintype α] (h : PosDiv V) (g : α → Equiv.Perm Site) (X Y : α → L.Sub ι) :
    distAt V (pi fun a => perm (g a) (X a)) (pi fun a => perm (g a) (Y a)) = ∑ a, distAt V (X a) (Y a) := by simp [distAt_pi h]

theorem loss_nonneg (h : 0 ≤ V) (X Y : L.Sub ι) : 0 ≤ loss V X Y := sub_nonneg.2 (lenDist_le h X Y)

theorem loss_le (h : 0 ≤ V) (hX : Bdl X) (hY : Bdl Y) : loss V X Y ≤ 2 * (ht X + ht Y) := by
  unfold loss lenDist; linarith [distAt_liouville h hX hY]

theorem abs_dist_sub_le_loss (h : 0 ≤ V) (B Y X : L.Sub ι) :
    ddeg V * |dist B X - dist Y X| ≤ lenDist V B Y + loss V B X + loss V Y X := by
  have := lenDist_triangle h B Y X
  have := lenDist_triangle h Y B X
  have := lenDist_comm h B Y
  have := lenDist_le h B X
  have := lenDist_le h Y X
  unfold loss
  rcases abs_choice (dist B X - dist Y X) with e | e <;> rw [e] <;> linarith

namespace Separate
variable {V V' : α → L.Div}

theorem comp (h : Separate V) {f : β → α} (inj : f.Injective) : Separate fun j => V (f j) := ⟨fun _ => h.nonneg _, h.inf.comp_of_injective inj⟩

theorem mono (h : Separate V) (p : ∀ i, 0 ≤ V' i) (l : ∀ i, V' i ≤ V i) : Separate V' :=
  ⟨p, fun i j e => ((divisor_degree_mono (inf_le_inf (l i) (l j))).trans (h.inf e).le).antisymm (divisor_degree_nonneg (le_inf (p i) (p j)))⟩

theorem smul (h : Separate V) {t : α → ℝ} (p : ∀ i, 0 ≤ t i) : Separate fun i => t i • V i :=
  have q i := smul_nonneg (p i) (h.nonneg i)
  ⟨q, fun i j e => ((divisor_degree_mono (smul_inf_le (p i) (p j) (h.nonneg i) (h.nonneg j))).trans (by simp [h.inf e])).antisymm
    (divisor_degree_nonneg (le_inf (q i) (q j)))⟩

theorem exists_le [Finite α] (h : Separate V) :
    ∃ V' : α → L.Div, Pairwise (fun i j => V' i ⊓ V' j = 0) ∧ ∀ i, 0 ≤ V' i ∧ V' i ≤ V i ∧ ddeg (V' i) = ddeg (V i) := by
  have := Fintype.ofFinite {p : α × α // p.1 ≠ p.2}
  let U (p : {p : α × α // p.1 ≠ p.2}) := V p.1.1 ⊓ V p.1.2
  have u p (_ : p ∈ Finset.univ) : 0 ≤ U p := le_inf (h.nonneg _) (h.nonneg _)
  have null : ddeg (∑ p, U p) = 0 := (map_sum ..).trans (Finset.sum_eq_zero fun p _ => h.inf p.2)
  have l i : (V i - ∑ p, U p) ⊔ 0 ≤ V i := sup_le (sub_le_self _ (Finset.sum_nonneg u)) (h.nonneg i)
  refine ⟨fun i => (V i - ∑ p, U p) ⊔ 0, fun i j e => ?_, fun i => ⟨le_sup_right, l i, (divisor_degree_mono (l i)).antisymm ?_⟩⟩
  · have : V i ⊓ V j ≤ _ := Finset.single_le_sum u (Finset.mem_univ ⟨(i, j), e⟩)
    generalize ∑ p, U p = N at this
    ext x; have := Lin.Div.le_def.1 this x
    simp at this ⊢; grind
  · exact le_trans (by rw [map_sub, null, sub_zero]) (divisor_degree_mono le_sup_left)

theorem exists_disjoint [Finite α] (h : Separate V) : ∃ V' : α → L.Div, Pairwise (fun i j => V' i ⊓ V' j = 0) ∧
    ∀ i, 0 ≤ V' i ∧ ddeg (V' i) = ddeg (V i) ∧ ∀ t ≥ (0 : ℝ), ∀ X Y : L.Sub ι, distAt (t • V' i) X Y = distAt (t • V i) X Y :=
  h.exists_le.imp fun _ h => ⟨h.1, fun i => have ⟨p, l, e⟩ := h.2 i
    ⟨p, e, fun _ t => distAt_congr (smul_nonneg t p) (smul_le_smul_of_nonneg_left l t) (by simp [e])⟩⟩

theorem sum_loss_le (h : Separate V) (hX : Bdl X) (hY : Bdl Y) (s : Finset α) : ∑ i ∈ s, loss (V i) X Y ≤ 2 * (ht X + ht Y) := by
  obtain ⟨V', d, H⟩ := (h.comp (Subtype.val_injective (p := (· ∈ s)))).exists_le
  have := sum_distAt_liouville (s := .univ) (fun i _ => (H i).1) (d.set_pairwise _) hX hY
  simp only [distAt_congr (H _).1 (H _).2.1 (H _).2.2, (H _).2.2, mul_sub] at this
  rwa [← Finset.sum_coe_sort, mul_add]

theorem summable (h : Separate V) (hX : Bdl X) (hY : Bdl Y) : Summable fun i => loss (V i) X Y :=
  summable_of_sum_le (fun i => loss_nonneg (h.nonneg i) X Y) (h.sum_loss_le hX hY)

end Separate
end GaussianFoundations.Probe
end
end

-- CodesAndCurves/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Set
variable {Z : Flow} {L : Lin} [World L]

namespace Probe

structure Window (L : Lin) [World L] (K : Set Z) where
  part : Set Z → L.Div
  nonneg (S) : 0 ≤ part S
  union {S T} : Disjoint S T → part (S ∪ T) = part S + part T
  inf {S T} : Disjoint S T → part S ⊓ part T = 0
  compl : part Kᶜ = 0
  divisorDegree_part_univ : ddeg (part univ) = 1

def Window.Crosses {K : Set Z} (J : Window L K) (t : ℝ) (X : L.Sub Unit) (Y : Z → L.Sub Unit) (ε : ℝ) : Prop :=
  ∀ (q : Z → Z) (s : Finset Z) (r : ℝ), (∀ σ ∈ K, dist (Y σ) (Y (q σ)) ≤ r) →
    ∑ τ ∈ s, lenDist (t • J.part (q ⁻¹' {τ})) X (Y τ) ≤ t * (ε + r * ddeg (J.part (q ⁻¹' s)))

structure Shape (Z : Flow) where
  sites : Set Site
  countable : sites.Countable
  rank : ℝ
  gap : Z → ℝ
  tendsto_gap : Tendsto gap (𝓝 1) (𝓝 0)

structure Shape.Fits (b : Shape Z) (C : ℝ) (A : Z → L.Sub Unit) : Prop where
  on (z) : On b.sites (A z)
  rk_eq (z) : rk (A z) = b.rank
  dist_eq (z z') : dist (A z) (A z') = b.gap (z / z')
  bdl (z) : Bdl (A z)
  ht_le (z) : ht (A z) ≤ C * Z.exp z

structure Bounds (Z : Flow) extends Shape Z where
  height : ℝ
  offsets : Set Z
  isCompact : IsCompact offsets
  depth : ℝ → ℝ
  depth_pos {ε} : 0 < ε → 0 < depth ε

def Bounds.Lipschitz (b : Bounds Z) : Prop := ∃ C > 0, ∀ ε, b.depth ε = ε / C

end Probe
open Probe

structure Probe (b : Bounds Z) (A : Z → L.Sub Unit) extends Window L b.offsets where
  Y : Z → L.Sub Unit
  fits : b.Fits 0 Y
  crosses {ε} : 0 < ε → ∀ z, toWindow.Crosses (b.depth ε * Z.exp z) (A z) (fun σ => Y (z * σ)) ε

namespace Probe

structure Rich (b : Bounds Z) (P : Class L) (A : Z → L.Sub Unit) : Prop extends b.Fits b.height A where
  probes : ∃ p : ℝ → Probe b A, (∀ i z, P ((p i).Y z)) ∧ Separate fun i => (p i).part univ

def Congruences (S : Set Site) (A : Z → L.Sub Unit) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, ∃ (V : Fin n → L.Div) (Y : Fin n → Z → L.Sub Unit), Pairwise (fun i j => V i ⊓ V j = 0) ∧
    ∀ i, 0 ≤ V i ∧ c ≤ ddeg (V i) ∧
      ∀ z, Neutral (Y i z) ∧ On S (Y i z) ∧ rk (Y i z) = rk (A z) ∧ distAt (Z.exp z • V i) (A z) (Y i z) ≤ ε

end Probe
end GaussianFoundations
end
end

-- CodesAndCurves/CellsAndCentres.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set
variable {Z : Flow} {L : Lin} [World L] {K S T : Set Z}

namespace Shape.Fits
variable {b : Shape Z} {C : ℝ} {A : Z → L.Sub Unit}

theorem uniformContinuous (h : b.Fits C A) : UniformContinuous A := by
  refine Metric.uniformContinuous_iff.2 fun ε e => ?_
  obtain ⟨δ, d, H⟩ := Metric.eventually_nhds_iff.1 (b.tendsto_gap.eventually_lt_const e)
  exact ⟨δ, d, fun z z' l => h.dist_eq z z' ▸ H (by rwa [← div_self' z', dist_div_right])⟩

theorem continuous (h : b.Fits C A) : Continuous A := h.uniformContinuous.continuous

theorem neutral (h : b.Fits 0 A) (z) : Neutral (A z) := neutral_iff_le.2 ⟨h.bdl z, by simpa using h.ht_le z⟩

theorem dist_mul (h : b.Fits C A) (z z' u) : dist (A (z * u)) (A (z' * u)) = dist (A z) (A z') := by simp [h.dist_eq]

theorem injective (h : b.Fits C A) {L' : Lin} [World L'] {A' : Z → L'.Sub Unit} (h' : b.Fits C A') (inj : A.Injective) : A'.Injective :=
  fun z z' e => inj (by rwa [← dist_eq_zero, h.dist_eq, ← h'.dist_eq, dist_eq_zero])

theorem translate (h : b.Fits C A) (u : Z) : b.Fits (C * Z.exp u) fun z => A (z * u) :=
  ⟨fun _ => h.on _, fun _ => h.rk_eq _, by simp [h.dist_eq], fun _ => h.bdl _, fun z => (h.ht_le _).trans_eq (by simp; ring)⟩

theorem translate₀ (h : b.Fits 0 A) (u : Z) : b.Fits 0 fun z => A (z * u) := by simpa using h.translate u

theorem eventually_dist_le (h : b.Fits C A) (s : Z) {ε : ℝ} (e : 0 < ε) : ∀ᶠ σ in 𝓝 s, ∀ z, dist (A (z * σ)) (A (z * s)) ≤ ε := by
  obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 h.uniformContinuous ε e
  exact Metric.eventually_nhds_iff.2 ⟨δ, d, fun σ l z => (H (by rwa [dist_mul_left])).le⟩

end Shape.Fits

theorem exists_cells (h : IsCompact K) {r : ℝ} (hr : 0 < r) : ∃ (q : Z → Z) (s : Finset Z), ∀ σ ∈ K, q σ ∈ s ∧ q σ ∈ K ∧ dist σ (q σ) < r := by
  obtain ⟨s, sub, fin, cov⟩ := h.finite_cover_balls hr
  have : ∀ σ ∈ K, ∃ τ ∈ s, dist σ τ < r := fun σ h => by simpa using cov h
  choose! q hq using this
  exact ⟨q, fin.toFinset, fun σ h => ⟨by simpa using (hq σ h).1, sub (hq σ h).1, (hq σ h).2⟩⟩

namespace Window
variable (J : Window L K)

@[simp] theorem empty : J.part ∅ = 0 := by simpa using J.inf (S := ∅) (T := ∅) (by simp)

theorem mono (h : S ⊆ T) : J.part S ≤ J.part T := by
  rw [← union_sdiff_cancel h, J.union disjoint_sdiff_right]; exact le_add_of_nonneg_right (J.nonneg _)

theorem eq_zero (h : Disjoint S K) : J.part S = 0 := (J.compl ▸ J.mono h.subset_compl_right).antisymm (J.nonneg S)

theorem eq_univ (h : K ⊆ S) : J.part S = J.part univ := by
  rw [← union_compl_self S, J.union disjoint_compl_right, J.eq_zero (disjoint_compl_left_iff_subset.2 h), add_zero]

theorem sum_cells (q : Z → Z) (s : Finset Z) : ∑ τ ∈ s, J.part (q ⁻¹' {τ}) = J.part (q ⁻¹' s) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, ih, Finset.coe_cons, insert_eq, preimage_union, J.union (.preimage q (by simpa))]

def Centre (s : Z) : Prop := ∀ U ∈ 𝓝 s, 0 < ddeg (J.part U)

theorem exists_centre_mem (h : IsCompact S) (p : 0 < ddeg (J.part S)) : ∃ s ∈ S, J.Centre s := by
  by_contra! n
  refine p.not_ge (h.induction_on (p := fun S => ddeg (J.part S) ≤ 0) (by simp) (fun S T l => (divisor_degree_mono (J.mono l)).trans)
    (fun S T a b => ?_) fun s hs => ?_)
  · rw [← union_sdiff_self, J.union disjoint_sdiff_right, map_add]
    linarith [divisor_degree_mono (J.mono (sdiff_subset : T \ S ⊆ T))]
  · obtain ⟨U, hU, e⟩ : ∃ U ∈ 𝓝 s, ddeg (J.part U) ≤ 0 := by simpa [Centre] using n s hs
    exact ⟨U, nhdsWithin_le_nhds hU, e⟩

theorem exists_centre (h : IsCompact K) : ∃ s ∈ K, J.Centre s := J.exists_centre_mem h (by simp [J.eq_univ le_rfl, J.divisorDegree_part_univ])

variable {J} {t ε r : ℝ} {X : L.Sub Unit} {Y : Z → L.Sub Unit}

theorem Crosses.cell (h : J.Crosses t X Y ε) {s : Z} (hs : s ∈ S) (l : ∀ σ ∈ S, dist (Y σ) (Y s) ≤ r) :
    lenDist (t • J.part S) X (Y s) ≤ t * (ε + r * ddeg (J.part S)) := by
  classical
  have := h (fun σ => if σ ∈ S then s else σ) {s} r fun σ _ => by split; exacts [l _ ‹_›, by simpa using l s hs]
  rwa [Finset.sum_singleton, Finset.coe_singleton, show _ ⁻¹' {s} = S by ext; grind] at this

theorem Crosses.mono (h : J.Crosses t X Y ε) (p : 0 ≤ t) (l : ε ≤ r) : J.Crosses t X Y r :=
  fun q s r' e => (h q s r' e).trans (by gcongr)

end Window

theorem exists_congruent {b : Bounds Z} {A : Z → L.Sub Unit} (p : Probe b A) {s : Z} (hs : p.Centre s) {ε : ℝ} (e : 0 < ε) :
    ∃ t > (0 : ℝ), ∃ U, PosDiv (t • p.part U) ∧ ∀ z, distAt (Z.exp z • t • p.part U) (A z) (p.Y (z * s)) ≤ ε := by
  let U := {σ | ∀ z, dist (p.Y (z * σ)) (p.Y (z * s)) ≤ ε / 2}
  have m : 0 < ddeg (p.part U) := hs _ (p.fits.eventually_dist_le s (half_pos e))
  have η : 0 < ε / 2 * ddeg (p.part U) := by positivity
  have d := (PosDiv.mk (p.nonneg U) m).smul (b.depth_pos η)
  refine ⟨_, b.depth_pos η, U, d, fun z => le_of_mul_le_mul_left ?_ (d.smul (Z.exp_pos z)).pos⟩
  rw [smul_smul, mul_comm (Z.exp z)]
  refine ((p.crosses η z).cell (S := U) (s := s) (by simp [U, (half_pos e).le]) fun σ h => h z).trans_eq ?_
  simp only [map_smul, smul_eq_mul]; ring

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/RichnessLimit.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set
variable {Z : Flow} {ι α : Type} [Finite ι] {K : Set Z} {L' : Lin} [World L']

section
variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} [∀ n, World (L n)] {c C : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 L c L') {A Y : ∀ n, Z → (L n).Sub Unit}
  {A' : Z → L'.Sub Unit} {C' : ℝ}

theorem Shape.exists_limit {b : Shape Z} (h : ∀ n, b.Fits (C n * c n) (A n)) (t : Tendsto C 𝒰 (𝓝 C')) :
    ∃ A' : Z → L'.Sub Unit, (∀ z, Λ.To (A · z) (A' z)) ∧ b.Fits C' A' := by
  have l z n : ht (A n z) / c n ≤ C n * Z.exp z := (div_le_iff₀ (Λ.pos n)).2 (((h n).ht_le z).trans_eq (by ring))
  choose A' H using fun z => Λ.exists_lim (X := (A · z)) (.of_ht_le <|
    ((t.mul_const (Z.exp z)).eventually_le_const (lt_add_one _)).mono fun n e => ⟨(h n).bdl z, (l z n).trans e⟩)
  have B z := (H z).ht_le_of_tendsto (.of_forall fun n => ⟨(h n).bdl z, l z n⟩) (t.mul_const _)
  refine ⟨A', H, fun z => (on_iff b.countable).2 fun g hg => ?_, fun z => ?_, fun z z' => ?_, fun z => (B z).1, fun z => (B z).2⟩
  · exact ((Λ.to_perm g (H z)).congr (.of_forall fun n => On.fixed ((h n).on z) hg)).unique (H z)
  · exact tendsto_nhds_unique (H z).tendsto_rk (by simp [(h _).rk_eq])
  · exact tendsto_nhds_unique ((H z).tendsto_dist (H z')) (by simp [(h _).dist_eq])

theorem Shape.fits_limit {b : Shape Z} (h : ∀ n, b.Fits (C' * c n) (A n)) (H : ∀ z, Λ.To (A · z) (A' z)) : b.Fits C' A' := by
  obtain ⟨B, hB, f⟩ := b.exists_limit Λ h tendsto_const_nhds
  rwa [funext fun z => (H z).unique (hB z)]

theorem tendsto_lenDist {X Y : ∀ n, (L n).Sub ι} {X' Y'} (hX : Λ.To X X') (hY : Λ.To Y Y') {V : L'.Div} (p : 0 ≤ V) :
    Tendsto (fun n => lenDist (Λ.term n V) (X n) (Y n) / c n) 𝒰 (𝓝 (lenDist V X' Y')) := by
  by_cases e : ddeg V = 0
  · have p := Λ.div_nonneg_iff.1 p
    rw [lenDist, e, zero_mul]
    refine squeeze_zero (fun n => div_nonneg (lenDist_nonneg (p n) ..) (Λ.pos n).le)
      (fun n => div_le_div_of_nonneg_right (lenDist_le (p n) ..) (Λ.pos n).le) ?_
    simpa [e, mul_div_right_comm] using (Λ.tendsto_divisorDegree V).mul (hX.tendsto_dist hY)
  · simpa [lenDist, mul_div_right_comm] using (Λ.tendsto_divisorDegree V).mul (hX.tendsto_distAt hY e)

theorem Window.exists_limit (J : ∀ n, Window (L n) K) : ∃ J' : Window L' K, ∀ n S, Λ.term n (J'.part S) = c n • (J n).part S := by
  have p n S : 0 ≤ c n • (J n).part S := smul_nonneg (Λ.pos n).le ((J n).nonneg S)
  choose V h using fun S => Λ.exists_div (fun n => c n • (J n).part S) (C := 1) (.of_forall fun n => by
    rw [abs_of_nonneg (p n S)]; simpa [(Λ.pos n).ne', (J n).divisorDegree_part_univ] using divisor_degree_mono ((J n).mono (subset_univ S)))
  exact ⟨⟨V, fun S => Λ.div_nonneg_iff.2 fun n => h S n ▸ p n S, fun d => Λ.div_ext fun n => by simp [h, (J n).union d],
    fun d => Λ.div_ext fun n => by simpa [h] using smul_inf_smul (Λ.pos n).le (Λ.pos n).le ((J n).inf d),
    Λ.div_ext fun n => by simp [h, (J n).compl],
    tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (by simp [h, (J _).divisorDegree_part_univ, (Λ.pos _).ne'])⟩, fun n S => h S n⟩

theorem exists_limit {b : Bounds Z} (hA : ∀ z, Λ.To (A · z) (A' z)) (hY : ∀ n, b.Fits (C n * c n) (Y n)) (t : Tendsto C 𝒰 (𝓝 0))
    (J : ∀ n, Window (L n) b.offsets)
    (H : ∀ ε > 0, ∀ z, ∀ η > ε, ∀ᶠ n in 𝒰, (J n).Crosses (b.depth ε * Z.exp z * c n) (A n z) (fun σ => Y n (z * σ)) η) :
    ∃ p : Probe b A', (∀ z, Λ.To (Y · z) (p.Y z)) ∧ ∀ n S, Λ.term n (p.part S) = c n • (J n).part S := by
  obtain ⟨Y', hY', f⟩ := b.exists_limit Λ hY t
  obtain ⟨J', hJ⟩ := Window.exists_limit Λ J
  refine ⟨⟨J', Y', f, fun {ε} e z q s r hr => ?_⟩, hY', hJ⟩
  have u := mul_pos (b.depth_pos e) (Z.exp_pos z)
  refine ge_of_tendsto (f := fun η => b.depth ε * Z.exp z * (η + r * ddeg (J'.part (q ⁻¹' s)))) (x := 𝓝[>] ε)
    (Continuous.continuousWithinAt (by fun_prop)) (eventually_nhdsWithin_of_forall fun η hη => ?_)
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum s fun τ _ => tendsto_lenDist Λ (hA z) (hY' _) (smul_nonneg u.le (J'.nonneg _)))
    ((((Λ.tendsto_divisorDegree _).const_mul r).const_add η).const_mul _) ((H ε e z η hη).mono fun n h => ?_)
  simp only [map_smul, hJ, smul_smul, ← Finset.sum_div, div_le_iff₀ (Λ.pos n)]
  refine (h q s r (by simpa only [f.dist_eq, (hY n).dist_eq] using hr)).trans_eq ?_
  simp [(Λ.pos n).ne']; ring

theorem Window.separate_limit {J : α → ∀ n, Window (L n) K} {J' : α → Window L' K}
    (h : ∀ i n S, Λ.term n ((J' i).part S) = c n • (J i n).part S)
    (d : Pairwise fun i j => ∀ᶠ n in 𝒰, ddeg ((J i n).part univ ⊓ (J j n).part univ) = 0) : Separate fun i => (J' i).part univ := by
  refine ⟨fun i => (J' i).nonneg _, fun i j e => tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (tendsto_const_nhds.congr' ((d e).mono fun n e => ?_))⟩
  simp [h, smul_inf (Λ.pos n).le, e]

theorem Rich.limit {b : Bounds Z} {P : ∀ n, Class (L n)} (h : ∀ n, Rich b (P n) (A n)) {ξ : ℕ → ℝ} (hc : ∀ n, c n = Real.exp (ξ n))
    (H : ∀ z, Λ.To (fun n => A n (z * Z.real (ξ n))) (A' z)) : Rich b (Λ.cls P) A' := by
  refine ⟨b.fits_limit Λ (A := fun n z => A n (z * Z.real (ξ n))) (fun n => by simpa [hc] using (h n).translate (Z.real (ξ n))) H, ?_⟩
  choose p hP sep using fun n => (h n).probes
  choose p' hY hJ using fun i => exists_limit Λ (b := b) (A := fun n z => A n (z * Z.real (ξ n))) H
    (Y := fun n z => (p n i).Y (z * Z.real (ξ n))) (fun n => by simpa using (p n i).fits.translate₀ _) tendsto_const_nhds
    (fun n => (p n i).toWindow) fun ε e z η l => .of_forall fun n => by
      simpa [hc, mul_assoc, Z.real_comm] using ((p n i).crosses e (z * Z.real (ξ n))).mono (mul_pos (b.depth_pos e) (Z.exp_pos _)).le l.le
  exact ⟨p', fun i z => ⟨_, hY i z, fun n => hP ..⟩, Window.separate_limit Λ hJ fun i j e => .of_forall fun n => (sep n).inf e⟩

end

variable {L : Lin} [World L] {b : Bounds Z} {A : Z → L.Sub Unit} {P Q : Class L} (φ : Ext L L')

theorem Rich.mono (h : Rich b P A) (l : P ≤ Q) : Rich b Q A := ⟨h.1, h.probes.imp fun _ h => ⟨fun i z => l (h.1 i z), h.2⟩⟩
theorem Rich.neutral (h : Rich b P A) : Rich b Neutral A := ⟨h.1, h.probes.imp fun p h => ⟨fun i => (p i).fits.neutral, h.2⟩⟩

theorem ext_div_inf (V V' : L.Div) : φ.div (V ⊓ V') = φ.div V ⊓ φ.div V' :=
  neg_injective (by rw [← map_neg, neg_inf, neg_inf, φ.div_sup, map_neg, map_neg])

theorem ext_div_nonneg {V : L.Div} (h : 0 ≤ V) : 0 ≤ φ.div V := by rw [← sup_eq_left.2 h, φ.div_sup, map_zero]; exact le_sup_right

theorem ext_distAt (V : L.Div) (X Y : L.Sub ι) : distAt (φ.div V) (φ X) (φ Y) = distAt V X Y := by
  simp only [distAt, lenAt, ← φ.vol_eq, φ.divisorDegree_div, φ.rk_eq, φ.map_map, φ.map_prod]
  congr; ext1 (i | i) <;> simp

theorem Shape.Fits.map {b : Shape Z} {C : ℝ} (h : b.Fits C A) : b.Fits C fun z => φ (A z) :=
  ⟨fun z => (on_iff b.countable).2 fun g hg => by rw [← φ.map_perm, On.fixed (h.on z) hg], fun z => (φ.rk_eq _).trans (h.rk_eq z),
    fun z z' => (φ.dist_eq ..).trans (h.dist_eq z z'), fun z => φ.bdl_iff.2 (h.bdl z), fun z => (φ.ht_eq (h.bdl z)).trans_le (h.ht_le z)⟩

def Window.map (J : Window L K) : Window L' K where
  part S := φ.div (J.part S)
  nonneg S := ext_div_nonneg φ (J.nonneg S)
  union h := by rw [J.union h, map_add]
  inf h := by rw [← ext_div_inf, J.inf h, map_zero]
  compl := by rw [J.compl, map_zero]
  divisorDegree_part_univ := by rw [φ.divisorDegree_div, J.divisorDegree_part_univ]

protected def extend (p : Probe b A) : Probe b fun z => φ (A z) :=
  ⟨p.toWindow.map φ, fun z => φ (p.Y z), p.fits.map φ, fun e z q s r => by
    simpa only [Window.map, lenDist, ← map_smul, ext_distAt, φ.divisorDegree_div, φ.dist_eq] using p.crosses e z q s r⟩

theorem Rich.map (h : Rich b P A) {Q : Class L'} (l : ∀ X : L.Sub Unit, P X → Q (φ X)) : Rich b Q fun z => φ (A z) :=
  have ⟨p, hP, sep⟩ := h.probes
  ⟨h.1.map φ, fun i => (p i).extend φ, fun i z => l _ (hP i z), fun _ => Window.nonneg _ _, fun i j e => by
    simpa only [Probe.extend, Window.map, ← ext_div_inf, φ.divisorDegree_div] using sep.inf e⟩

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/RichnessConsequences.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set Lin.Sub
variable {Z : Flow} {L : Lin} [World L] {b : Bounds Z} {A : Z → L.Sub Unit} {P : Class L} {I α : Type}

instance : CountableInterFilter (cocountable : Filter I) :=
  ⟨fun S c h => mem_cocountable.2 (by simpa [compl_sInter] using c.biUnion fun s m => mem_cocountable.1 (h s m))⟩

instance [Uncountable I] : (cocountable : Filter I).NeBot :=
  ⟨fun h => not_countable_univ (α := I) (by simpa using mem_cocountable.1 (empty_mem_iff_bot.2 h))⟩

theorem exists_congruent_family {p : I → Probe b A} (h : Separate fun i => (p i).part univ) {s : I → Z} (hs : ∀ i, (p i).Centre (s i))
    {ε : ℝ} (e : 0 < ε) : ∃ V : I → L.Div, Separate V ∧ ∀ i, PosDiv (V i) ∧ ∀ z, distAt (Z.exp z • V i) (A z) ((p i).Y (z * s i)) ≤ ε := by
  choose t ht U H using fun i => (p i).exists_congruent (hs i) e
  exact ⟨_, (h.mono (fun i => (p i).nonneg (U i)) fun i => (p i).mono (subset_univ _)).smul fun i => (ht i).le, H⟩

theorem Rich.exists_congruences (h : Rich b P A) {ε : ℝ} (e : 0 < ε) : ∃ c > 0, ∀ n, ∃ (V : Fin n → L.Div) (Y : Fin n → Z → L.Sub Unit),
    Pairwise (fun i j => V i ⊓ V j = 0) ∧ ∀ i, 0 ≤ V i ∧ c ≤ ddeg (V i) ∧ b.Fits 0 (Y i) ∧
      ∀ z, P (Y i z) ∧ distAt (Z.exp z • V i) (A z) (Y i z) ≤ ε := by
  obtain ⟨p, hP, sep⟩ := h.probes
  choose s _ hs using fun i => (p i).exists_centre b.isCompact
  obtain ⟨V, hV, H⟩ := exists_congruent_family sep hs e
  obtain ⟨k, hk⟩ : ∃ k : ℕ, {i | 1 / (k + 1 : ℝ) < ddeg (V i)}.Infinite := by
    by_contra! n
    exact not_countable_univ ((countable_iUnion fun k => (n k).countable).mono fun i _ => mem_iUnion.2 (exists_nat_one_div_lt (H i).1.pos))
  refine ⟨1 / (k + 1), by positivity, fun n => ?_⟩
  let f (j : Fin n) := hk.natEmbedding _ j
  have inj : Function.Injective fun j => (f j).1 := Subtype.val_injective.comp ((hk.natEmbedding _).injective.comp Fin.val_injective)
  obtain ⟨V', d, hV'⟩ := (hV.comp inj).exists_disjoint (ι := Unit)
  exact ⟨V', fun j z => (p (f j)).Y (z * s (f j)), d, fun j => ⟨(hV' j).1, (hV' j).2.1 ▸ (f j).2.le, (p _).fits.translate₀ _,
    fun z => ⟨hP .., ((hV' j).2.2 _ (Z.exp_pos z).le ..).trans_le ((H _).2 z)⟩⟩⟩

theorem Rich.congruences (h : Rich b P A) : Congruences b.sites A := fun _ e => (h.exists_congruences e).imp fun _ H => ⟨H.1, fun n =>
  have ⟨V, Y, d, H⟩ := H.2 n
  ⟨V, Y, d, fun i => have ⟨p, l, f, H⟩ := H i; ⟨p, l, fun z => ⟨f.neutral z, f.on z, (f.rk_eq z).trans (h.rk_eq z).symm, (H z).2⟩⟩⟩⟩

theorem exists_le_exp [Finite α] (z : α → Z) : ∃ t > 0, ∀ a, t ≤ Z.exp (z a) :=
  (eventually_all.2 fun a => eventually_le_nhds (Z.exp_pos (z a))).exists_gt

theorem eventually_generic [Finite α] {C : ℝ} (hA : b.Fits C A) {p : I → Probe b A} (h : Separate fun i => (p i).part univ) {s : I → Z}
    (hs : ∀ i, (p i).Centre (s i)) (g : α → Equiv.Perm Site) {K : L.Sub (α × Unit)} (hK : Neutral K) :
    ∀ᶠ i in cocountable, ∀ z : α → Z,
      dist (Lin.Sub.pi fun a => perm (g a) (A (z a))) K = dist (Lin.Sub.pi fun a => perm (g a) ((p i).Y (z a * s i))) K := by
  have := Fintype.ofFinite α
  let B (z : α → Z) := Lin.Sub.pi fun a => perm (g a) (A (z a))
  let Y i (z : α → Z) := Lin.Sub.pi fun a => perm (g a) ((p i).Y (z a * s i))
  have near z {ε : ℝ} (e : 0 < ε) : ∀ᶠ i in cocountable, |dist (B z) K - dist (Y i z) K| ≤ Fintype.card α * ε := by
    obtain ⟨V, hV, H⟩ := exists_congruent_family h hs e
    obtain ⟨t, ht, l⟩ := exists_le_exp z
    have hB : Bdl (B z) := Bdl.pi fun a => by simpa using hA.bdl _
    have hzero : ∀ᶠ i in cocountable, loss (t • V i) (B z) K = 0 := by
      apply mem_cocountable.mpr
      exact ((hV.smul fun _ => ht.le).summable hB hK.1).countable_support
    filter_upwards [hzero] with i hi
    have hY : Neutral (Y i z) := Neutral.pi fun a => by simpa using (p i).fits.neutral _
    have d := (H i).1.smul ht
    have h1 : lenDist (t • V i) (B z) (Y i z) ≤ ddeg (t • V i) * (Fintype.card α * ε) := by
      refine mul_le_mul_of_nonneg_left ?_ d.pos.le
      rw [distAt_pi_perm d]
      exact (Finset.sum_le_sum fun a _ => (distAt_smul_mono _ _ (H i).1.1 ht (l a)).trans ((H i).2 _)).trans (by simp)
    refine le_of_mul_le_mul_left ?_ d.pos
    linarith [abs_dist_sub_le_loss d.nonneg (B z) (Y i z) K, loss_le d.nonneg hY.1 hK.1, hY.2, hK.2]
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (α → Z)
  filter_upwards [eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun n => near (u m) (Nat.one_div_pos_of_nat (n := n))]
    with i hi
  have := hA.continuous
  have := (p i).fits.continuous
  refine fun z => hu.induction_on z (isClosed_eq (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_piSub; (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop))) (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_piSub; (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)))) fun m => eq_of_abs_sub_nonpos ?_
  exact (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Fintype.card α : ℝ)) (hi m)).trans_eq (mul_zero _)

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/PurePlaces.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set MeasureTheory Places
variable {Z : Flow} {L : Lin} [World L] {b : Bounds Z} {A : Z → L.Sub Unit} (p : Probe b A)

theorem exists_partition {r : ℝ} (hr : 0 < r) : ∃ (s : Finset Z) (V : Z → L.Div), ↑s ⊆ b.offsets ∧ (∀ τ, 0 ≤ V τ) ∧
    Pairwise (fun σ τ => V σ ⊓ V τ = 0) ∧ ∑ τ ∈ s, V τ = p.part univ ∧ ∀ ε > 0, ∀ z,
      ∑ τ ∈ s, lenDist ((b.depth ε * Z.exp z) • V τ) (A z) (p.Y (z * τ)) ≤ b.depth ε * Z.exp z * (ε + r) := by
  obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 p.fits.uniformContinuous r hr
  obtain ⟨q, s, hq⟩ := exists_cells b.isCompact d
  classical
  have e : p.part (q ⁻¹' s.filter (· ∈ b.offsets)) = p.part univ := p.eq_univ fun σ h => by simp [hq σ h]
  refine ⟨s.filter (· ∈ b.offsets), fun τ => p.part (q ⁻¹' {τ}), by simp [subset_def], fun _ => p.nonneg _,
    fun σ τ n => p.inf (.preimage q (by simpa)), (p.sum_cells ..).trans e, fun ε ε0 z => ?_⟩
  simpa only [e, p.divisorDegree_part_univ, mul_one] using p.crosses ε0 z q (s.filter (· ∈ b.offsets)) r fun σ h => (H (by simp [hq σ h])).le

theorem lipschitz (l : b.Lipschitz) : ∃ C, ∀ h > (0 : ℝ), ∃ (s : Finset Z) (V : Z → L.Div), (∀ τ, 0 ≤ V τ) ∧
    Pairwise (fun σ τ => V σ ⊓ V τ = 0) ∧ ∑ τ ∈ s, V τ = h • p.part univ ∧ ∑ τ ∈ s, lenDist (V τ) (A 1) (p.Y τ) ≤ C * h ^ 2 := by
  obtain ⟨C, C0, e⟩ := l
  refine ⟨C + 1, fun h h0 => ?_⟩
  obtain ⟨s, V, -, n, d, sum, H⟩ := p.exists_partition h0
  refine ⟨s, fun τ => h • V τ, fun τ => smul_nonneg h0.le (n τ), fun σ τ n => smul_inf_smul h0.le h0.le (d n), by rw [← sum, Finset.smul_sum], ?_⟩
  have := H (h * C) (by positivity) 1
  simp only [e, mul_div_cancel_right₀ _ C0.ne', Z.exp_one, mul_one, one_mul] at this
  linarith

theorem ae_tendsto_zero {X : Type} [MeasureSpace X] {G : ℕ → X → ℝ} (p : ∀ n, 0 ≤ G n) (i : ∀ n, Integrable (G n))
    (h : Tendsto (fun n => ∫ x, G n x) atTop (𝓝 0)) : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ᵐ x, Tendsto (fun n => G (f n) x) atTop (𝓝 0) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae (g := 0) (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_)
  simpa [eLpNorm_one_eq_lintegral_enorm (i _).1, ← ofReal_integral_norm_eq_lintegral_enorm (i _), abs_of_nonneg (p _ _)] using ENNReal.tendsto_ofReal h

variable [Sheaves L] [Places L]

theorem ae_order_sum {α : Type} (s : Finset α) {V : α → L.Div} (h : ∀ a, 0 ≤ V a) :
    ∀ᵐ v : L.Place, order (∑ a ∈ s, V a) v = ∑ a ∈ s, order (V a) v := by
  induction s using Finset.cons_induction with
  | empty => simpa using order_smul (L := L) le_rfl le_rfl
  | cons a s _ ih =>
    filter_upwards [ih, order_add (h a) (Finset.sum_nonneg (s := s) fun a _ => h a)] with v e e'
    simp only [Finset.sum_cons, e', e]

theorem ae_pure (cont : Continuous A) :
    ∀ᵐ v : L.Place, order (p.part univ) v ≠ 0 → ∃ σ ∈ b.offsets, ∀ z, val v (A z) = val v (p.Y (z * σ)) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Z
  choose s V sub V0 _ sum H using fun n : ℕ => p.exists_partition (r := (1 / 2) ^ n) (by positivity)
  let d z τ (v : L.Place) := dist (val v (A z)) (val v (p.Y (z * τ)))
  have int (V : L.Div) z τ : Integrable fun v => order V v * d z τ v :=
    (integrable_order V).mul_bdd (c := 1) (continuous_dist_val ..).aestronglyMeasurable (.of_forall fun v => by
      rw [Real.norm_of_nonneg dist_nonneg, dist_eq_rk]; exact (sub_le_self _ (rk_nonneg _)).trans (rk_le_one _))
  have mean n z : ∑ τ ∈ s n, ∫ v, order (V n τ) v * d z τ v ≤ (1 / 2) ^ n := le_of_forall_pos_le_add fun ε e => by
    have t := mul_pos (b.depth_pos e) (Z.exp_pos z)
    rw [add_comm, ← mul_le_mul_iff_right₀ t, Finset.mul_sum]
    refine (Finset.sum_le_sum fun τ _ => le_trans (le_of_eq ?_) (integral_dist_le (smul_nonneg t.le (V0 n τ)) ..)).trans (H n ε e z)
    rw [← integral_const_mul]
    exact integral_congr_ae ((order_smul (V0 n τ) t.le).mono fun v e => by simp only [e, d]; ring)
  let G n v := ∑ i ∈ Finset.range n, ∑ τ ∈ s n, order (V n τ) v * d (u i) τ v
  have G0 n : 0 ≤ G n := fun v => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (order_nonneg ..) dist_nonneg
  have int' n i := integrable_finsetSum (s n) fun τ _ => int (V n τ) (u i) τ
  obtain ⟨f, hf, lim⟩ := ae_tendsto_zero G0 (fun n => integrable_finsetSum _ fun i _ => int' n i) <|
    squeeze_zero (fun n => integral_nonneg (G0 n)) (fun n => by
      rw [integral_finsetSum _ fun i _ => int' n i]
      exact (Finset.sum_le_sum fun i _ => (integral_finsetSum _ fun τ _ => int ..).trans_le (mean n (u i))).trans (by simp))
    (tendsto_self_mul_const_pow_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
  filter_upwards [lim, ae_all_iff.2 fun n => ae_order_sum (s n) (V0 n)] with v lim e ne
  simp only [sum] at e
  have best n : ∃ τ ∈ s n, ∀ i < n, order (p.part univ) v * d (u i) τ v ≤ G n v := by
    obtain ⟨τ, m, h⟩ := (s n).exists_min_image (fun τ => ∑ i ∈ Finset.range n, d (u i) τ v) (Finset.nonempty_of_sum_ne_zero (e n ▸ ne))
    refine ⟨τ, m, fun i l => ?_⟩
    rw [e n, Finset.sum_mul]; simp only [G]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun σ hσ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (h σ hσ)) (order_nonneg ..)
    exact Finset.single_le_sum (f := fun i => d (u i) τ v) (fun _ _ => dist_nonneg) (Finset.mem_range.2 l)
  choose τ m hτ using best
  obtain ⟨σ, hσ, g, hg, conv⟩ := b.isCompact.tendsto_subseq fun n => sub _ (m (f n))
  have := p.fits.continuous
  refine ⟨σ, hσ, fun z => hu.induction_on z (isClosed_eq (by (have valRule := @Spec.continuous; fun_prop)) (by (have valRule := @Spec.continuous; fun_prop))) fun i => dist_le_zero.1 ?_⟩
  have c : Continuous fun τ => order (p.part univ) v * d (u i) τ v := by (have valRule := @Spec.continuous; fun_prop)
  exact nonpos_of_mul_nonpos_right (le_of_tendsto_of_tendsto ((c.tendsto σ).comp conv) (lim.comp hg.tendsto_atTop)
    (((hf.comp hg).tendsto_atTop.eventually_gt_atTop i).mono fun n l => hτ _ i l)) ((order_nonneg ..).lt_of_ne' ne)

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/Translation.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Probe
variable {Z : Flow} {L : Lin} [World L] {π : Primes Z} {ι α : Type} [Finite ι] [Finite α]

namespace Probe

theorem posDiv_prime {P : Type} (D : PrimeDivisors L P) (p) : PosDiv (D.div p) := ⟨D.div_nonneg p, by simp [D.divisorDegree_div]⟩
theorem separate_primes {P : Type} (D : PrimeDivisors L P) : Separate D.div := ⟨D.div_nonneg, fun p q h => by simp [D.div_inf h]⟩

theorem tendsto_mul_right (z : Z) : Tendsto (· * z) (comap Z.pos atTop) (comap Z.pos atTop) := by
  simpa [Function.comp_def] using tendsto_atTop_add_const_right _ (Z.pos z) (tendsto_comap (f := Z.pos))

theorem tendsto_real : Tendsto Z.real atTop (comap Z.pos atTop) := tendsto_comap_iff.2 (tendsto_id.congr (by simp))

instance : (comap Z.pos atTop).NeBot := tendsto_real.neBot

theorem pos_eq_of_eq {A : Z → L.Sub Unit} (mul : ∀ z z' u, dist (A (z * u)) (A (z' * u)) = dist (A z) (A z')) {C : ℝ}
    (hC : ∀ z, ht (A z) ≤ C * Z.exp z) {u z z' : Z} (pos : 0 < ht (A u)) (h : A z = A z') : Z.pos z = Z.pos z' := by
  wlog l : Z.pos z ≤ Z.pos z' generalizing z z'
  · exact (this h.symm (le_of_not_ge l)).symm
  refine l.eq_of_not_lt fun l => pos.not_ge ?_
  have e (n : ℕ) : A ((z / z') ^ n * u) = A u := by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih]; simpa [pow_succ', div_eq_mul_inv, mul_assoc, h] using mul z z' (z'⁻¹ * (z / z') ^ n * u)
  simpa using ge_of_tendsto' (b := ht (A u))
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (Z.exp_pos (z / z')).le (by simpa [Flow.exp])).mul_const (Z.exp u)).const_mul C)
    fun n => by simpa [e, Flow.exp, Real.exp_nat_mul, Real.exp_add] using hC ((z / z') ^ n * u)

structure Periodic (D : PrimeDivisors L π.P) (B : Z → L.Sub ι) : Prop where
  bdl (z) : Bdl (B z)
  uniformContinuous : UniformContinuous B
  ht_le : ∃ C, ∀ z, ht (B z) ≤ C * Z.exp z
  congruent : ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ p in cofinite, ∀ z, distAt ((h * Z.exp z * π.weight p) • D.div p) (B z) (B (z / π.cls p)) ≤ ε

variable {D : PrimeDivisors L π.P} {B : Z → L.Sub ι}

theorem Periodic.resembles (H : Periodic D B) {ε : ℝ} (e : 0 < ε) : ∃ c > 0, ∀ z X, Bdl X →
    ∀ᶠ u in comap Z.pos atTop, |dist (B z) X - dist (B u⁻¹) X| ≤ ε + ht X / (c * Z.exp z) := by
  have e4 : 0 < ε / 4 := by positivity
  obtain ⟨h, hh, (h0 : 0 < h)⟩ := ((H.congruent _ e4).and self_mem_nhdsWithin).exists
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.1 H.uniformContinuous _ e4
  obtain ⟨c, c0, hc⟩ := π.exists_window (half_pos δ0)
  obtain ⟨C, hC⟩ := H.ht_le
  refine ⟨h * c / 2, by positivity, fun z X hX => ?_⟩
  have z0 := Z.exp_pos z
  have t0 : 0 < ε / 4 * (h * Z.exp z * c) := by positivity
  let V p := (h * Z.exp z * π.weight p) • D.div p
  have w p : 0 < h * Z.exp z * π.weight p := mul_pos (by positivity) (π.weight_pos p)
  have hV : Separate V := (separate_primes D).smul fun p => (w p).le
  obtain ⟨s₀, hs₀⟩ := (hV.summable (H.bdl z) hX).vanishing (Iic_mem_nhds t0)
  have low : Tendsto (fun u : Z => 2 * (C * Z.exp u⁻¹)) (comap Z.pos atTop) (𝓝 0) := by
    simpa [Flow.exp] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_comap (f := Z.pos))).const_mul C).const_mul 2
  filter_upwards [(tendsto_mul_right z).eventually (hc.and (π.eventually_large (hh.and s₀.eventually_cofinite_notMem) (δ / 2))),
    low.eventually_le_const t0] with u ⟨⟨s, near, heavy⟩, large⟩ hu
  have one p (hp : p ∈ s) : ddeg (V p) * (|dist (B z) X - dist (B u⁻¹) X| - ε / 2) ≤ loss (V p) (B z) X + loss (V p) (B u⁻¹) X := by
    have d : dist (z / π.cls p) u⁻¹ < δ := by
      rw [← dist_inv_inv, ← dist_mul_right _ _ z]; simpa using (near p hp).trans_lt (half_lt_self δ0)
    have n := divisor_degree_nonneg (hV.nonneg p)
    have : lenDist (V p) _ _ ≤ _ := mul_le_mul_of_nonneg_left ((large p (near p hp)).1 z) n
    linarith [abs_dist_sub_le_loss (hV.nonneg p) (B z) (B u⁻¹) X, lenDist_le_add (hV.nonneg p) (B z) (B (z / π.cls p)) (B u⁻¹),
      mul_le_mul_of_nonneg_left (hδ d).le n]
  have sum := Finset.sum_le_sum one
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at sum
  have T : h * Z.exp z * c ≤ ∑ p ∈ s, ddeg (V p) := by simp only [V, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one, ← Finset.mul_sum]; gcongr
  have l₁ := Set.mem_Iic.1 <| hs₀ s (Finset.disjoint_left.2 fun p hp => (large p (near p hp)).2)
  have l₂ := hV.sum_loss_le (H.bdl u⁻¹) hX s
  have x0 : 0 ≤ ht X / (h * c / 2 * Z.exp z) := div_nonneg (ht_nonneg hX) (by positivity)
  have x : h * Z.exp z * c * (ht X / (h * c / 2 * Z.exp z)) = 2 * ht X := by field_simp
  by_contra! n
  have := mul_lt_mul' T (show ε / 2 + ht X / (h * c / 2 * Z.exp z) < |dist (B z) X - dist (B u⁻¹) X| - ε / 2 by linarith)
    (by positivity) (lt_of_lt_of_le (by positivity) T)
  linarith [hC u⁻¹]

theorem Periodic.dist_eq (H : Periodic D B) {K : L.Sub ι} (hK : Neutral K) (z z') : dist (B z) K = dist (B z') K := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨c, -, h⟩ := H.resembles (half_pos e)
  obtain ⟨u, a, b⟩ := ((h z K hK.1).and (h z' K hK.1)).exists
  rw [hK.2, zero_div, abs_le] at a b
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

theorem Periodic.rk_eq (H : Periodic D B) (z z') : rk (B z) = rk (B z') := by
  simpa [dist_eq_rk] using H.dist_eq (Class.bot _) z z'

theorem Periodic.rk_inf (H : Periodic D B) {K : L.Sub ι} (hK : Neutral K) (z z') : rk (B z ⊓ K) = rk (B z' ⊓ K) := by
  have := H.dist_eq hK z z'
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at this; linarith [H.rk_eq z z']

theorem distAt_div (D : PrimeDivisors L π.P) (B : Z → L.Sub ι) (h : ℝ) (p z) :
    distAt ((h * Z.exp z * π.weight p) • D.div p) (B z) (B (z / π.cls p)) =
      distAt ((h * Z.exp (z / π.cls p) * Z.pos (π.cls p)) • D.div p) (B (z / π.cls p * π.cls p)) (B (z / π.cls p)) := by
  rw [div_mul_cancel]; congr 2; simp [Primes.weight, div_eq_mul_inv]; ring

end Probe

namespace Code
variable (c : Code L π)

theorem periodic (g : α → Equiv.Perm Site) (z : α → Z) : Periodic c.toPrimeDivisors fun u => pi fun a => perm (g a) (c.A (z a * u)) := by
  have := Fintype.ofFinite α
  have small {ε : ℝ} (e : 0 < ε) := exists_pos_mul_lt e (Fintype.card α)
  refine ⟨fun u => Bdl.pi fun a => by simpa using c.bdl _, Metric.uniformContinuous_iff.2 fun ε e => ?_, ?_, fun ε e => ?_⟩
  · obtain ⟨η, η0, hη⟩ := small e
    obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 c.uniformContinuous η η0
    refine ⟨δ, d, fun u v l => ?_⟩
    simp only [dist_pi, Emb.dist_eq]
    exact (Finset.sum_le_sum fun a _ => (H (by simpa)).le).trans_lt (by simpa)
  · obtain ⟨C, hC⟩ := c.ht_le
    refine ⟨∑ a, C * Z.exp (z a), fun u => ?_⟩
    rw [ht_pi fun a => by simpa using c.bdl _, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => by simpa [ht_perm _ (c.bdl _), mul_assoc] using hC (z a * u)
  · obtain ⟨η, η0, hη⟩ := small e
    obtain ⟨h, h0, H⟩ := c.congruent η η0
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun a => eventually_le_nhds (mul_pos h0 (Z.exp_pos (z a))))]
      with t (t0 : 0 < t) l
    filter_upwards [H] with p hp u
    have := π.weight_pos p
    have := Z.exp_pos u
    rw [distAt_pi_perm ((posDiv_prime ..).smul (by positivity))]
    refine (Finset.sum_le_sum (g := fun _ => η) fun a _ => ?_).trans (by simpa using hη.le)
    rw [← mul_div_assoc]
    refine (distAt_smul_mono _ _ (c.div_nonneg p) (by positivity) ?_).trans ((distAt_div _ c.A h p _).trans_le (hp _))
    rw [Z.exp_mul, ← mul_assoc]; gcongr; exact l a

theorem rk_translate (g : α → Equiv.Perm Site) (z : α → Z) {K : L.Sub (α × Unit)} (hK : Neutral K) (u : Z) :
    rk ((pi fun a => perm (g a) (c.A (z a * u))) ⊓ K) = rk ((pi fun a => perm (g a) (c.A (z a))) ⊓ K) := by
  simpa using (c.periodic g z).rk_inf hK u 1

theorem rk_eq (z z' : Z) : rk (c.A z) = rk (c.A z') := by simpa using (c.periodic (α := Unit) 1 1).rk_eq z z'

theorem dist_mul (z z' u : Z) : dist (c.A (z * u)) (c.A (z' * u)) = dist (c.A z) (c.A z') := by
  let f : Mat (Bool × Unit) Unit := .pull (true, ·) + .pull (false, ·)
  have e (X : Bool → L.Sub Unit) : rk (pi X ⊓ ker f) = rk (X true ⊓ X false) := by
    have : (pi X).map f = X true ⊔ X false := by
      apply GaussianFoundations.Lin.Sub.ext; intro x; rw [Lin.Sub.mem_sup, Lin.Sub.mem_map]
      exact ⟨fun ⟨y, h, e⟩ => ⟨_, Lin.Sub.mem_pi.1 h true, _, Lin.Sub.mem_pi.1 h false, by simpa [f] using e⟩,
        fun ⟨a, ha, b, hb, e⟩ => ⟨fun p => (cond p.1 a b) p.2, by simp [*], by simpa [f] using e⟩⟩
    have h := rk_exact f (pi X)
    rw [this, rk_pi, Fintype.sum_bool] at h; linarith [rk_sup_add_inf (X true) (X false)]
  have := c.rk_translate 1 (cond · z z') (K := ker f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) u
  simp only [e, Pi.one_apply, perm_one, cond] at this
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, this, c.rk_eq (z * u) z, c.rk_eq (z' * u) z']

theorem le_ht : ∃ a > 0, ∀ z X, Bdl X → dist X (c.A z) < a → a * Z.exp z ≤ ht X := by
  obtain ⟨y, y', ne⟩ := c.exists_ne
  have e := dist_pos.2 ne
  have P : Periodic c.toPrimeDivisors c.A := ⟨c.bdl, c.uniformContinuous, c.ht_le, fun ε e =>
    (((c.periodic (α := Unit) 1 1).congruent ε e).and self_mem_nhdsWithin).mono fun h ⟨H, (h0 : 0 < h)⟩ => H.mono fun p hp z => by
      have := hp z
      rw [distAt_pi_perm ((posDiv_prime ..).smul (mul_pos (mul_pos h0 (Z.exp_pos z)) (π.weight_pos p)))] at this
      simpa using this⟩
  obtain ⟨k, k0, H⟩ := P.resembles (ε := dist (c.A y) (c.A y') / 8) (by positivity)
  refine ⟨min 1 k * (dist (c.A y) (c.A y') / 8), by positivity, fun z X hX l => ?_⟩
  by_contra! n
  have n : ht X / (k * Z.exp z) ≤ dist (c.A y) (c.A y') / 8 := by
    have := Z.exp_pos z
    rw [div_le_iff₀ (by positivity), ← mul_assoc, mul_comm _ k]; exact n.le.trans (by gcongr; simp)
  have l := l.trans_le (mul_le_of_le_one_left (by positivity) (min_le_left 1 k))
  obtain ⟨u, a, b⟩ := (((tendsto_mul_right y⁻¹).eventually (H z X hX)).and ((tendsto_mul_right y'⁻¹).eventually (H z X hX))).exists
  simp only [mul_inv_rev, inv_inv, abs_le, dist_comm (c.A z)] at a b
  linarith [dist_triangle_right (c.A (y * u⁻¹)) (c.A (y' * u⁻¹)) X, c.dist_mul y y' u⁻¹]

theorem ht_pos (z : Z) : 0 < ht (c.A z) :=
  have ⟨_, a, h⟩ := c.le_ht
  (mul_pos a (Z.exp_pos z)).trans_le (h z _ (c.bdl z) (by simpa))

theorem eq_mul {z z' : Z} (h : c.A z = c.A z') (u : Z) : c.A (z * u) = c.A (z' * u) := by rwa [← dist_eq_zero, c.dist_mul, dist_eq_zero]

theorem pos_eq {z z' : Z} (h : c.A z = c.A z') : Z.pos z = Z.pos z' := pos_eq_of_eq c.dist_mul c.ht_le.choose_spec (c.ht_pos 1) h

theorem Faithful.injective [IsMulCommutative Z] {c : Code L π} (f : c.Faithful) : Function.Injective c.A := fun z z' h =>
  div_eq_one.1 <| f _ (by simp [c.pos_eq h]) fun u => by
    rw [mul_comm' u]; simpa [div_eq_mul_inv, mul_assoc] using c.eq_mul h (z'⁻¹ * u)

end Code
end GaussianFoundations
end
end

-- CodesAndCurves/RichCodes.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Set Probe
variable {Z : Flow} {L L' : Lin} [World L] [World L'] {K : Set Z} {α : Type} {π : Primes Z}

namespace Probe
section
open scoped Classical
variable (s : Finset α) {V : α → L.Div} {σ : α → Z} (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0) (hσ : ∀ a ∈ s, σ a ∈ K)
  (e : ∑ a ∈ s, ddeg (V a) = 1)

def Window.finite : Window L K where
  part S := ∑ a ∈ s with σ a ∈ S, V a
  nonneg _ := Finset.sum_nonneg fun a _ => p a
  union {S T} h := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases m : σ a ∈ S <;> simp [m, h.notMem_of_mem_left]
  inf h := sum_inf_sum p p fun a ha b hb => d fun e => h.notMem_of_mem_left (Finset.mem_filter.1 ha).2 (e ▸ (Finset.mem_filter.1 hb).2)
  compl := Finset.sum_eq_zero fun a h => by simp at h; grind
  divisorDegree_part_univ := by simpa

theorem Window.finite_univ : (finite s p d hσ e).part univ = ∑ a ∈ s, V a := by simp [finite]

theorem Window.finite_crosses {t ε : ℝ} (t0 : 0 ≤ t) {X : L.Sub Unit} {Y : Z → L.Sub Unit}
    (h : ∑ a ∈ s, lenDist (t • V a) X (Y (σ a)) ≤ t * ε) : (finite s p d hσ e).Crosses t X Y ε := by
  intro q u r hr
  have p' a := smul_nonneg t0 (p a)
  have one τ : lenDist (t • (finite s p d hσ e).part (q ⁻¹' {τ})) X (Y τ) ≤
      ∑ a ∈ s with q (σ a) = τ, lenDist (t • V a) X (Y (σ a)) + t * r * ddeg ((finite s p d hσ e).part (q ⁻¹' {τ})) := by
    simp only [finite, mem_preimage, mem_singleton_iff]
    rw [Finset.smul_sum, lenDist, mul_distAt_sum _ _ (fun a _ => p' a) fun a _ b _ n => smul_inf_smul t0 t0 (d n), map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => (lenDist_le_add (p' a) X (Y (σ a)) (Y τ)).trans ?_
    obtain ⟨m, rfl⟩ := Finset.mem_filter.1 ha
    have := mul_le_mul_of_nonneg_left (hr _ (hσ a m)) (divisor_degree_nonneg (p' a))
    simp only [map_smul, smul_eq_mul] at this ⊢; linarith
  refine (Finset.sum_le_sum fun τ _ => one τ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, sum_cells]
  have := Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg (s := s) (t := u) (g := fun a => q (σ a))
    fun _ _ => Finset.sum_nonneg fun a _ => lenDist_nonneg (p' a) X (Y (σ a))
  rw [mul_add, mul_assoc]; exact add_le_add (le_trans (by convert this) h) le_rfl

end

structure Windows (b : Bounds Z) (A : Z → L.Sub Unit) where
  J : ℝ → Window L b.offsets
  disjoint : ∃ R, ∀ᶠ P in atTop, ∀ P' ≥ P + R, ddeg ((J P).part univ ⊓ (J P').part univ) = 0
  crosses : ∀ ε > 0, ∀ z, ∀ η > ε, ∀ᶠ P in atTop, (J P).Crosses (b.depth ε * Z.exp z) (A z) (fun σ => A (z * σ * Z.real (-P))) η

theorem Windows.rich {b : Bounds Z} {A : Z → L.Sub Unit} (W : Windows b A) (f : b.Fits b.height A) {𝒰 : Ultrafilter ℕ}
    (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A' : Z → L'.Sub Unit} (H : ∀ z, Λ.To (fun _ => A z) (A' z)) : Rich b Neutral A' := by
  have far {t : ℝ} (h : 0 < t) : Tendsto (fun n : ℕ => t * n) 𝒰 atTop := (tendsto_natCast_atTop_atTop.const_mul_atTop h).mono_left Λ.le_atTop
  choose p hY hJ using fun i : ℝ => exists_limit Λ (b := b) (A := fun _ => A) H (Y := fun n z => A (z * Z.real (-(i.exp * n))))
    (C := fun n => b.height * Real.exp (-(i.exp * n))) (fun n => by simpa using f.translate (Z.real (-(i.exp * n))))
    (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (far i.exp_pos)).const_mul b.height) (fun n => W.J (i.exp * n))
    fun ε e z η l => by simpa using (far i.exp_pos).eventually (W.crosses ε e z η l)
  obtain ⟨R, hR⟩ := W.disjoint
  refine ⟨b.fits_limit Λ (A := fun _ => A) (by simpa) H, p, fun i => (p i).fits.neutral, Window.separate_limit Λ hJ fun i j e => ?_⟩
  wlog l : i < j generalizing i j
  · simpa only [inf_comm] using this j i e.symm (e.symm.lt_of_le (not_lt.1 l))
  filter_upwards [(far i.exp_pos).eventually hR, (far (sub_pos.2 (Real.exp_lt_exp.2 l))).eventually_ge_atTop R] with n h l
  exact h _ (by linarith)

end Probe

namespace Code
variable (c : Code L π)

theorem exists_shape : ∃ (b : Shape Z) (C : ℝ), b.Fits C c.A := by
  obtain ⟨S, hS, on⟩ := exists_on_of_continuous c.uniformContinuous.continuous
  obtain ⟨C, hC⟩ := c.ht_le
  exact ⟨⟨S, hS, rk (c.A 1), fun z => dist (c.A z) (c.A 1), tendsto_iff_dist_tendsto_zero.1 (c.uniformContinuous.continuous.tendsto 1)⟩, C, on,
    fun z => c.rk_eq z 1, fun z z' => by simpa using c.dist_mul (z / z') 1 z', c.bdl, hC⟩

theorem exists_depth : ∃ h : ℝ → ℝ, (c.Lipschitz → ∃ C > 0, ∀ ε, h ε = ε / C) ∧ ∀ ε > 0, 0 < h ε ∧ ∀ᶠ p in cofinite, ∀ z,
    distAt ((h ε * Z.exp z * Z.pos (π.cls p)) • c.div p) (c.A (z * π.cls p)) (c.A z) ≤ ε := by
  by_cases l : c.Lipschitz
  · obtain ⟨C, hC⟩ := l
    refine ⟨(· / max C 1), fun _ => ⟨max C 1, by positivity, fun _ => rfl⟩, fun ε e => ⟨by positivity, ?_⟩⟩
    filter_upwards [hC (ε / max C 1) (by positivity)] with p h z
    refine le_trans (by simpa using h z 1 le_rfl) (?_ : C * (ε / max C 1) ≤ ε)
    rw [mul_div, div_le_iff₀' (by positivity)]; gcongr; simp
  · choose! h H using c.congruent
    exact ⟨h, (absurd · l), H⟩

theorem exists_windows : ∃ b : Bounds Z, b.Fits b.height c.A ∧ (c.Lipschitz → b.Lipschitz) ∧ Nonempty (Windows b c.A) := by
  obtain ⟨b, C, f⟩ := c.exists_shape
  obtain ⟨h, lip, H⟩ := c.exists_depth
  obtain ⟨a, a0, ha⟩ := π.exists_window one_pos
  obtain ⟨P₀, hP⟩ := eventually_atTop.1 (tendsto_real.eventually ha)
  choose s near heavy using fun P => hP (max P P₀) (le_max_right ..)
  let T P := ∑ p ∈ s P, π.weight p
  have T0 P : 0 < T P := a0.trans_le (heavy P)
  have w P p : 0 < π.weight p / T P := div_pos (π.weight_pos p) (T0 P)
  have pos P p := smul_nonneg (w P p).le (c.div_nonneg p)
  have one P : ∑ p ∈ s P, ddeg ((π.weight p / T P) • c.div p) = 1 := by
    simp only [map_smul, c.divisorDegree_div, smul_eq_mul, mul_one, ← Finset.sum_div]; exact div_self (T0 P).ne'
  let J P : Window L (Metric.closedBall (1 : Z) 1) := .finite (s P) (σ := fun p => (π.cls p)⁻¹ * Z.real (max P P₀)) (pos P)
    (fun p q n => smul_inf_smul (w P p).le (w P q).le (c.div_inf n))
    (fun p m => by rw [Metric.mem_closedBall', ← dist_mul_left (π.cls p)]; simpa using near P p m) (one P)
  refine ⟨⟨b, C, _, isCompact_closedBall 1 1, (h · * a), fun e => mul_pos (H _ e).1 a0⟩, f, fun l => ?_, ⟨J, ⟨3, ?_⟩, fun ε e z η l => ?_⟩⟩
  · obtain ⟨C, C0, e⟩ := lip l
    exact ⟨C / a, by positivity, fun ε => by simp only [e]; field_simp⟩
  · filter_upwards [eventually_ge_atTop P₀] with P l P' l'
    have e P : (J P).part univ = ∑ p ∈ s P, (π.weight p / T P) • c.div p := Window.finite_univ ..
    rw [e, e, sum_inf_sum (pos P) (pos P'), map_zero]
    refine fun p hp q hq => smul_inf_smul (w ..).le (w ..).le (c.div_inf ?_)
    rintro rfl
    have := (dist_triangle_left _ _ _).trans (add_le_add (near P' p hq) (near P p hp))
    rw [Z.dist_real, max_eq_left l, max_eq_left (by linarith), abs_le] at this; linarith
  · have := Z.exp_pos z
    have := (H ε e).1
    filter_upwards [eventually_ge_atTop P₀, tendsto_real.eventually (π.eventually_large (H ε e).2 1)] with P hP large
    refine Window.finite_crosses _ _ _ _ _ (by positivity) ?_
    refine (Finset.sum_le_sum (g := fun p => ddeg ((h ε * a * Z.exp z) • (π.weight p / T P) • c.div p) * η) fun p hp => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_left ?_ (divisor_degree_nonneg (smul_nonneg (by positivity) (pos P p)))
      have k := ((distAt_div _ c.A _ p z).trans_le (large p (by simpa [hP] using near P p hp) _)).trans l.le
      rw [smul_smul, show z * ((π.cls p)⁻¹ * Z.real (max P P₀)) * Z.real (-P) = z / π.cls p by simp [hP, Z.real_neg, mul_assoc, div_eq_mul_inv]]
      refine (distAt_smul_mono _ _ (c.div_nonneg p) (mul_pos (by positivity) (w P p)) ?_).trans k
      have := π.weight_pos p
      have := T0 P
      field_simp; exact heavy P
    · simp only [map_smul ddeg (h ε * a * Z.exp z), smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, one, mul_one, le_rfl]

end Code
end GaussianFoundations
end
end

-- CodesAndCurves/RescaledCodeLimit.lean
section
noncomputable section
namespace GaussianFoundations.PrimeDivisors
open Filter Topology Probe
variable {Z : Flow} {L₀ L L' : Lin} [World L₀] [World L] [World L'] {P : Type} {D₀ : PrimeDivisors L₀ P} {A₀ : Z → L₀.Sub Unit}

def InheritsDistanceBounds (D₀ : PrimeDivisors L₀ P) (A₀ : Z → L₀.Sub Unit) (A : Z → L.Sub Unit) : Prop := ∃ D : PrimeDivisors L P, ∀ p z z' (ε : ℝ), ∀ t > (0 : ℝ),
  (∀ ξ : ℝ, distAt ((t * ξ.exp) • D₀.div p) (A₀ (z * Z.real ξ)) (A₀ (z' * Z.real ξ)) ≤ ε) → distAt (t • D.div p) (A z) (A z') ≤ ε

theorem InheritsDistanceBounds.self : D₀.InheritsDistanceBounds A₀ A₀ := ⟨D₀, fun p z z' ε t _ h => by simpa using h 0⟩

theorem InheritsDistanceBounds.map {A : Z → L.Sub Unit} (h : D₀.InheritsDistanceBounds A₀ A) (φ : Ext L L') : D₀.InheritsDistanceBounds A₀ fun z => φ (A z) :=
  have ⟨D, h⟩ := h
  ⟨⟨fun p => φ.div (D.div p), fun p => ext_div_nonneg φ (D.div_nonneg p), fun p => by rw [φ.divisorDegree_div, D.divisorDegree_div],
    fun e => by rw [← ext_div_inf, D.div_inf e, map_zero]⟩, by simpa only [← map_smul, ext_distAt]⟩

theorem InheritsDistanceBounds.limit {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} [∀ n, World (L n)] {k ξ : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 L k L') {A : ∀ n, Z → (L n).Sub Unit}
    {A' : Z → L'.Sub Unit} (h : ∀ n, D₀.InheritsDistanceBounds A₀ (A n)) (hk : ∀ n, k n = Real.exp (ξ n))
    (H : ∀ z, Λ.To (fun n => A n (z * Z.real (ξ n))) (A' z)) : D₀.InheritsDistanceBounds A₀ A' := by
  choose D hD using h
  choose V e V0 one using fun p => Λ.exists_div_of_tendsto (V := fun n => k n • (D n).div p) (C := 1)
    (fun n => smul_nonneg (Λ.pos n).le ((D n).div_nonneg p)) (by simp [(D _).divisorDegree_div, (Λ.pos _).ne'])
  refine ⟨⟨V, V0, one, fun d => Λ.div_ext fun n => by simpa [e] using smul_inf_smul (Λ.pos n).le (Λ.pos n).le ((D n).div_inf d)⟩,
    fun p z z' ε t t0 h => le_of_tendsto' ((H z).tendsto_distAt (H z') (by simp [one, t0.ne'])) fun n => ?_⟩
  rw [map_smul, e, smul_smul]
  exact hD n _ _ _ _ _ (mul_pos t0 (Λ.pos n)) fun η => by simpa [hk, Real.exp_add, Z.real_add, mul_assoc] using h (ξ n + η)

theorem InheritsDistanceBounds.congruent {A : Z → L.Sub Unit} (h : D₀.InheritsDistanceBounds A₀ A) {ℓ : P → ℝ} (pos : ∀ p, 0 < ℓ p) : ∃ D : PrimeDivisors L P, ∀ {p u ε h}, 0 < h →
    (∀ z, distAt ((h * Z.exp z * ℓ p) • D₀.div p) (A₀ (z * u)) (A₀ z) ≤ ε) → ∀ z, distAt ((h * Z.exp z * ℓ p) • D.div p) (A (z * u)) (A z) ≤ ε :=
  h.imp fun D hD p u ε h h0 H z => hD _ _ _ _ _ (mul_pos (mul_pos h0 (Z.exp_pos z)) (pos p)) fun ξ => by
    convert H (z * Z.real ξ) using 3
    · simp; ring
    · simp only [mul_assoc, Z.real_comm]

theorem InheritsDistanceBounds.exists_code {π : Primes Z} {c : Code L₀ π} {A : Z → L.Sub Unit} (h : c.InheritsDistanceBounds c.A A) {b : Shape Z} {C : ℝ} (f : b.Fits C c.A)
    (f' : b.Fits C A) : ∃ c' : Code L π, c'.A = A ∧ (c.Lipschitz → c'.Lipschitz) ∧ (c.Faithful → c'.Faithful) := by
  obtain ⟨D, key⟩ := h.congruent π.pos_pos
  have eq z z' : A z = A z' ↔ c.A z = c.A z' := by rw [← dist_eq_zero, f'.dist_eq, ← f.dist_eq, dist_eq_zero]
  exact ⟨⟨D, A, f'.bdl, f'.uniformContinuous, ⟨C, f'.ht_le⟩, fun ε e => (c.congruent ε e).imp fun h H => ⟨H.1, H.2.mono fun p => key H.1⟩,
    by simpa only [ne_eq, eq] using c.exists_ne⟩, rfl, fun ⟨C, H⟩ => ⟨C, fun h h0 => (H h h0).mono fun p H z j l => key h0 (H · j l) z⟩,
    fun H u p e => H u p fun z => (eq ..).1 (e z)⟩

end GaussianFoundations.PrimeDivisors
end
end

-- CodesAndCurves/CodesGiveCurves.lean
section
namespace GaussianFoundations

class CodesGiveCurves : Prop where
  out {Z : Flow} {π : Primes Z} {L : Lin} [World L] (c : Code L π) : c.A.Injective →
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (c' : Code L' π) (X : Curve L' Z),
      X.A = c'.A ∧ (c.Lipschitz → c'.Lipschitz ∧ X.Lipschitz)

class RichFamilyGivesCurve : Prop where
  out {Z : Flow} {L : Lin} [World L] {b : Probe.Bounds Z} {A : Z → L.Sub Unit} : Probe.Rich b Neutral A → A.Injective →
    (∀ (u : Z) (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) K, Neutral K →
      rk ((Lin.Sub.pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((Lin.Sub.pi fun k => perm (g k) (A (z k))) ⊓ K)) →
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Keeps ∧ ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧ ∀ [Places L'],
      ∃ X : Curve L' Z, X.A = (fun z => φ (A z)) ∧ (∀ {ι : Type} [Finite ι] {Y : L.Sub ι}, Neutral Y → X.C (φ Y)) ∧ (b.Lipschitz → X.Lipschitz)

end GaussianFoundations
end

-- CodesAndCurves/Points.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set MeasureTheory Places
variable {Z : Flow} {L : Lin} [World L] {b : Bounds Z} {A : Z → L.Sub Unit} {C : Constants L} {D : Class L} {G : Set (Equiv.Perm Site)}

theorem Rich.exists_generic (h : Rich b C.toClass A) (hD : D ≤ Neutral) (cD : D.IsCountable) (cG : G.Countable) :
    ∃ (p : Probe b A) (s : Z), IsGeneric C A D G fun z => p.Y (z * s) := by
  obtain ⟨p, hC, sep⟩ := h.probes
  choose s _ hs using fun i => (p i).exists_centre b.isCompact
  have := cG.to_subtype
  obtain ⟨i, hi⟩ := (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun g : Fin n → G =>
    (eventually_countable_ball (cD (Fin n × Unit))).2 fun K hK => eventually_generic h.1 sep hs (g ·) (hD hK)).exists
  refine ⟨p i, s i, fun z => hC i _, fun n g z K hg hK => ?_⟩
  have := hi n (fun k => ⟨g k, hg k⟩) K hK z
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, rk_pi, Emb.rk_eq, h.rk_eq, (p i).fits.rk_eq] at this
  linarith

variable [Sheaves L] [Places L]

theorem ae_pure_translate (p : Probe b A) (cont : Continuous A) (s : Z) :
    ∀ᵐ v : L.Place, order (p.part univ) v ≠ 0 → ∃ σ, ∀ z, val v (A z) = val v (p.Y (z * σ * s)) :=
  (p.ae_pure cont).mono fun _ h n => have ⟨σ, _, e⟩ := h n; ⟨σ * s⁻¹, by simpa [mul_assoc] using e⟩

theorem frequently_pure (p : Probe b A) (cont : Continuous A) (s : Z) : ∃ᵐ v : L.Place, ∃ σ, ∀ z, val v (A z) = val v (p.Y (z * σ * s)) := by
  refine fun e => one_ne_zero (α := ℝ) ?_
  rw [← p.divisorDegree_part_univ, ← integral_order (p.nonneg _)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [p.ae_pure_translate cont s, e] with v a n using not_not.1 (mt a n)

theorem exists_simple {α : Type} [Nonempty α] (s : Finset α) {V : α → L.Div} (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0) :
    ∃ q : SimpleFunc L.Place α, ∀ a ∈ s, ∀ᵐ v, order (V a) v ≠ 0 → q v = a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.const _ (Classical.arbitrary α), by simp⟩
  | cons a s n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨.piecewise _ (measurable_order (V a) (measurableSet_singleton 0)) q (.const _ a),
      (Finset.forall_mem_cons ..).2 ⟨.of_forall fun v h => by simp [h], fun b m => ?_⟩⟩
    filter_upwards [hq b m, order_inf (p b) (p a), ae_order_sum ∅ p] with v h e z ne
    rw [d (ne_of_mem_of_not_mem m n)] at e
    have : order (V a) v = 0 := by simp only [Finset.sum_empty] at z; grind
    simp [this, h ne]

theorem lipschitzAt {c : Curve L Z} (p : Probe b c.A) (r : rk (c.A 1) = b.rank) (l : b.Lipschitz) (u : Z) : c.LipschitzAt fun z => p.Y (z * u) := by
  obtain ⟨C, H⟩ := p.lipschitz l
  refine ⟨order (p.part univ), order_nonneg _, measurable_order _, integrable_order _, by simp [integral_order (p.nonneg _), p.divisorDegree_part_univ],
    p.ae_pure_translate c.continuous u, C / 2, fun h h0 => ?_⟩
  obtain ⟨s, V, V0, d, sum, H⟩ := H h h0
  obtain ⟨q, hq⟩ := exists_simple s V0 d
  let F τ v a := lenTo (Sheaf.Core.sheaf (c.A 1) ⊔ Sheaf.Core.sheaf (p.Y τ)) v a - rk (c.A 1) * a
  have int τ := integrable_lenTo (Sheaf.Core.sheaf (c.A 1) ⊔ Sheaf.Core.sheaf (p.Y τ)) (integrable_order (V τ))
  have int' τ := (integrable_order (V τ)).const_mul (rk (c.A 1))
  have one τ : ∫ v, F τ v (order (V τ) v) = lenDist (V τ) (c.A 1) (p.Y τ) / 2 := by
    rw [integral_sub (int τ) (int' τ), integral_const_mul, integral_order (V0 τ), lenDist, Places.mul_distAt_eq (V0 τ) (c.bdl 1) (p.fits.bdl τ),
      p.fits.rk_eq, r, lenMod]; ring
  refine ⟨q.map (· / u), (integral_congr_ae (g := fun v => ∑ τ ∈ s, F τ v (order (V τ) v)) ?_).trans_le ?_⟩
  · filter_upwards [(eventually_all_finset s).2 hq, ae_order_sum s V0, order_smul (p.nonneg univ) h0.le] with v hq e e'
    rw [SimpleFunc.map_apply, div_mul_cancel, ← e', ← sum, e]
    have z τ (m : τ ∈ s) (n : τ ≠ q v) : order (V τ) v = 0 := not_not.1 fun h => n (hq τ m h).symm
    by_cases m : q v ∈ s
    · rw [Finset.sum_eq_single_of_mem _ m z, Finset.sum_eq_single_of_mem _ m fun τ m n => by simp [F, z τ m n]]
    · have z τ (h : τ ∈ s) := z τ h (ne_of_mem_of_not_mem h m)
      rw [Finset.sum_eq_zero z, Finset.sum_eq_zero fun τ m => by simp [F, z τ m]]; simp
  · rw [integral_finsetSum (f := fun τ v => F τ v (order (V τ) v)) _ fun τ _ => (int τ).sub (int' τ)]
    simp only [one, ← Finset.sum_div]; linarith

variable (h : Rich b C.toClass A) (inj : A.Injective) (σ : Sections C A)
  (tr : ∀ (u : Z) (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × Unit)), C K →
    rk ((Lin.Sub.pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((Lin.Sub.pi fun k => perm (g k) (A (z k))) ⊓ K))

def Rich.curve (off : ∀ z, On σ.sitesᶜ (A z)) : Curve L Z := ⟨C, A, h.bdl, h.continuous, ⟨_, h.ht_le⟩, inj, tr, σ, off, fun D _ l cD cG =>
  have ⟨p, s, H⟩ := h.exists_generic (D := D) (fun _ _ _ h => C.neutral (l h)) cD cG
  ⟨_, H, frequently_ae_iff.1 (p.frequently_pure h.continuous s)⟩⟩

theorem Rich.lipschitz_curve (off) (lip : b.Lipschitz) : (h.curve inj σ tr off).Lipschitz := Curve.frequently _ fun D _ l cD cG =>
  have ⟨p, s, H⟩ := h.exists_generic (D := D) (fun _ _ _ h => C.neutral (l h)) cD cG
  ⟨_, H, (p.frequently_pure h.continuous s).exists, lipschitzAt (c := h.curve inj σ tr off) p (h.rk_eq 1) lip s⟩

include h inj σ tr in
theorem Rich.exists_curve : ∃ c : Curve L Z, c.C = C ∧ c.A = A ∧ (b.Lipschitz → c.Lipschitz) :=
  have ⟨g, off⟩ := σ.exists_copy b.countable
  ⟨h.curve inj (σ.copy g) tr fun z => On.compl (h.on z) off, rfl, rfl, h.lipschitz_curve _ _ _ _⟩

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/Symmetry/Liouville.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Places Sheaf Probe
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Z : Flow}

section
variable (v : L.Place) (a : ℝ) (X Y K : L.Sub ι)

def locLoss : ℝ := dist X Y - locDist v a X Y

theorem locLoss_nonneg : 0 ≤ locLoss v a X Y := sub_nonneg.2 (locDist_le ..)

theorem locLoss_eq : locLoss v a X Y = 2 * (rk (X ⊔ Y) - locRk v a X Y) := by rw [locLoss, locDist_eq, dist_eq_two_mul_excess, exc]; ring

theorem locLoss_le_add : locLoss v a X K ≤ locLoss v a Y K + 2 * dist Y X := by
  have := locDist_le_add v a Y K X K
  rw [dist_self] at this; unfold locLoss; linarith [dist_triangle_left X K Y]

variable {a} (p : 0 < a)
include p

theorem abs_dist_sub_le : |dist X K - dist Y K| ≤ locDist v a X Y + (locLoss v a X K + locLoss v a Y K) := by
  rw [abs_le, locLoss, locLoss]
  constructor <;> linarith [locDist_triangle v X Y K p, locDist_triangle v Y X K p, locDist_comm v a X Y, locDist_le v a X K, locDist_le v a Y K]

theorem locRk_map_le (f : Mat ι κ) :
    locRk v a (X.map f) (Y.map f) - rk (Y.map f) ≤ locRk v a X Y - rk Y + (rk (X ⊔ ker f) - locRk v a X (ker f)) := by
  induction X using isBundle_induction with | c => apply isClosed_le <;> (have hr := @continuous_rk.{0}; have hl := @continuous_locRk.{0}; have hm := @Lin.Sub.continuous_map; have hc := @Lin.Sub.continuous_comap; fun_prop) | h X x
  induction Y using isBundle_induction with | c => apply isClosed_le <;> (have hr := @continuous_rk.{0}; have hl := @continuous_locRk.{0}; have hm := @Lin.Sub.continuous_map; have hc := @Lin.Sub.continuous_comap; fun_prop) | h Y y
  have le {X : L.Sub ι} (x : Bdl X) : (sheaf X).map f ≤ sheaf (X.map f) := le_sheaf (Bdl.map x) (by simp [x])
  have h₁ := lenTo_sup_sub_le (le x) (sheaf (Y.map f)) v a
  have h₂ := lenTo_sup_sub_le (le y) ((sheaf X).map f) v a
  have h₃ := lenTo_map_le f (le_sup_right : sheaf Y ≤ sheaf X ⊔ sheaf Y) v a
  have h₄ := lenTo_map_le f (le_top : sheaf X ⊔ ker f ≤ ⊤) v a
  rw [sup_comm, sup_comm ((sheaf Y).map f)] at h₂
  rw [Lin.Sub.map_sup] at h₃ h₄
  rw [show (ker f : L.Sheaf ι).map f = ⊥ from le_bot_iff.1 (map_le_iff.2 le_rfl), sup_bot_eq, lenTo_top v p.le, ← sheaf_top,
    ← sheaf_map f (Class.top _), lenTo_sheaf (Bdl.map Bdl.top) v p.le, ← sheaf_ker] at h₄
  have r := rk_comap f (X.map f)
  rw [Lin.Sub.comap_map, excess_of_ge₂ (Lin.Sub.map_mono f le_top)] at r
  refine le_of_mul_le_mul_left ?_ p
  rw [r]
  linarith [mul_locRk v p.le x y, mul_locRk v p.le (Bdl.map (f := f) x) (Bdl.map (f := f) y), mul_locRk v p.le x (Bdl.comap (f := f) Bdl.bot),
    lenTo_sheaf (Bdl.map (f := f) x) v p.le, lenTo_sheaf (Bdl.map (f := f) y) v p.le, lenTo_sheaf y v p.le]

theorem locRk_comap_le (f : Mat κ ι) :
    locRk v a (X.comap f) (Y.comap f) - rk (Y.comap f) ≤ locRk v a X Y - rk Y + (rk (Y ⊔ .map f ⊤) - locRk v a Y (.map f ⊤)) := by
  induction X using isBundle_induction with | c => apply isClosed_le <;> (have hr := @continuous_rk.{0}; have hl := @continuous_locRk.{0}; have hm := @Lin.Sub.continuous_map; have hc := @Lin.Sub.continuous_comap; fun_prop) | h X x
  induction Y using isBundle_induction with | c => apply isClosed_le <;> (have hr := @continuous_rk.{0}; have hl := @continuous_locRk.{0}; have hm := @Lin.Sub.continuous_map; have hc := @Lin.Sub.continuous_comap; fun_prop) | h Y y
  set H := sheaf (X.comap f) ⊔ sheaf (Y.comap f) with e
  have l : H.map f ≤ sheaf X ⊔ sheaf Y := by
    rw [e, sheaf_comap f x, sheaf_comap f y, Lin.Sub.map_sup]; exact sup_le_sup (map_le_iff.2 le_rfl) (map_le_iff.2 le_rfl)
  have h₁ := (lenTo_sup_sub_le (Lin.Sub.map_mono f le_top) (sheaf Y) v a).trans (lenTo_map_le f (le_top : H ≤ ⊤) v a)
  rw [lenTo_top v p.le, ← sheaf_top, ← sheaf_map f (Class.top _), sup_comm] at h₁
  refine le_of_mul_le_mul_left ?_ p
  rw [rk_comap, exc, sup_comm _ Y]
  linarith [mul_locRk v p.le x y, mul_locRk v p.le (Bdl.comap (f := f) x) (Bdl.comap (f := f) y), mul_locRk v p.le y (Bdl.map (f := f) Bdl.top),
    lenTo_mono (sup_le l le_sup_right) v (le_refl a)]

theorem locDist_map_le (f : Mat ι κ) :
    locDist v a (X.map f) (Y.map f) ≤ locDist v a X Y + (locLoss v a X (ker f) + locLoss v a Y (ker f)) := by
  simp only [locDist_eq, locLoss_eq]
  linarith [locRk_map_le v X Y p f, locRk_map_le v Y X p f, locRk_comm v a X Y, locRk_comm v a (X.map f) (Y.map f), locRk_le v a X (ker f),
    locRk_le v a Y (ker f)]

theorem locDist_comap_le (f : Mat κ ι) :
    locDist v a (X.comap f) (Y.comap f) ≤ locDist v a X Y + (locLoss v a X (.map f ⊤) + locLoss v a Y (.map f ⊤)) := by
  simp only [locDist_eq, locLoss_eq]
  linarith [locRk_comap_le v X Y p f, locRk_comap_le v Y X p f, locRk_comm v a X Y, locRk_comm v a (X.comap f) (Y.comap f),
    locRk_le v a X (.map f ⊤), locRk_le v a Y (.map f ⊤)]

end

variable (D : PrimeDivisors L Nat.Primes) {h ε : ℝ} {X K : L.Sub ι}

abbrev depth (x : PrimePlace L) : ℝ := Real.log x.1 / x.1 * order (D.div x.1) x.2

theorem most_depth_pos : ∀ᶠ x in most D, 0 < depth D x := (likely_order_pos.filter_mono most_le_likely).mono fun _ => mul_pos (weight_pos _)

theorem ae_window (ℓ P) : ∀ᵐ x ∂window D ℓ P, Real.log x.1 ∈ Set.Ico P (P + ℓ) ∧ 0 < depth D x := by
  rw [ae_iff, window_apply]
  exact Finset.sum_eq_zero fun p m => mul_eq_zero_of_right _ <| ae_iff.1 <| (ae_order_pos D p).mono fun v h => ⟨mem_primesIn.1 m, mul_pos (weight_pos _) h⟩

theorem window_loss_le (p : 0 < h) (e : 0 < ε) (X K : L.Sub ι) (ℓ P) : window D ℓ P {x | ε ≤ locLoss x.2 (h * depth D x) X K} ≤
    .ofReal ((∑ q ∈ primesIn ℓ P, loss ((h * (Real.log q / q)) • D.div q) X K) / (h * ε)) := by
  rw [window_apply, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun q _ =>
    div_nonneg (loss_nonneg (smul_nonneg (mul_pos p (weight_pos q)).le (D.div_nonneg q)) ..) (by positivity)]
  refine Finset.sum_le_sum fun q _ => ?_
  have w := weight_pos q
  simp only [depth, Set.mem_ofPred_eq, ← mul_assoc]
  generalize Real.log q / q = t at w
  have m := (measurable_order (D.div q)).const_mul (h * t)
  have i : Integrable (fun v => locDist v (h * t * order (D.div q) v) X K) (placesOver D q) :=
    .of_bound (measurable_locDist X K measurable_id m).aestronglyMeasurable _
      (.of_forall fun _ => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))
  grw [placesOver_lt_le (f := fun v => locLoss v (h * t * order (D.div q) v) X K) ((integrable_const _).sub i) (fun _ => locLoss_nonneg ..) e,
    ← ENNReal.ofReal_mul w.le]
  simp only [locLoss]
  rw [integral_sub (integrable_const _) i, integral_const, integral_placesOver, integral_locDist_mul _ _ (D.div_nonneg q) (mul_pos p w)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp [loss, lenDist, D.divisorDegree_div]; field_simp

theorem tendsto_most {f : PrimePlace L → ℝ} (n : ∀ x, 0 ≤ f x) (H : ∀ ε > 0, ∀ ℓ, Tendsto (fun P => window D ℓ P {x | 5 * ε ≤ f x}) atTop (𝓝 0)) :
    Tendsto f (most D) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun x => l.trans_le (n x), fun ε e => most_iff.1 fun ℓ => by
    simpa [mul_div_cancel₀] using H (ε / 5) (by positivity) ℓ⟩

theorem tendsto_loss (p : 0 < h) (X) (k : Bdl K) : Tendsto (fun x : PrimePlace L => locLoss x.2 (h * depth D x) X K) (most D) (𝓝 0) := by
  refine tendsto_most D (fun _ => locLoss_nonneg ..) fun ε e ℓ => ?_
  obtain ⟨Y, y, d⟩ := Degrees.dense.exists_dist_lt X e
  have s := ((separate_primes D).smul fun q => (mul_pos p (weight_pos q)).le).summable y k
  have t : Tendsto (fun P => ∑ q ∈ primesIn ℓ P, loss ((h * (Real.log q / q)) • D.div q) Y K) atTop (𝓝 0) := fun U u =>
    have ⟨t, H⟩ := s.vanishing u
    (eventually_primesIn t.eventually_cofinite_notMem ℓ).mono fun P m => H _ (Finset.disjoint_left.2 m)
  refine tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (t.div_const (h * ε))) fun P => le_trans ?_ (window_loss_le D p e Y K ℓ P)
  apply measure_mono
  intro x l
  change 5 * ε ≤ _ at l
  change ε ≤ _; linarith [locLoss_le_add x.2 (h * depth D x) X Y K, dist_comm X Y]

theorem tendsto_loss_low {A : Z → L.Sub ι} (c : UniformContinuous A) (cheap : SubspaceFamilyCondition A) (p : 0 < h) (k : Neutral K) (θ : Classes D Z) (z) :
    Tendsto (fun x : PrimePlace L => locLoss x.2 (h * depth D x) (A (z * (θ.cls x)⁻¹)) K) (most D) (𝓝 0) := by
  refine tendsto_most D (fun _ => locLoss_nonneg ..) fun ε e ℓ => ?_
  obtain ⟨δ, d, hδ⟩ := Metric.uniformContinuous_iff.1 c ε e
  obtain ⟨q, s, hq⟩ := exists_cells (Z.isCompact_setOf_pos_mem_Icc (-ℓ) 0) d
  obtain ⟨C, H⟩ := cheap ε e
  choose Y y near low using fun σ P => H (z * σ * Z.real (-P))
  have t σ : Tendsto (fun P => window D ℓ P {x | ε ≤ locLoss x.2 (h * depth D x) (Y σ P) K}) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * Z.exp (z * σ))).const_mul 2).div_const (h * ε))
    refine tendsto_nhds_bot_mono' (by simpa only [mul_zero, zero_div, ENNReal.ofReal_zero, bot_eq_zero] using this) fun P => ?_
    grw [window_loss_le D p e, ((separate_primes D).smul fun q => (mul_pos p (weight_pos q)).le).sum_loss_le (y σ P) k.1, low, k.2]
    simp [mul_assoc]
  refine tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum s fun σ _ => t σ) fun P =>
    (measure_mono_ae ?_).trans (measure_biUnion_finset_le s _)
  filter_upwards [ae_window D ℓ P] with x ⟨m, _⟩ (l : 5 * ε ≤ _)
  obtain ⟨hs, -, d⟩ := hq ((θ.cls x)⁻¹ * Z.real P) (by simp [θ.pos_cls]; constructor <;> linarith [m.1, m.2])
  generalize q _ = σ at hs d
  have := @hδ (z * (θ.cls x)⁻¹) (z * σ * Z.real (-P)) (by rw [← dist_mul_right _ _ (Z.real P)]; simpa [Z.real_neg, mul_assoc] using d)
  refine Set.mem_biUnion hs (?_ : ε ≤ _)
  linarith [locLoss_le_add x.2 (h * depth D x) (A (z * (θ.cls x)⁻¹)) (Y σ P) K, near σ P,
    dist_triangle_right (Y σ P) (A (z * (θ.cls x)⁻¹)) (A (z * σ * Z.real (-P)))]

end GaussianFoundations.Integers.Symmetry
end
end

-- CodesAndCurves/Symmetry/CodeOperations.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology MeasureTheory Places Galois Symmetry
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {Z Z' : Flow} {D : PrimeDivisors L Nat.Primes}
  {θ : Classes D Z} {θ' : Classes D Z'} {A A' : Z → L.Sub ι} {B : Z → L.Sub κ} {K : L.Sub ι} {h ε : ℝ}

namespace Symmetry

theorem window_le_of_most {ℓ} {S T : Set (PrimePlace L)} (e : 0 < ε) (H : ∀ᶠ P in atTop, window D ℓ P S ≤ .ofReal (ε / 2))
    (m : ∀ᶠ x in most D, x ∈ T → x ∈ S) : ∀ᶠ P in atTop, window D ℓ P T ≤ .ofReal ε := by
  filter_upwards [H, ENNReal.tendsto_nhds_zero.1 (most_iff.2 m ℓ) (.ofReal (ε / 2)) (by simpa)] with P a b
  rw [← add_halves ε, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono fun x => by simp; tauto).trans ((measure_union_le ..).trans (add_le_add a b))

theorem thickDist_mono (x : PrimePlace L) (X Y : L.Sub ι) (l : h ≤ ε) : thickDist D x h X Y ≤ thickDist D x ε X Y :=
  monotone_locDist _ X Y (mul_le_mul_of_nonneg_right l (mul_nonneg (weight_pos _).le (order_nonneg ..)))

structure Moved (θ : Classes D Z) (i : Z' →ₜ* Z) (θ' : Classes D Z') : Prop where
  pos (u) : Z.pos (i u) = Z'.pos u
  givenSet : θ'.givenSet = θ.givenSet
  length : θ'.length = θ.length
  near : ∀ ε > 0, ∀ᶠ x in most D, x ∈ θ.givenSet → dist (i (θ'.cls x)) (θ.cls x) < ε

theorem Moved.exp {i} (m : Moved θ i θ') (u) : Z.exp (i u) = Z'.exp u := congrArg Real.exp (m.pos u)

theorem Moved.thickDist_le {i} (m : Moved θ i θ') (c : UniformContinuous A) (e : 0 < ε) : ∀ᶠ x in most D, x ∈ θ.givenSet → ∀ h X z u,
    thickDist D x h X (A (z * i (u * (θ'.cls x)⁻¹))) ≤ thickDist D x h X (A (z * i u * (θ.cls x)⁻¹)) + ε := by
  obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 c ε e
  filter_upwards [m.near δ d] with x l g h X z u
  refine (locDist_le_add _ _ _ _ X _).trans (add_le_add le_rfl ?_)
  rw [dist_self, zero_add]; exact (H (by simpa [mul_assoc] using l g)).le

end Symmetry

namespace Classes.IsCode

theorem tendsto_loss (c : θ.IsCode A) (p : 0 < h) (k : Neutral K) (z) : Tendsto (fun x : PrimePlace L =>
    locLoss x.2 (h * depth D x) (A z) K + locLoss x.2 (h * depth D x) (A (z * (θ.cls x)⁻¹)) K) (most D) (𝓝 0) := by
  simpa using (Symmetry.tendsto_loss D p (A z) k.1).add (tendsto_loss_low D c.1 c.cheap p k θ z)

theorem op (c : θ.IsCode A) (F : L.Sub ι → L.Sub κ) (d : ∀ X Y, dist (F X) (F Y) ≤ dist X Y) (b : ∀ X, Bdl X → Bdl (F X) ∧ ht (F X) ≤ ht X)
    (k : Neutral K) (l : ∀ v X Y, ∀ a > 0, locDist v a (F X) (F Y) ≤ locDist v a X Y + (locLoss v a X K + locLoss v a Y K)) :
    θ.IsCode fun z => F (A z) := by
  refine ⟨(LipschitzWith.mk_one d).uniformContinuous.comp c.1, fun ε e => (c.cheap ε e).imp fun C H z =>
    have ⟨X, x, n, t⟩ := H z; ⟨F X, (b X x).1, (d ..).trans n, (b X x).2.trans t⟩, fun ε e => ?_⟩
  obtain ⟨h, p, H⟩ := c.crosses _ (half_pos e)
  refine ⟨h, p, fun z => window_le_of_most e (H z) ?_⟩
  have p := mul_pos p (Z.exp_pos z)
  filter_upwards [most_depth_pos D, (c.tendsto_loss p k z).eventually_le_const (half_pos e)] with x q s ⟨g, m⟩
  exact ⟨g, by unfold thickDist at *; linarith [l x.2 (A z) (A (z * (θ.cls x)⁻¹)) _ (mul_pos p q)]⟩

protected theorem map (c : θ.IsCode A) (f : Mat ι κ) : θ.IsCode fun z => (A z).map f :=
  c.op _ (dist_map_le f) (fun _ x => ⟨Bdl.map x, ht_map_le f x⟩) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun v X Y _ p => locDist_map_le v X Y p f

protected theorem comap (c : θ.IsCode A) (f : Mat κ ι) : θ.IsCode fun z => (A z).comap f :=
  c.op _ (dist_comap_le f) (fun _ x => ⟨Bdl.comap x, ht_comap_le f x⟩) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun v X Y _ p => locDist_comap_le v X Y p f

protected theorem perm (c : θ.IsCode A) (g) : θ.IsCode fun z => perm g (A z) :=
  c.op (perm g ·) (by simp) (by simp +contextual [ht_perm]) (Class.top _) (by simp [add_nonneg, locLoss_nonneg])

theorem const (k : Neutral K) : θ.IsCode fun _ => K :=
  ⟨uniformContinuous_const, fun ε e => ⟨0, fun _ => ⟨K, k.1, by simp [e.le, k.2]⟩⟩, fun ε e => ⟨1, one_pos, fun z => .of_forall fun P => by
    simp [thickDist, fun v a => ((locDist_le v a K K).trans ((dist_self K).trans_le e.le)).not_gt]⟩⟩

protected theorem prod (c : θ.IsCode A) (c' : θ.IsCode B) : θ.IsCode fun z => (A z).prod (B z) := by
  refine ⟨Metric.uniformContinuous_iff.2 fun ε e => ?_, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 (c.1.prodMk c'.1) _ (half_pos e)
    exact ⟨δ, d, fun z z' l => by have := max_lt_iff.1 (H l); rw [dist_prod]; linarith [this.1, this.2]⟩
  · obtain ⟨C, H⟩ := c.cheap _ (half_pos e)
    obtain ⟨C', H'⟩ := c'.cheap _ (half_pos e)
    refine ⟨C + C', fun z => ?_⟩
    obtain ⟨X, x, _, _⟩ := H z
    obtain ⟨Y, y, _, _⟩ := H' z
    exact ⟨X.prod Y, Bdl.prod x y, by rw [dist_prod]; linarith, by rw [ht_prod x y]; linarith⟩
  · obtain ⟨h, p, H⟩ := c.crosses _ (half_pos e)
    obtain ⟨h', p', H'⟩ := c'.crosses _ (half_pos e)
    refine ⟨min h h', lt_min p p', fun z => ?_⟩
    filter_upwards [H z, H' z] with P a b
    have s := (measure_union_le ..).trans (add_le_add a b)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at s
    refine s.trans' (measure_mono ?_)
    rintro x ⟨g, m⟩
    have := m.trans_le <| (locDist_prod ..).trans_le <| add_le_add (thickDist_mono (D := D) x _ _ (mul_le_mul_of_nonneg_right (min_le_left h h')
      (Z.exp_pos z).le)) (thickDist_mono (D := D) x _ _ (mul_le_mul_of_nonneg_right (min_le_right h h') (Z.exp_pos z).le))
    simp only [Set.mem_union, Set.mem_ofPred_eq, g, true_and]
    by_contra! n; linarith [n.1, n.2]

protected theorem inf (c : θ.IsCode A) (c' : θ.IsCode A') : θ.IsCode fun z => A z ⊓ A' z := by
  have := (c.prod c').comap (.pair (1 : Mat ι ι) 1)
  convert this using 2; apply GaussianFoundations.Lin.Sub.ext; intro; simp

protected theorem pi {A : α → Z → L.Sub ι} (c : ∀ a, θ.IsCode (A a)) : θ.IsCode fun z => pi fun a => A a z := by
  suffices ∀ s : Finset α, θ.IsCode fun z => s.inf fun a => (A a z).comap (.pull (a, ·)) from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact const (Class.top _)
  | cons a s _ ih => simpa only [Finset.inf_cons] using ((c a).comap _).inf ih

theorem of_near (H : ∀ ε > 0, ∃ A', θ.IsCode A' ∧ ∀ z, dist (A z) (A' z) ≤ ε) : θ.IsCode A := by
  refine ⟨Metric.uniformContinuous_iff.2 fun ε e => ?_, fun ε e => ?_, fun ε e => ?_⟩ <;> obtain ⟨A', c, d⟩ := H (ε / 4) (by positivity)
  · obtain ⟨δ, p, H⟩ := Metric.uniformContinuous_iff.1 c.1 _ (half_pos e)
    exact ⟨δ, p, fun z z' l => by linarith [H l, d z, d z', dist_triangle4_right (A z) (A z') (A' z) (A' z')]⟩
  · refine (c.cheap _ (half_pos e)).imp fun C H z => (H z).imp fun X ⟨x, l, t⟩ => ⟨x, ?_, t⟩
    linarith [d z, dist_triangle_right X (A z) (A' z)]
  · obtain ⟨h, p, H⟩ := c.crosses _ (half_pos e)
    refine ⟨h, p, fun z => window_le_of_most e (H z) (.of_forall fun x ⟨g, m⟩ => ⟨g, ?_⟩)⟩
    unfold thickDist; linarith [m.trans_le (locDist_le_add _ _ _ _ (A' z) (A' (z * (θ.cls x)⁻¹))), d z, d (z * (θ.cls x)⁻¹)]

theorem moved (c : θ.IsCode A) {i} (m : Moved θ i θ') (z) : θ'.IsCode fun u => A (z * i u) := by
  refine ⟨c.1.comp ((uniformContinuous_monoidHom_of_continuous (f := i) i.continuous).const_mul z), fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨C, H⟩ := c.cheap ε e
    exact ⟨C * Z.exp z, fun u => by simpa [m.exp, mul_assoc] using H (z * i u)⟩
  · obtain ⟨h, p, H⟩ := c.crosses _ (half_pos e)
    rw [m.givenSet, m.length]
    refine ⟨h * Z.exp z, mul_pos p (Z.exp_pos z), fun u => window_le_of_most e (H (z * i u)) ?_⟩
    filter_upwards [m.thickDist_le c.1 (half_pos e)] with x l ⟨g, k⟩
    exact ⟨g, by rw [Z.exp_mul, m.exp, ← mul_assoc]; linarith [k.trans_le (l g ..)]⟩

theorem translate (c : θ.IsCode A) (z) : θ.IsCode fun u => A (z * u) :=
  c.moved (i := .id Z) ⟨fun _ => rfl, rfl, rfl, fun ε e => .of_forall fun _ _ => (dist_self _).trans_lt e⟩ z

end Classes.IsCode

def Acts.codes {F : SubField L} (ρ : Acts Z F) (θ : Classes D Z) : SubField L where
  __ := F.toClass.sep (fun X => θ.IsCode fun u => ρ u X) (by simpa using .const (Class.top _))
    (fun X Y x y c c' => by simpa only [(ρ _).map_inf x y] using c.inf c') (fun f X x c => by simpa only [(ρ _).map_map f x] using c.map f)
    fun f X x c => by simpa only [(ρ _).map_comap f x] using c.comap f
  closed ι _ := closure_subset_iff_isClosed.1 fun X h =>
    have x : F X := by
      refine closure_minimal ?_ (F.closed ι) h
      exact fun _ a => a.1
    ⟨x, .of_near fun ε e =>
      have ⟨Y, ⟨y, c⟩, d⟩ := (Metric.mem_closure_iff (s := {Y | F Y ∧ θ.IsCode fun u => ρ u Y})).1 h ε e
      ⟨_, c, fun u => ((ρ u).dist_eq x y).trans_le d.le⟩⟩
  perm_mem g X h := ⟨F.perm_mem g h.1, by simpa only [(ρ _).map_perm g h.1] using h.2.perm g⟩

theorem Acts.isCode {I : Type} {A : I → L.Sub ι} {F : SubField L} (ρ : Acts Z F) (h : ∀ z, F (A z) ∧ θ.IsCode fun u => ρ u (A z)) {B : L.Sub κ}
    (b : fieldOf A B) : θ.IsCode fun u => ρ u B :=
  (fieldOf_le (F := ρ.codes θ) |>.2 ⟨fun _ _ X n => ⟨ρ.constants_le n, by simpa only [ρ.const _ n] using .const n⟩, h⟩ b).2

end GaussianFoundations.Integers
end
end

-- CodesAndCurves/Symmetry/Weights.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology MeasureTheory Set Symmetry
open scoped ENNReal

theorem Symmetry.sum_short [PrimeNumbers] {η : ℝ} (e : 0 < η) : ∀ᶠ P in atTop, ∑ p ∈ primesIn η P, Real.log p / p ≤ 5 * η := by
  let f : ContDiffBump (0 : ℝ) := ⟨η, 2 * η, e, by linarith⟩
  have l : ∫ t, f t < 5 * η := (f.integral_le_measure_closedBall _).trans_lt (by rw [Real.volume_real_closedBall f.rOut_pos.le]; simp only [f]; linarith)
  filter_upwards [(PrimeNumbers.out f f.continuous f.hasCompactSupport).eventually_le_const l] with P h
  have s : Summable fun p : Nat.Primes => Real.log p / p * f (Real.log p - P) := summable_of_ne_finset_zero (s := primesIn (4 * η) (P - 2 * η)) fun p m => by
    rw [f.zero_of_le_dist, mul_zero]
    contrapose! m
    simp only [f, Real.dist_0_eq_abs, abs_lt] at m
    exact mem_primesIn.2 ⟨by linarith, by linarith⟩
  refine le_trans (Finset.sum_le_sum fun p m => ?_) ((s.sum_le_tsum _ fun p _ => mul_nonneg (weight_pos p).le f.nonneg).trans h)
  obtain ⟨a, b⟩ := mem_primesIn.1 m
  rw [f.one_of_mem_closedBall (by simp only [f, Real.closedBall_eq_Icc]; constructor <;> linarith), mul_one]

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Z : Flow} {D : PrimeDivisors L Nat.Primes} {ℓ : ℝ} {S : Set (PrimePlace L)}

namespace Symmetry

def weights (D : PrimeDivisors L Nat.Primes) : Measure (PrimePlace L) :=
  .sum fun p : Nat.Primes => ENNReal.ofReal (Real.log p / p) • (placesOver D p).map (Prod.mk p)

theorem window_eq (ℓ P S) : window D ℓ P S = weights D {x ∈ S | Real.log x.1 ∈ Ico P (P + ℓ)} := by
  rw [window_apply, weights, Measure.sum_apply_of_countable, sum_eq_tsum_indicator]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]
  by_cases m : Real.log p ∈ Ico P (P + ℓ) <;> simp [-mem_Ico, m]

theorem most_of_window (p : 0 < ℓ) (H : ∀ ε > 0, ∀ᶠ P in atTop, window D ℓ P S ≤ .ofReal ε) : ∀ᶠ x in most D, x ∉ S := by
  have t : Tendsto (window D ℓ · S) atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε e =>
    have ⟨r, _, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
    (H r (by simpa using a)).mono fun _ h => h.trans b.le
  have t (n : ℕ) : Tendsto (window D (n • ℓ) · S) atTop (𝓝 0) := by
    induction n with
    | zero => simp [window_eq]
    | succ n ih =>
      refine tendsto_nhds_bot_mono' (by simpa only [add_zero, bot_eq_zero] using t.add (ih.comp (tendsto_atTop_add_const_right _ ℓ tendsto_id))) fun P => ?_
      simp only [window_eq, Function.comp, succ_nsmul]
      exact (measure_mono (by grind)).trans (measure_union_le ..)
  refine most_iff.1 fun ℓ' => ?_
  obtain ⟨n, l⟩ := exists_lt_nsmul p ℓ'
  exact tendsto_nhds_bot_mono' (t n) fun P => by simp only [window_eq]; exact measure_mono (by grind)

theorem tendsto_log_most : Tendsto (fun x : PrimePlace L => Real.log x.1) (most D) atTop := fun _ h =>
  most_le_likely (likely_of_ae ((tendsto_log_prime.eventually h).mono fun _ m => .of_forall fun _ => m))

end Symmetry

namespace Classes
variable (θ : Classes D Z)

theorem length_pos : 0 < θ.length := by
  obtain ⟨c, p, h⟩ := θ.heavy
  obtain ⟨P, h⟩ := h.exists
  by_contra n
  exact p.not_ge (h.trans (by simp [window_eq, -mem_Ico, n]))

instance : (most D ⊓ 𝓟 θ.givenSet).NeBot := frequently_mem_iff_neBot.1 fun h => by
  obtain ⟨c, p, k⟩ := θ.heavy
  exact p.not_ge (ge_of_tendsto (by simpa using most_iff.2 h θ.length) k)

theorem exists_gap [PrimeNumbers] {δ : ℝ} (d : 0 < δ) :
    ∃ η > 0, ∃ᶠ x in (most D ⊓ 𝓟 θ.givenSet) ×ˢ (most D ⊓ 𝓟 θ.givenSet), Real.log x.2.1 - Real.log x.1.1 ∈ Icc η δ := by
  by_contra! n
  refine frequently_mem_iff_neBot.2 (inferInstance : (most D ⊓ 𝓟 θ.givenSet).NeBot) (most_of_window d fun ε e => ?_)
  obtain ⟨U, u, H⟩ := mem_prod_self_iff.1 (n (ε / 20) (by positivity))
  obtain ⟨P₀, short⟩ := eventually_atTop.1 (sum_short (η := ε / 10) (by positivity))
  refine window_le_of_most e ((eventually_ge_atTop (P₀ + ε)).mono fun P l => ?_) (mem_inf_principal.1 u)
  rw [window_eq]
  obtain h | ⟨x, m, a, b⟩ := eq_empty_or_nonempty {x ∈ U | Real.log x.1 ∈ Ico P (P + δ)}
  · rw [h]; simp
  trans window D (ε / 10) (Real.log x.1 - ε / 20) univ
  · rw [window_eq]
    refine measure_mono fun y ⟨m', a', b'⟩ => ⟨trivial, not_lt.1 fun l => H (mk_mem_prod m' m) ?_, not_le.1 fun l => H (mk_mem_prod m m') ?_⟩ <;>
      constructor <;> linarith
  · simp only [window_apply, mem_univ, ofPred_true, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le]
    exact ENNReal.ofReal_le_ofReal ((short _ (by linarith)).trans (by linarith))

theorem IsCode.tendsto_dist {θ : Classes D Z} {A : Z → L.Sub ι} {K} (c : θ.IsCode A) (k : Neutral K) :
    Tendsto (fun x => dist (A (θ.cls x)⁻¹) K) (most D ⊓ 𝓟 θ.givenSet) (𝓝 (dist (A 1) K)) := by
  refine Metric.tendsto_nhds.2 fun δ d => eventually_inf_principal.2 <|
    (most_of_window (S := {x ∈ θ.givenSet | δ ≤ dist (dist (A (θ.cls x)⁻¹) K) (dist (A 1) K)}) θ.length_pos fun ε e => ?_).mono (by simp)
  obtain ⟨h, p, H⟩ := c.crosses (min (δ / 2) (ε / 2)) (by positivity)
  refine window_le_of_most e ((H 1).mono fun _ l => l.trans (ENNReal.ofReal_le_ofReal (min_le_right ..))) ?_
  filter_upwards [most_depth_pos D, (c.tendsto_loss p k 1).eventually_lt_const (half_pos d)] with x q s ⟨g, m⟩
  refine ⟨g, min_lt_of_left_lt ?_⟩
  rw [dist_comm, Real.dist_eq] at m
  simp only [thickDist, Z.exp_one, one_mul, mul_one] at s ⊢
  linarith [Symmetry.abs_dist_sub_le x.2 (A 1) (A (θ.cls x)⁻¹) K (mul_pos p q)]

end Classes
end GaussianFoundations.Integers
end
end

-- CodesAndCurves/Divisors/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology MeasureTheory Sheaf Places

abbrev visible (L : Lin) [World L] [Sheaves L] [Places L] : MeasurableSpace L.Place := .generateFrom
  {E | MeasurableSet E ∧ ∃ (ι : Type) (_ : Finite ι) (F : L.Sheaf ι) (V : L.Div) (t : ℝ), 0 ≤ V ∧ ∀ᵐ v, v ∈ E ↔ t < tail F v (order V v)}

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

abbrev Visible (E : Set L.Place) : Prop := MeasurableSet[visible L] E

structure Cuts (L L' : Lin) [World L] [Sheaves L] [Places L] [World L'] where
  φ : Ext L L'
  surjective {ι : Type} [Finite ι] (Y : L'.Sub ι) : ∃ X, φ X = Y
  conservative : φ.Conservative
  hasSwaps : (Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps
  cut : L.Div → Set L.Place → L'.Div
  nonneg {V} (E) : 0 ≤ V → 0 ≤ cut V E
  divisorDegree_cut {V E} : 0 ≤ V → Visible E → ddeg (cut V E) = ∫ v in E, order V v
  cut_smul (t : ℝ) (V E) : cut (t • V) E = t • cut V E
  cut_inf {V V' E E'} : 0 ≤ V → 0 ≤ V' → V ⊓ V' = 0 ∨ Disjoint E E' → cut V E ⊓ cut V' E' = 0
  lenAt_cut {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} {V E} : 0 ≤ V → Visible E → Bdl X →
    lenAt (cut V E) f (φ X) = lenMod (E.indicator (order V)) ((sheaf X).map f)

structure Spread (b : Bounds Z) (A : Z → L.Sub Unit) (α : Type) where
  s : ℝ → Finset α
  V : ℝ → α → L.Div
  givenSet : ℝ → α → Set L.Place
  offset : ℝ → α → L.Place → Z
  nonneg (P a) : 0 ≤ V P a
  inf (P P') {a a'} : a ≠ a' → V P a ⊓ V P' a' = 0
  measurableSet (P a) : MeasurableSet (givenSet P a)
  measurable (P a) : Measurable (offset P a)
  mem {P a} (v) : a ∈ s P → offset P a v ∈ b.offsets
  disjoint : ∃ R, ∀ P, ∀ P' ≥ P + R, Disjoint (s P) (s P')
  small : Tendsto (fun P => ∑ a ∈ s P, ddeg (V P a) ^ 2) atTop (𝓝 0)
  mass : ∀ᶠ P in atTop, ∑ a ∈ s P, ∫ v in givenSet P a, order (V P a) v = 1
  crosses : ∀ ε > 0, ∀ z, ∀ η > ε, ∀ᶠ P in atTop, ∑ a ∈ s P, ∫ v in givenSet P a, order (V P a) v *
    Integers.locDist v (b.depth ε * Z.exp z * order (V P a) v) (A z) (A (z * offset P a v * Z.real (-P))) ≤ η

class HasCuts : Prop where
  out (L : Lin) [World L] [Sheaves L] [Places L] : ∃ (L' : Lin) (_ : World L'), Nonempty (Cuts L L')
  windows {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] (c : Cuts L L') {Z : Flow} {b : Bounds Z} {A : Z → L.Sub Unit} {α : Type} :
    b.Fits b.height A → Spread b A α → Nonempty (Windows b fun z => c.φ (A z))

end GaussianFoundations.Probe
end
end

-- Sheaves/Reduction/Basic.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Reduction
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {U V V' : L.Div} {N X X' : L.Sub ι} {Y Y' : L.Sub κ} {Q Q' : L.Sub Unit}
  {R : L.Sub (ι ⊕ κ)} {f : Mat ι κ} {S : Set Site} {D : ι → L.Div} {E : κ → L.Div}

namespace Reduction

private theorem lenAt_eq_vol {g : Mat (ι ⊕ κ) ι} (l : ∀ i, D i ≤ 0) (i : f.Integral D fun _ => -V)
    (j : g.Integral (Sum.elim (fun _ => 0) fun _ => -V) D) (e : ∀ x : ι → L.M, g.app (Sum.elim x (f.app x)) = x) :
    ∀ X : L.Sub ι, lenAt V f X = -vol D X := eq_of_eq_on_bundle₂ (c := continuous_lenAt _ _) (c' := (continuous_vol D).neg) fun X h => by
  have := deg_map_eq (X := X.map (.pair (1 : Mat ι ι) f)) (Mat.Integral.fst.pair j) (Mat.Integral.fst.pair (i.comp .snd)) (Bdl.map h)
    (by simp [e])
  rw [show (X.map (.pair (1 : Mat ι ι) f)).map (.pair .fst g) = X.map (.pair (1 : Mat ι ι) 1) by apply GaussianFoundations.Lin.Sub.ext; intro; simp [e], deg_diag _ _ h,
    inf_eq_right.2 l, deg, deg, ht_map_eq .fst h (by simp)] at this
  unfold lenAt; linarith

theorem lenAt_fst (p : 0 ≤ V) (R : L.Sub (ι ⊕ κ)) : lenAt V .fst R = -vol (Sum.elim (fun _ => -V) fun _ => 0) R :=
  lenAt_eq_vol (g := .pull (Sum.elim .inr fun k => .inl (.inr k))) (by simp [p]) .fst (.pull (by simp)) (by simp [funext_iff]) R

theorem lenAt_snd (p : 0 ≤ V) (R : L.Sub (ι ⊕ κ)) : lenAt V .snd R = -vol (Sum.elim (fun _ => 0) fun _ => -V) R :=
  lenAt_eq_vol (g := .pull (Sum.elim (fun i => .inl (.inl i)) .inr)) (by simp [p]) .snd (.pull (by simp)) (by simp [funext_iff]) R

variable {u : (ι → L.M) → κ → L.M}

private theorem deg_graph_eq (g : ∀ x y, R.Rel x y ↔ u x = y) (b : Bdl R) (d : deg (Sum.elim D E) R = deg D ⊤) {A B : L.Div}
    (hD : ∀ i, A ≤ D i) (hE : ∀ k, E k ≤ B) : deg (Sum.elim (fun _ => A) fun _ => B) R = Nat.card ι * ddeg A := by
  have h1 := deg_le_map (.fst (D := fun _ => A) (E := fun _ => B)) b fun x m e => by
    have e : (fun i => x (.inl i)) = 0 := by simpa using e
    have := ((g ..).1 (e ▸ mem_iff_rel.1 m)).symm.trans ((g 0 0).1 .zero)
    ext (i | k); exacts [congrFun e i, congrFun this k]
  have h2 := deg_mono (D := Sum.elim (fun _ => A) E) (D' := Sum.elim (fun _ => A) fun _ => B) (by simp [hE]) R
  have h3 := vol_sub_mono (D := Sum.elim (fun _ => A) E) (D' := Sum.elim D E) (by simp [hD]) (le_top (a := R))
  rw [← prod_top, vol_prod, vol_prod] at h3
  rw [graph_map_fst g] at h1
  simp only [deg, vol_const, rk_top, ht_top] at *; linarith

theorem vol_graph_eq (g : ∀ x y, R.Rel x y ↔ u x = y) (b : Bdl R) (d : deg (Sum.elim D E) R = deg D ⊤) (dis : U ⊓ V = 0) {C C' : L.Div}
    (hD : ∀ i, -U ≤ D i) (hE : ∀ k, E k ≤ U + C) (l : C ≤ C') (c : |C| ≤ V) (c' : |C'| ≤ V) :
    vol (Sum.elim (fun _ => 0) fun _ => C) R = vol (Sum.elim (fun _ => 0) fun _ => C') R := by
  obtain ⟨p, q⟩ := le_inf_iff.1 dis.ge
  have e {C} (c : |C| ≤ V) : vol (Sum.elim (fun _ => -U) fun _ => U + C) R =
      vol (Sum.elim (fun _ => -U) fun _ => U) R + vol (Sum.elim (fun _ => 0) fun _ => C) R := by
    rw [← vol_add_of_disjoint (by simp [abs_of_nonneg p]) (by simp [q, c]) dis]; congr 1; ext1 (_ | _) <;> simp
  have h := deg_graph_eq g b d hD hE
  have h' := deg_graph_eq g b d hD fun k => (hE k).trans (add_le_add le_rfl l)
  rw [deg, e ‹_›] at h h'; linarith

end Reduction

variable [Reductions L]

theorem mul_rk_map_red (p : 0 ≤ V) (f : Mat ι κ) (X : L.Sub ι) : ddeg V * rk ((red V X).map f) = lenAt V f X := by
  obtain e | q := (divisor_degree_nonneg p).eq_or_lt
  · have := lenAt_le f X p
    rw [← e] at this ⊢; linarith [lenAt_nonneg f X p]
  · rw [rk_map_red ⟨p, q⟩, mul_div_cancel₀ _ q.ne']

theorem mul_distAt_eq (p : 0 ≤ V) (X X' : L.Sub ι) : ddeg V * distAt V X X' = ddeg V * dist (red V X) (red V X') := by
  rw [mul_distAt _ _ p, ← mul_rk_map_red p, Lax.map_prod, ← Lin.Sub.sup_eq_map, rk_sup_eq_dist]; simp; ring

theorem mul_distAt_nonneg (p : 0 ≤ V) (X X' : L.Sub ι) : 0 ≤ ddeg V * distAt V X X' :=
  mul_distAt_eq p X X' ▸ mul_nonneg (divisor_degree_nonneg p) dist_nonneg

theorem mul_distAt_mono (p : 0 ≤ V) (h : V ≤ V') (X X' : L.Sub ι) : ddeg V * distAt V X X' ≤ ddeg V' * distAt V' X X' := by
  have := le_mul_distAt_add X X' p (sub_nonneg.2 h)
  rw [add_sub_cancel] at this; linarith [mul_distAt_nonneg (sub_nonneg.2 h) X X']

theorem rk_inf_red (p : PosDiv V) (X X' : L.Sub ι) : rk (red V X ⊓ red V X') = rk (X ⊓ X') + (dist X X' - distAt V X X') / 2 := by
  rw [distAt_eq p, rk_inf_eq_dist, rk_inf_eq_dist]; simp; ring

theorem keeps_red (h : PosDiv V → ddeg V * rk (X.map f) ≤ lenAt V f X) : Keeps (red V) f X := by
  by_cases p : PosDiv V
  · rw [Keeps, rk_map_red p, le_div_iff₀' p.pos]; exact h p
  · exact (rk_map_red_of_not p f X).ge

theorem Neutral.keeps (h : Neutral N) (V : L.Div) (f : Mat ι κ) : Keeps (red V) f N := keeps_red fun p => (lenAt_neutral f p.nonneg h).ge

theorem red_map (f : Mat ι κ) (h : Neutral X) : red V (X.map f) = (red V X).map f := (Neutral.keeps h V f).map_eq

theorem red_sup (h : Neutral X) (h' : Neutral X') : red V (X ⊔ X') = red V X ⊔ red V X' := by
  simp [Lin.Sub.sup_eq_map, red_map _ (Neutral.prod h h')]

theorem red_inf_comap (f : Mat ι κ) (h : Neutral X) (h' : Neutral Y) : red V (X ⊓ Y.comap f) = red V X ⊓ (red V Y).comap f := by
  refine eq_of_le_of_rk_le (inf_comap_le _) ?_
  rw [Spec.rk_eq, Reduction.rk_inf_comap, Reduction.rk_inf_comap, ← red_map f h, exc, exc, ← red_sup (Neutral.map h) h']; simp

theorem red_inf (h : Neutral X) (h' : Neutral X') : red V (X ⊓ X') = red V X ⊓ red V X' := by simpa using red_inf_comap 1 h h'
theorem red_comap (f : Mat ι κ) (h : Neutral Y) : red V (Y.comap f) = (red V Y).comap f := by simpa using red_inf_comap f Neutral.top h

def redNeutral (V : L.Div) : PartialRankEmbedding (Neutral (L := L)) (Red V) :=
  ⟨⟨fun X => red V X, red_inf, fun f _ => red_map f, fun f _ => red_comap f⟩, fun _ => (red V).rk_eq _⟩

@[simp] theorem redNeutral_apply : redNeutral V X = red V X := rfl

theorem dist_red (h : Neutral X) (h' : Neutral X') : dist (red V X) (red V X') = dist X X' := (redNeutral V).dist_eq h h'
theorem distAt_neutral (p : PosDiv V) (h : Neutral X) (h' : Neutral X') : distAt V X X' = dist X X' := by rw [distAt_eq p, dist_red h h']

theorem red_comap_of_le (l : Y ≤ map f ⊤) : red V (Y.comap f) = (red V Y).comap f := by
  simpa using (Neutral.keeps Neutral.top V f).inf_comap l

theorem red_map_of_le (h : Neutral N) (k : N ⊓ ker f ≤ X) (l : X ≤ N) : red V (X.map f) = (red V X).map f :=
  ((Neutral.keeps h V f).of_le k l).map_eq

theorem red_relImage (h : Neutral R) (k : R.comap .inl ≤ X) (l : X ≤ R.map .fst) : red V (R.relImage X) = (red V R).relImage (red V X) :=
  (Neutral.keeps h V _).relImage (Neutral.keeps h V _) k l

theorem distAt_relImage (p : PosDiv V) (n : Neutral R) (h : X ∈ Set.Icc (R.comap .inl) (R.map .fst))
    (h' : X' ∈ Set.Icc (R.comap .inl) (R.map .fst)) : distAt V (R.relImage X) (R.relImage X') = distAt V X X' := by
  rw [distAt_eq p, distAt_eq p, (Neutral.keeps n V _).dist_relImage (Neutral.keeps n V _) h h']

theorem distAt_comap (p : PosDiv V) (l : Y ≤ map f ⊤) (l' : Y' ≤ map f ⊤) : distAt V (Y.comap f) (Y'.comap f) = distAt V Y Y' := by
  simpa using distAt_relImage (R := (relOfMat f).relSymm) (X := Y) (X' := Y') p (Neutral.relSymm Neutral.relOfMat)
    (by simpa [← relPreimage_bot, ← relPreimage_top]) (by simpa [← relPreimage_bot, ← relPreimage_top])

theorem distAt_map (p : PosDiv V) (l : ker f ≤ X) (l' : ker f ≤ X') : distAt V (X.map f) (X'.map f) = distAt V X X' := by
  rw [← distAt_comap p (map_mono f le_top) (map_mono f le_top), comap_map, comap_map, sup_eq_left.2 l, sup_eq_left.2 l']

theorem rk_inf_pow_red {Z : (Red V).Sub ι} (h : RedOn V S Z) (h' : On Sᶜ Q) : rk (Z ⊓ (red V Q).pow ι) = rk Z * rk Q := by
  rw [← tens_unit, rk_reindex, rk_tens_red h h']

theorem red_tens (h : Indep X Y) : red V (X.tens Y) = (red V X).tens (red V Y) := by
  refine eq_of_le_of_rk_le (by simpa [tens] using (red V).inf_le (X.left κ) (Y.right ι)) ?_
  have ⟨_, a, b⟩ := h
  rw [rk_tens_red (On.redOn a) b, Spec.rk_eq, Spec.rk_eq, rk_tens h]

theorem red_inf_pow (h : Indep X Q) : red V (X ⊓ Q.pow ι) = red V X ⊓ (red V Q).pow ι := by
  rw [← tens_unit, ← tens_unit, Lax.map_reindex, red_tens h]

theorem distAt_tens_left (p : PosDiv V) (h : Indep X Y) (h' : Indep X' Y) : distAt V (X.tens Y) (X'.tens Y) = distAt V X X' * rk Y := by
  have ⟨S, a, b⟩ : Indep (X.prod X') Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))
  have := rk_tens_red ((RedOn V S).inf (On.redOn ((On S).map (f := .fst) a)) (On.redOn ((On S).map (f := .snd) a))) b
  rw [map_fst_prod, map_snd_prod, ← inf_idem (red V Y), tens_inf, ← red_tens h, ← red_tens h', rk_inf_eq_dist, rk_inf_eq_dist] at this
  simp only [Spec.rk_eq, rk_tens h, rk_tens h', ← distAt_eq p] at this; linarith

theorem distAt_tens_right (p : PosDiv V) (h : Indep X Y) (h' : Indep X Y') : distAt V (X.tens Y) (X.tens Y') = rk X * distAt V Y Y' := by
  rw [← tens_comm Y, ← tens_comm Y', distAt_reindex p, distAt_tens_left p h.symm h'.symm, mul_comm]

theorem distAt_inf_pow (p : PosDiv V) (h : Indep X Q) (h' : Indep X' Q) : distAt V (X ⊓ Q.pow ι) (X' ⊓ Q.pow ι) = distAt V X X' * rk Q := by
  rw [← tens_unit, ← tens_unit, distAt_reindex p, distAt_tens_left p h h']

variable {u : (ι → L.M) → κ → L.M} (g : ∀ x y, R.Rel x y ↔ u x = y) (b : Bdl R) (d : deg (Sum.elim D E) R = deg D ⊤) (dis : U ⊓ V = 0)
  (hD : ∀ i, -U ≤ D i)
include g b d dis hD

theorem reduces_of_deg (hE : ∀ k, E k ≤ U) : Reduces (red V) u (act (red V) u) := by
  refine let ⟨_, r⟩ := (keeps_red fun p => ?_).reduces g; r.to_act
  have h := vol_graph_eq (C := 0) g b d dis hD (by simpa) p.nonneg (by simp [p.nonneg]) (abs_of_nonneg p.nonneg).le
  have := vol_add_const (Sum.elim (fun _ => -V) fun _ => 0) V R
  rw [show (fun i : ι ⊕ κ => Sum.elim (fun _ => -V) (fun _ => 0) i + V) = Sum.elim (fun _ => 0) fun _ => V by ext1 (_ | _) <;> simp,
    ← h, Sum.elim_lam_const_lam_const, vol_zero, rk_graph g] at this
  rw [lenAt_fst p.nonneg, graph_map_fst g, rk_top]; linarith

theorem reduces_zero_of_deg (hE : ∀ k, E k ≤ U - V) (p : PosDiv V) : Reduces (red V) u fun _ => 0 := by
  have r := reduces_of_deg g b d dis hD fun k => (hE k).trans (sub_le_self _ p.nonneg)
  have h := vol_graph_eq (C := -V) g b d dis hD (by simpa only [← sub_eq_add_neg]) (neg_nonpos.2 p.nonneg)
    (by simp [abs_of_nonneg p.nonneg]) (by simp [p.nonneg])
  have z : (red V R).map .snd = ⊥ := by
    rw [← rk_eq_zero, rk_map_red p, lenAt_snd p.nonneg, h, Sum.elim_lam_const_lam_const, vol_zero]; simp
  convert r with x
  exact (z.le (mem_map_snd.2 ⟨x, (r.rel_iff g ..).2 rfl⟩)).symm

end GaussianFoundations
end
end

