import Mathlib

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

abbrev FoundationFieldType {α : Sort _} (_ : α) := α

-- LinearAlgebra/Lattice.lean
section
noncomputable section
namespace GaussianFoundations

class RankLattice (α : Type*) [Lattice α] [OrderBot α] where
  rk : α → ℝ
  rk_bot : rk ⊥ = 0
  rk_sup_add_inf (a b : α) : rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b
  rk_strictMono : StrictMono rk

export RankLattice (rk rk_bot rk_sup_add_inf rk_strictMono)
@[simp] alias fgx4_1 := rk_bot

variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c d : α}

theorem rk_mono (h : a ≤ b) : rk a ≤ rk b := rk_strictMono.monotone h
@[simp] theorem rk_nonneg (a : α) : 0 ≤ rk a := by simpa using rk_mono (bot_le (a := a))
theorem eq_of_le_of_rk_le (h : a ≤ b) (h' : rk b ≤ rk a) : a = b := h.eq_of_not_lt fun l => (rk_strictMono l).not_ge h'
@[simp] theorem rk_eq_zero : rk a = 0 ↔ a = ⊥ := ⟨fun h => (eq_of_le_of_rk_le bot_le (by simp [h])).symm, fun h => by simp [h]⟩
theorem rk_sup_le (a b : α) : rk (a ⊔ b) ≤ rk a + rk b := by linarith [rk_sup_add_inf a b, rk_nonneg (a ⊓ b)]

def exc (a b : α) : ℝ := rk (a ⊔ b) - rk b

theorem excess_eq_rank_sub_rank_inf₂ (a b : α) : exc a b = rk a - rk (a ⊓ b) := by unfold exc; linarith [rk_sup_add_inf a b]
@[simp] theorem exc_nonneg (a b : α) : 0 ≤ exc a b := sub_nonneg.2 (rk_mono le_sup_right)
theorem excess_le_rk₂ (a b : α) : exc a b ≤ rk a := by simp [excess_eq_rank_sub_rank_inf₂]
theorem excess_of_ge₂ (h : b ≤ a) : exc a b = rk a - rk b := by simp [exc, h]
theorem excess_swap₂ (a b : α) : exc b a = exc a b + rk b - rk a := by simp [exc, sup_comm]
theorem rk_le_rk_add_excess (a b : α) : rk a ≤ rk b + exc a b := by linarith [excess_swap₂ a b, exc_nonneg b a]
@[simp] theorem excess_bot₂ (a : α) : exc a ⊥ = rk a := by simp [exc]
@[simp] theorem excess_self₃ (a : α) : exc a a = 0 := by simp [exc]

@[simp] theorem excess_eq_zero₂ : exc a b = 0 ↔ a ≤ b :=
  ⟨fun h => sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right (sub_eq_zero.1 h).le).symm, fun h => by simp [exc, h]⟩

theorem excess_mono₃ (h : a ≤ c) (h' : d ≤ b) : exc a b ≤ exc c d :=
  calc exc a b ≤ exc c b := by unfold exc; gcongr; apply rk_mono; gcongr
    _ ≤ exc c d := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr; apply rk_mono; gcongr

theorem excess_triangle₄ (a b c : α) : exc a c ≤ exc a b + exc b c := by
  have h := excess_mono₃ (le_refl a) (le_sup_left : b ≤ b ⊔ c)
  have := rk_mono (sup_le_sup_left (le_sup_right : c ≤ b ⊔ c) a)
  unfold exc at *; linarith

theorem excess_sup_right_le (a b c : α) : exc (a ⊔ c) (b ⊔ c) ≤ exc a b := by
  refine le_trans (le_of_eq ?_) (excess_mono₃ (le_refl a) (le_sup_left : b ≤ b ⊔ c))
  unfold exc; congr 2; order

theorem excess_inf_right_le (a b c : α) : exc (a ⊓ c) (b ⊓ c) ≤ exc a b := by
  refine le_trans (le_of_eq ?_) (excess_mono₃ (inf_le_left : a ⊓ c ≤ a) (le_refl b))
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order

theorem excess_sup_sup (a b c d : α) : exc (a ⊔ b) (c ⊔ d) ≤ exc a c + exc b d :=
  (excess_triangle₄ _ (c ⊔ b) _).trans (add_le_add (excess_sup_right_le ..) (by simpa only [sup_comm c] using excess_sup_right_le b d c))

theorem excess_inf_inf (a b c d : α) : exc (a ⊓ b) (c ⊓ d) ≤ exc a c + exc b d :=
  (excess_triangle₄ _ (c ⊓ b) _).trans (add_le_add (excess_inf_right_le ..) (by simpa only [inf_comm c] using excess_inf_right_le b d c))

theorem excess_sup_le₂ (a b c : α) : exc (a ⊔ b) c ≤ exc a c + exc b c := by simpa using excess_sup_sup a b c c
theorem excess_inf_le₂ (a b c : α) : exc a (b ⊓ c) ≤ exc a b + exc a c := by simpa using excess_inf_inf a a b c

instance (priority := 50) RankLattice.metric : MetricSpace α where
  dist a b := exc a b + exc b a
  dist_self := by simp
  dist_comm _ _ := add_comm ..
  dist_triangle a b c := by linarith [excess_triangle₄ a b c, excess_triangle₄ c b a]
  eq_of_dist_eq_zero {a b} h := by
    rw [add_eq_zero_iff_of_nonneg (by simp) (by simp), excess_eq_zero₂, excess_eq_zero₂] at h; exact h.1.antisymm h.2

theorem dist_eq_excess_add_excess (a b : α) : dist a b = exc a b + exc b a := rfl
theorem dist_eq_rk (a b : α) : dist a b = rk (a ⊔ b) - rk (a ⊓ b) := by rw [dist_eq_excess_add_excess, exc, excess_eq_rank_sub_rank_inf₂, inf_comm]; ring
theorem dist_eq_two_mul_excess (a b : α) : dist a b = 2 * exc a b + rk b - rk a := by rw [dist_eq_excess_add_excess, excess_swap₂ a b]; ring
theorem dist_of_le (h : a ≤ b) : dist a b = rk b - rk a := by simp [dist_eq_rk, h]
theorem excess_le_dist₂ (a b : α) : exc a b ≤ dist a b := by simp [dist_eq_excess_add_excess]

theorem abs_rk_sub_le (a b : α) : |rk a - rk b| ≤ dist a b := by
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> linarith [excess_swap₂ a b, exc_nonneg a b, exc_nonneg b a]

theorem dist_sup_sup (a b c d : α) : dist (a ⊔ b) (c ⊔ d) ≤ dist a c + dist b d := by
  simp only [dist_eq_excess_add_excess]; linarith [excess_sup_sup a b c d, excess_sup_sup c d a b]

theorem dist_inf_inf (a b c d : α) : dist (a ⊓ b) (c ⊓ d) ≤ dist a c + dist b d := by
  simp only [dist_eq_excess_add_excess]; linarith [excess_inf_inf a b c d, excess_inf_inf c d a b]

theorem lipschitz_rk : LipschitzWith 1 (rk : α → ℝ) := .mk_one abs_rk_sub_le
theorem continuous_rk : Continuous (rk : α → ℝ) := lipschitz_rk.continuous

private theorem continuous_two {f : α → α → α} (h : ∀ a b c d, dist (f a b) (f c d) ≤ dist a c + dist b d) :
    Continuous fun p : α × α => f p.1 p.2 :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (h ..).trans <| by
    rw [Prod.dist_eq]; push_cast; linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]).continuous

instance (priority := 50) instTopologicalLattice_gaussianModel : TopologicalLattice α where
  continuous_inf := continuous_two dist_inf_inf
  continuous_sup := continuous_two dist_sup_sup

theorem continuous_excess₃ {T : Type*} [TopologicalSpace T] {f g : T → α} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => exc (f t) (g t) := (continuous_rk.comp (hf.sup hg)).sub (continuous_rk.comp hg)

instance (priority := 50) instOrderClosedTopology_gaussianModel : OrderClosedTopology α :=
  ⟨by simpa using isClosed_eq (continuous_excess₃ (α := α) continuous_fst continuous_snd) (continuous_const (y := 0))⟩

theorem RankLattice.isModular : IsModularLattice α where
  sup_inf_le_assoc_of_le {a} b {c} h := by
    refine (eq_of_le_of_rk_le (by order) ?_).ge
    have h1 := rk_sup_add_inf (a ⊔ b) c
    have h2 := rk_sup_add_inf a (b ⊓ c)
    rw [show a ⊔ b ⊔ c = b ⊔ c by order] at h1
    rw [show a ⊓ (b ⊓ c) = a ⊓ b by order] at h2
    linarith [rk_sup_add_inf a b, rk_sup_add_inf b c]

end GaussianFoundations
end
end

-- LinearAlgebra/Basic.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
variable {ι κ μ α : Type} {M N : Type} [AddCommGroup M] [AddCommGroup N]

structure GaussianFoundations.Mat (ι κ : Type) where
  row : κ → ι →₀ ℤ

namespace GaussianFoundations.Mat
end GaussianFoundations.Mat
section
open GaussianFoundations GaussianFoundations.Mat

def GaussianFoundations.Mat.app (f : Mat ι κ) : (ι → M) →+ (κ → M) where
  toFun x k := Finsupp.linearCombination ℤ x (f.row k)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Finsupp.linearCombination_apply, Finsupp.sum_add]

theorem GaussianFoundations.Mat.app_natural (f : Mat ι κ) (g : M →+ N) (x : ι → M) (k : κ) : f.app (fun i => g (x i)) k = g (f.app x k) := by
  simp [app, Finsupp.linearCombination_apply, map_finsuppSum]

def GaussianFoundations.Mat.of (F : ∀ {M : Type} [AddCommGroup M], (ι → M) → κ → M)
    (_ : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (x : ι → M) (k : κ),
      F (fun i => g (x i)) k = g (F x k) := by intros; first | rfl | (simp [apply_ite]; done) | aesop) : Mat ι κ :=
  ⟨F fun i => Finsupp.single i 1⟩

@[simp] theorem GaussianFoundations.Mat.of_app (F : ∀ {M : Type} [AddCommGroup M], (ι → M) → κ → M) (h) (x : ι → M) : (of @F @h).app x = F x := by
  ext k
  simpa [app, of] using (h (Finsupp.linearCombination ℤ x).toAddMonoidHom (fun i => Finsupp.single i 1) k).symm

def GaussianFoundations.Mat.comp (g : Mat κ μ) (f : Mat ι κ) : Mat ι μ :=
  of (fun x => g.app (f.app x)) fun h x k => by simp only [← app_natural]

@[simp] theorem GaussianFoundations.Mat.comp_app (g : Mat κ μ) (f : Mat ι κ) (x : ι → M) : (g.comp f).app x = g.app (f.app x) := of_app ..

def GaussianFoundations.Mat.pull (e : κ → ι) : Mat ι κ := of fun x k => x (e k)

@[simp] theorem GaussianFoundations.Mat.pull_app (e : κ → ι) (x : ι → M) : (pull e).app x = fun k => x (e k) := of_app ..

abbrev GaussianFoundations.Mat.fst : Mat (ι ⊕ κ) ι := pull .inl
abbrev GaussianFoundations.Mat.snd : Mat (ι ⊕ κ) κ := pull .inr

def GaussianFoundations.Mat.pair (f : Mat ι κ) (g : Mat ι μ) : Mat ι (κ ⊕ μ) := ⟨Sum.elim f.row g.row⟩

@[simp] theorem GaussianFoundations.Mat.pair_app (f : Mat ι κ) (g : Mat ι μ) (x : ι → M) : (pair f g).app x = Sum.elim (f.app x) (g.app x) := by
  ext (k | k) <;> rfl

instance instOne : One (Mat ι ι) := ⟨pull id⟩
instance instZero : Zero (Mat ι κ) := ⟨of fun _ _ => 0⟩
instance instAdd : Add (Mat ι κ) := ⟨fun f g => ⟨f.row + g.row⟩⟩
instance instNeg : Neg (Mat ι κ) := ⟨fun f => ⟨-f.row⟩⟩
instance instSub : Sub (Mat ι κ) := ⟨fun f g => ⟨f.row - g.row⟩⟩

@[simp] theorem GaussianFoundations.Mat.one_app (x : ι → M) : (1 : Mat ι ι).app x = x := pull_app id x
@[simp] theorem GaussianFoundations.Mat.zero_app (x : ι → M) : (0 : Mat ι κ).app x = 0 := of_app ..
@[simp] theorem GaussianFoundations.Mat.add_app (f g : Mat ι κ) (x : ι → M) : (f + g).app x = f.app x + g.app x := by ext; exact map_add (Finsupp.linearCombination ℤ x) ..
@[simp] theorem GaussianFoundations.Mat.neg_app (f : Mat ι κ) (x : ι → M) : (-f).app x = -f.app x := by ext; exact map_neg (Finsupp.linearCombination ℤ x) ..
@[simp] theorem GaussianFoundations.Mat.sub_app (f g : Mat ι κ) (x : ι → M) : (f - g).app x = f.app x - g.app x := by ext; exact map_sub (Finsupp.linearCombination ℤ x) ..

abbrev GaussianFoundations.Mat.inl : Mat ι (ι ⊕ κ) := pair 1 0
abbrev GaussianFoundations.Mat.inr : Mat κ (ι ⊕ κ) := pair 0 1

def GaussianFoundations.Mat.extend (e : ι → κ) : Mat ι κ :=
  of (fun x => Function.extend e x 0) fun g x k => by classical simp only [Function.extend_def]; split <;> simp

@[simp] theorem GaussianFoundations.Mat.extend_app (e : ι → κ) (x : ι → M) : (extend e).app x = Function.extend e x 0 := of_app ..

end

structure GaussianFoundations.Lin where
  M : Type
  [group : AddCommGroup M]
  IsSub : ∀ {ι : Type}, AddSubgroup (ι → M) → Prop
  top {ι : Type} [Finite ι] : IsSub (⊤ : AddSubgroup (ι → M))
  inf {ι : Type} [Finite ι] {X Y : AddSubgroup (ι → M)} : IsSub X → IsSub Y → IsSub (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (ι → M)} : IsSub X → IsSub (X.map f.app)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (κ → M)} : IsSub X → IsSub (X.comap f.app)

instance fgx3_1 : FoundationFieldType (@Lin.group) := @Lin.group

structure GaussianFoundations.Lin.Sub (L : Lin) (ι : Type) where
  group : AddSubgroup (ι → L.M)
  isSub : L.IsSub group

namespace GaussianFoundations.Lin.Sub
end GaussianFoundations.Lin.Sub
section
open GaussianFoundations GaussianFoundations.Lin GaussianFoundations.Lin.Sub
variable {L : Lin}

instance : SetLike (L.Sub ι) (ι → L.M) where
  coe X := X.group
  coe_injective := by rintro ⟨X, _⟩ ⟨Y, _⟩ h; congr; exact SetLike.coe_injective h

instance : PartialOrder (L.Sub ι) := .ofSetLike (L.Sub ι)

instance : AddSubgroupClass (L.Sub ι) (ι → L.M) :=
  { add_mem {X} := X.group.add_mem
    zero_mem X := X.group.zero_mem
    neg_mem {X} := X.group.neg_mem }

theorem GaussianFoundations.Lin.Sub.ext {X Y : L.Sub ι} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y := SetLike.ext h
@[simp] theorem GaussianFoundations.Lin.Sub.mem_group {X : L.Sub ι} {x} : x ∈ X.group ↔ x ∈ X := .rfl
@[simp] theorem GaussianFoundations.Lin.Sub.mem_mk {X : AddSubgroup (ι → L.M)} {h x} : x ∈ (⟨X, h⟩ : L.Sub ι) ↔ x ∈ X := .rfl
@[simp] theorem GaussianFoundations.Lin.Sub.fun_zero_mem (X : L.Sub ι) : (fun _ => 0) ∈ X := zero_mem X

variable [Finite ι] [Finite κ] [Finite μ] [Finite α]

def GaussianFoundations.Lin.Sub.map (f : Mat ι κ) (X : L.Sub ι) : L.Sub κ := ⟨X.group.map f.app, L.map f X.isSub⟩

def GaussianFoundations.Lin.Sub.comap (f : Mat ι κ) (X : L.Sub κ) : L.Sub ι := ⟨X.group.comap f.app, L.comap f X.isSub⟩

@[simp] theorem GaussianFoundations.Lin.Sub.mem_map {f : Mat ι κ} {X : L.Sub ι} {y} : y ∈ X.map f ↔ ∃ x ∈ X, f.app x = y := .rfl
@[simp] theorem GaussianFoundations.Lin.Sub.mem_comap {f : Mat ι κ} {X : L.Sub κ} {x} : x ∈ X.comap f ↔ f.app x ∈ X := .rfl

theorem GaussianFoundations.sup_eq_map (X Y : AddSubgroup (ι → M)) :
    X ⊔ Y = (X.comap Mat.fst.app ⊓ Y.comap Mat.snd.app).map (Mat.fst + Mat.snd).app := by
  ext z
  simp only [AddSubgroup.mem_sup, AddSubgroup.mem_map, AddSubgroup.mem_inf, AddSubgroup.mem_comap, Mat.pull_app, Mat.add_app]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨Sum.elim x y, ⟨hx, hy⟩, h⟩, fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2, e⟩⟩

instance : Lattice (L.Sub ι) where
  inf X Y := ⟨X.group ⊓ Y.group, L.inf X.isSub Y.isSub⟩
  sup X Y := ⟨X.group ⊔ Y.group, by rw [GaussianFoundations.sup_eq_map]; exact L.map _ (L.inf (L.comap _ X.isSub) (L.comap _ Y.isSub))⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h h' _ hx := ⟨h hx, h' hx⟩
  le_sup_left X Y := le_sup_left (a := X.group)
  le_sup_right X Y := le_sup_right (a := X.group)
  sup_le X Y Z := sup_le (a := X.group) (b := Y.group) (c := Z.group)

instance : BoundedOrder (L.Sub ι) where
  top := ⟨⊤, L.top⟩
  bot := ⟨⊥, by convert L.map (0 : Mat ι ι) L.top; ext; simp [eq_comm]⟩
  le_top _ _ _ := trivial
  bot_le X := bot_le (a := X.group)

variable {X Y : L.Sub ι} {x : ι → L.M}

@[simp] theorem GaussianFoundations.Lin.Sub.mem_inf : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := .rfl
theorem GaussianFoundations.Lin.Sub.mem_sup : x ∈ X ⊔ Y ↔ ∃ a ∈ X, ∃ b ∈ Y, a + b = x := AddSubgroup.mem_sup
@[simp] theorem GaussianFoundations.Lin.Sub.mem_top : x ∈ (⊤ : L.Sub ι) := trivial
@[simp] theorem GaussianFoundations.Lin.Sub.mem_bot : x ∈ (⊥ : L.Sub ι) ↔ x = 0 := .rfl

instance instIsModularLattice : IsModularLattice (L.Sub ι) :=
  ⟨fun {X} Y {Z} h => IsModularLattice.sup_inf_le_assoc_of_le (x := X.group) Y.group (z := Z.group) h⟩

@[simp] theorem GaussianFoundations.Lin.Sub.mem_finsetInf {β : Type*} {s : Finset β} {X : β → L.Sub ι} : x ∈ s.inf X ↔ ∀ a ∈ s, x ∈ X a := by
  induction s using Finset.cons_induction <;> simp [*]

def GaussianFoundations.Lin.Sub.inter (X : α → L.Sub ι) : L.Sub ι := (@Finset.univ α (.ofFinite α)).inf X

@[simp] theorem GaussianFoundations.Lin.Sub.mem_inter {X : α → L.Sub ι} : x ∈ inter X ↔ ∀ a, x ∈ X a := by simp [inter]

abbrev GaussianFoundations.Lin.Sub.ker (f : Mat ι κ) : L.Sub ι := comap f ⊥

def GaussianFoundations.Lin.Sub.reindex (e : ι ≃ κ) (X : L.Sub ι) : L.Sub κ := X.comap (.pull e)

def GaussianFoundations.Lin.Sub.prod (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι ⊕ κ) := X.comap .fst ⊓ Y.comap .snd

def GaussianFoundations.Lin.Sub.pi (X : α → L.Sub ι) : L.Sub (α × ι) := inter fun a => (X a).comap (.pull (a, ·))

def GaussianFoundations.Lin.Sub.sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : L.Sub (Σ a, ι a) :=
  inter fun a => (X a).comap (.pull (⟨a, ·⟩))

def GaussianFoundations.Lin.Sub.left (κ : Type) [Finite κ] (X : L.Sub ι) : L.Sub (ι × κ) := inter fun k => X.comap (.pull (·, k))

def GaussianFoundations.Lin.Sub.right (ι : Type) [Finite ι] (Y : L.Sub κ) : L.Sub (ι × κ) := pi fun _ => Y

def GaussianFoundations.Lin.Sub.pow (ι : Type) [Finite ι] (Q : L.Sub Unit) : L.Sub ι := inter fun i => Q.comap (.pull fun _ => i)

def GaussianFoundations.Lin.Sub.tens (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι × κ) := X.left κ ⊓ Y.right ι

@[simp] theorem GaussianFoundations.Lin.Sub.mem_reindex {e : ι ≃ κ} {x} : x ∈ X.reindex e ↔ (fun i => x (e i)) ∈ X := by simp [reindex]
@[simp] theorem GaussianFoundations.Lin.Sub.mem_prod {Y : L.Sub κ} {x} : x ∈ X.prod Y ↔ (fun i => x (.inl i)) ∈ X ∧ (fun k => x (.inr k)) ∈ Y := by simp [prod]
@[simp] theorem GaussianFoundations.Lin.Sub.mem_pi {X : α → L.Sub ι} {x} : x ∈ pi X ↔ ∀ a, (fun i => x (a, i)) ∈ X a := by simp [pi]
@[simp] theorem GaussianFoundations.Lin.Sub.mem_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} {x} :
    x ∈ sigma X ↔ ∀ a, (fun i => x ⟨a, i⟩) ∈ X a := by simp [sigma]
@[simp] theorem GaussianFoundations.Lin.Sub.mem_left {x} : x ∈ X.left κ ↔ ∀ k, (fun i => x (i, k)) ∈ X := by simp [left]
@[simp] theorem GaussianFoundations.Lin.Sub.mem_right {x} : x ∈ X.right κ ↔ ∀ k, (fun i => x (k, i)) ∈ X := by simp [right]
@[simp] theorem GaussianFoundations.Lin.Sub.mem_pow {Q : L.Sub Unit} : x ∈ Q.pow ι ↔ ∀ i, (fun _ => x i) ∈ Q := by simp [pow]
@[simp] theorem GaussianFoundations.Lin.Sub.mem_tens {Y : L.Sub κ} {x} :
    x ∈ X.tens Y ↔ (∀ k, (fun i => x (i, k)) ∈ X) ∧ ∀ i, (fun k => x (i, k)) ∈ Y := by simp [tens]

theorem GaussianFoundations.Lin.Sub.gc (f : Mat ι κ) : GaloisConnection (map (L := L) f) (comap f) := fun X Y =>
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h hx⟩
theorem GaussianFoundations.Lin.Sub.map_le_iff {f : Mat ι κ} {Y : L.Sub κ} : X.map f ≤ Y ↔ X ≤ Y.comap f := gc f X Y
theorem GaussianFoundations.Lin.Sub.map_mono (f : Mat ι κ) (h : X ≤ Y) : X.map f ≤ Y.map f := (gc f).monotone_l h
theorem GaussianFoundations.Lin.Sub.comap_mono (f : Mat κ ι) (h : X ≤ Y) : X.comap f ≤ Y.comap f := (gc f).monotone_u h
theorem GaussianFoundations.Lin.Sub.map_sup (f : Mat ι κ) (X Y : L.Sub ι) : (X ⊔ Y).map f = X.map f ⊔ Y.map f := (gc f).l_sup
theorem GaussianFoundations.Lin.Sub.comap_inf (f : Mat κ ι) (X Y : L.Sub ι) : (X ⊓ Y).comap f = X.comap f ⊓ Y.comap f := rfl
@[simp] theorem GaussianFoundations.Lin.Sub.map_bot (f : Mat ι κ) : (⊥ : L.Sub ι).map f = ⊥ := (gc f).l_bot
@[simp] theorem GaussianFoundations.Lin.Sub.comap_top (f : Mat ι κ) : (⊤ : L.Sub κ).comap f = ⊤ := rfl
@[simp] theorem GaussianFoundations.Lin.Sub.map_one (X : L.Sub ι) : X.map 1 = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem GaussianFoundations.Lin.Sub.comap_one (X : L.Sub ι) : X.comap 1 = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem GaussianFoundations.Lin.Sub.map_map (f : Mat ι κ) (g : Mat κ μ) (X : L.Sub ι) : (X.map f).map g = X.map (g.comp f) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem GaussianFoundations.Lin.Sub.comap_comap (f : Mat ι κ) (g : Mat κ μ) (X : L.Sub μ) : (X.comap g).comap f = X.comap (g.comp f) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem GaussianFoundations.Lin.Sub.map_inf_comap (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : (X ⊓ Y.comap f).map f = X.map f ⊓ Y := by apply GaussianFoundations.Lin.Sub.ext; intro; aesop

theorem GaussianFoundations.Lin.Sub.comap_map (f : Mat ι κ) (X : L.Sub ι) : (X.map f).comap f = X ⊔ ker f :=
  le_antisymm (fun x ⟨y, hy, e⟩ => mem_sup.2 ⟨y, hy, x - y, by simp [e], by simp⟩) (sup_le ((gc f).le_u_l X) (comap_mono f bot_le))

theorem GaussianFoundations.Lin.Sub.sup_eq_map (X Y : L.Sub ι) : X ⊔ Y = (X.prod Y).map (.fst + .snd) :=
  ext fun x => SetLike.ext_iff.1 (GaussianFoundations.sup_eq_map X.group Y.group) x

structure GaussianFoundations.Mat.IsSum {κ : α → Type} (p : ∀ a, Mat ι (κ a)) : Prop where
  out : ∃ s : ∀ a, Mat (κ a) ι, ∀ (M : Type) [AddCommGroup M], (∀ a (x : κ a → M), (p a).app ((s a).app x) = x) ∧
    (∀ a b (x : κ a → M), b ≠ a → (p b).app ((s a).app x) = 0) ∧ ∀ x : ι → M, ∑ᶠ a, (s a).app ((p a).app x) = x

theorem GaussianFoundations.Mat.isSum_pull {κ : α → Type} (e : ∀ a, κ a → ι) (he : Function.Bijective fun k : Σ a, κ a => e k.1 k.2) :
    Mat.IsSum fun a => Mat.pull (e a) := by
  have inj a : (e a).Injective := fun k l h => by simpa using he.1 (a₁ := ⟨a, k⟩) (a₂ := ⟨a, l⟩) h
  have off (M : Type) [AddCommGroup M] a b (x : κ a → M) k (h : b ≠ a) : Function.extend (e a) x 0 (e b k) = 0 :=
    Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => h (congrArg Sigma.fst (he.1 (a₁ := ⟨a, l⟩) (a₂ := ⟨b, k⟩) hl)).symm
  refine ⟨fun a => .extend (e a), fun M _ => ⟨fun a x => by simp [(inj a).extend_apply], fun a b x h => ?_, fun x => ?_⟩⟩
  · ext; simp [off, h]
  · have := Fintype.ofFinite α
    ext i; obtain ⟨⟨a, k⟩, rfl⟩ := he.2 i
    rw [finsum_eq_sum_of_fintype, Finset.sum_apply, Finset.sum_eq_single a (fun b _ h => by simp [off, h.symm]) (by simp)]
    simp [(inj a).extend_apply]

end
end
end
end

-- LinearAlgebra/Rank.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub

class Ranked (L : Lin) where
  rank {ι : Type} : L.Sub ι → ℝ
  rank_top : rank (⊤ : L.Sub Unit) = 1
  rank_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rank (X ⊓ ker f) + rank (X.map f) = rank X
  rank_strictMono {ι : Type} [Finite ι] : StrictMono (rank (ι := ι))

variable {L : Lin} [Ranked L] {ι κ α : Type} [Finite ι] [Finite κ]

namespace Ranked

theorem rank_bot : rank (⊥ : L.Sub ι) = 0 := by simpa using rank_exact (1 : Mat ι ι) (⊥ : L.Sub ι)

theorem rank_map {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} (h : ∀ x ∈ X, f.app x = 0 → x = 0) (e : X.map f = Y) :
    rank Y = rank X := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this, rank_bot, e] using rank_exact f X

theorem rank_prod (X : L.Sub ι) (Y : L.Sub κ) : rank (X.prod Y) = rank X + rank Y := by
  rw [← rank_exact .fst, add_comm]; congr 1
  · congr 1; apply GaussianFoundations.Lin.Sub.ext; intro x
    exact ⟨by rintro ⟨y, h, rfl⟩; exact h.1, fun h => ⟨Sum.elim x 0, by simpa using h, by simp⟩⟩
  · refine rank_map (f := .inr) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)
    · rw [map_le_iff]; intro x h; simpa [funext_iff] using h
    · exact ⟨fun k => x (.inr k), (mem_prod.1 h.1).2, by simp_all [funext_iff]⟩

instance : RankLattice (L.Sub ι) where
  rk := rank
  rk_bot := rank_bot
  rk_strictMono := rank_strictMono
  rk_sup_add_inf X Y := by
    rw [← rank_prod X Y, ← rank_exact (.fst + .snd) (X.prod Y), ← Lin.Sub.sup_eq_map, add_comm]; congr 1
    refine (rank_map (f := .pair 1 (-1)) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)).symm
    · rw [map_le_iff]; intro x h; simpa [funext_iff] using ⟨h.1, neg_mem (s := Y) h.2⟩
    · have e i : x (.inl i) = -x (.inr i) := by simp_all [funext_iff, eq_neg_iff_add_eq_zero]
      refine ⟨fun k => x (.inl k), ⟨(mem_prod.1 h.1).1, ?_⟩, by simp [funext_iff, e]⟩
      simp only [e]; exact neg_mem (s := Y) (mem_prod.1 h.1).2

end Ranked

theorem rk_exact (f : Mat ι κ) (X : L.Sub ι) : rk (X ⊓ ker f) + rk (X.map f) = rk X := Ranked.rank_exact f X
theorem rk_map_le (f : Mat ι κ) (X : L.Sub ι) : rk (X.map f) ≤ rk X := by linarith [rk_exact f X, rk_nonneg (X ⊓ ker f)]
theorem rk_map_eq {f : Mat ι κ} {X : L.Sub ι} (h : ∀ x ∈ X, f.app x = 0 → x = 0) : rk (X.map f) = rk X := Ranked.rank_map h rfl
@[simp] theorem rk_prod (X : L.Sub ι) (Y : L.Sub κ) : rk (X.prod Y) = rk X + rk Y := Ranked.rank_prod X Y

theorem Lin.Sub.reindex_eq_map {L : Lin} (e : ι ≃ κ) (X : L.Sub ι) : X.reindex e = X.map (.pull e.symm) := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; exact ⟨fun h => ⟨_, mem_reindex.1 h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩

@[simp] theorem rk_reindex (e : ι ≃ κ) (X : L.Sub ι) : rk (X.reindex e) = rk X := by
  rw [reindex_eq_map]; exact rk_map_eq fun x _ h => funext fun i => by simpa using congrFun h (e i)

@[simp] theorem rk_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : rk (sigma X) = ∑ a, rk (X a) := by
  revert ι
  refine Fintype.induction_empty_option (P := fun α _ => ∀ {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)),
    rk (sigma X) = ∑ a, rk (X a)) (fun α β _ e h ι _ X => ?_) (fun X => ?_) (fun α _ h ι _ X => ?_) α
  · let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← h, ← rk_reindex e.sigmaCongrLeft]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro
    simpa using e.surjective.forall
  · simp; apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff]
  · let e : ι none ⊕ (Σ a, ι (some a)) ≃ Σ a, ι a :=
      ⟨Sum.elim (⟨none, ·⟩) fun x => ⟨_, x.2⟩, fun | ⟨none, x⟩ => .inl x | ⟨some a, x⟩ => .inr ⟨a, x⟩,
        by rintro (_ | _) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩
    rw [Fintype.sum_option, ← h, ← rk_prod, ← rk_reindex e]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [Option.forall, e]

@[simp] theorem rk_pi [Fintype α] (X : α → L.Sub ι) : rk (pi X) = ∑ a, rk (X a) := by
  rw [← rk_sigma, ← rk_reindex (Equiv.sigmaEquivProd α ι)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp

@[simp] theorem rk_right (X : L.Sub ι) : rk (X.right κ) = Nat.card κ * rk X := by
  have := Fintype.ofFinite κ; simp [right]

@[simp] theorem rk_left (X : L.Sub ι) : rk (X.left κ) = Nat.card κ * rk X := by
  rw [← rk_right, ← rk_reindex (Equiv.prodComm κ ι)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp

@[simp] theorem rk_pow (Q : L.Sub Unit) : rk (Q.pow ι) = Nat.card ι * rk Q := by
  rw [← rk_right, ← rk_reindex (Equiv.prodPUnit ι)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp

@[simp] theorem rk_top : rk (⊤ : L.Sub ι) = Nat.card ι := by
  rw [show (⊤ : L.Sub ι) = pow ι ⊤ by apply GaussianFoundations.Lin.Sub.ext; intro; simp, rk_pow, show rk (⊤ : L.Sub Unit) = 1 from Ranked.rank_top, mul_one]

theorem rk_le_card (X : L.Sub ι) : rk X ≤ Nat.card ι := by simpa using rk_mono (le_top (a := X))
theorem rk_le_one (X : L.Sub Unit) : rk X ≤ 1 := by simpa using rk_le_card X

theorem rk_comap (f : Mat ι κ) (Y : L.Sub κ) : rk (Y.comap f) = Nat.card ι - exc (map f ⊤) Y := by
  have h := rk_exact f (⊤ ⊓ Y.comap f)
  rw [map_inf_comap, top_inf_eq, inf_eq_right.2 (comap_mono f bot_le)] at h
  have := rk_exact f (⊤ : L.Sub ι)
  rw [top_inf_eq, rk_top] at this; rw [excess_eq_rank_sub_rank_inf₂]; linarith

theorem excess_map_le₃ (f : Mat ι κ) (X Y : L.Sub ι) : exc (X.map f) (Y.map f) ≤ exc X Y := by
  rw [exc, exc, ← Lin.Sub.map_sup]
  linarith [rk_exact f (X ⊔ Y), rk_exact f Y, rk_mono (inf_le_inf_right (ker f) (le_sup_right : Y ≤ X ⊔ Y))]

theorem excess_comap_le₄ (f : Mat ι κ) (X Y : L.Sub κ) : exc (X.comap f) (Y.comap f) ≤ exc X Y := by
  have := excess_triangle₄ (map f ⊤) X (X ⊓ Y)
  rw [excess_of_ge₂ (inf_le_left : X ⊓ Y ≤ X)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ X, ← comap_inf, rk_comap, rk_comap]; linarith

theorem dist_map_le (f : Mat ι κ) (X Y : L.Sub ι) : dist (X.map f) (Y.map f) ≤ dist X Y := add_le_add (excess_map_le₃ ..) (excess_map_le₃ ..)
theorem dist_comap_le (f : Mat ι κ) (X Y : L.Sub κ) : dist (X.comap f) (Y.comap f) ≤ dist X Y := add_le_add (excess_comap_le₄ ..) (excess_comap_le₄ ..)

theorem Lin.Sub.continuous_map (f : Mat ι κ) : Continuous (map (L := L) f) := (LipschitzWith.mk_one (dist_map_le f)).continuous
theorem Lin.Sub.continuous_comap (f : Mat ι κ) : Continuous (comap (L := L) f) :=
  (LipschitzWith.mk_one (dist_comap_le f)).continuous

class Complete (L : Lin) [Ranked L] : Prop where
  complete {ι : Type} [Finite ι] : CompleteSpace (L.Sub ι)

instance fgx5_1 : FoundationFieldType (@Complete.complete) := @Complete.complete

end GaussianFoundations
end
end

-- LinearAlgebra/Homomorphisms.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' L'' : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

structure Class (L : Lin) where
  Mem : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop
  top {ι : Type} [Finite ι] : Mem (⊤ : L.Sub ι)
  inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : Mem X → Mem Y → Mem (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} : Mem X → Mem (X.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub κ} : Mem X → Mem (X.comap f)

instance : CoeFun (Class L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨@Class.Mem _⟩

namespace Class
variable (P : Class L) {X Y : L.Sub ι}

theorem bot : P (⊥ : L.Sub ι) := by convert P.map (f := (0 : Mat ι ι)) P.top; apply GaussianFoundations.Lin.Sub.ext; intro; simp [eq_comm]
@[simp] alias fgx6_1 := top
@[simp] alias fgx6_2 := bot
theorem prod {Y : L.Sub κ} (h : P X) (h' : P Y) : P (X.prod Y) := P.inf (P.comap h) (P.comap h')
theorem sup (h : P X) (h' : P Y) : P (X ⊔ Y) := X.sup_eq_map Y ▸ P.map (P.prod h h')
theorem finsetInf {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : P (s.inf X) :=
  Finset.inf_induction P.top (fun _ h _ h' => P.inf h h') h
theorem finsetSup {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : P (s.sup X) :=
  Finset.sup_induction P.bot (fun _ h _ h' => P.sup h h') h
theorem inter {X : α → L.Sub ι} (h : ∀ a, P (X a)) : P (inter X) := P.finsetInf fun a _ => h a
theorem reindex {e : ι ≃ κ} (h : P X) : P (X.reindex e) := P.comap h
theorem pi {X : α → L.Sub ι} (h : ∀ a, P (X a)) : P (pi X) := P.inter fun a => P.comap (h a)
theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, P (X a)) : P (sigma X) := P.inter fun a => P.comap (h a)
theorem left (h : P X) : P (X.left κ) := P.inter fun _ => P.comap h
theorem right (h : P X) : P (X.right κ) := P.inter fun _ => P.comap h
theorem pow {Q : L.Sub Unit} (h : P Q) : P (Q.pow κ) := P.inter fun _ => P.comap h
theorem tens {Y : L.Sub κ} (h : P X) (h' : P Y) : P (X.tens Y) := P.inf (P.left h) (P.right h')

instance : Preorder (Class L) where
  le P Q := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → Q X
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ x := h' (h x)

def Closed [Ranked L] : Prop := ∀ (ι : Type) [Finite ι], IsClosed {X : L.Sub ι | P X}

end Class

structure Lax (L L' : Lin) where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  map_top {ι : Type} [Finite ι] : toFun (⊤ : L.Sub ι) = ⊤
  map_bot {ι : Type} [Finite ι] : toFun (⊥ : L.Sub ι) = ⊥
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} : X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f

instance : CoeFun (Lax L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨@Lax.toFun _ _⟩

namespace Lax
variable (φ : Lax L L') (X Y : L.Sub ι)
@[simp] alias fgx6_3 := map_top
@[simp] alias fgx6_4 := map_bot

theorem mono {X Y : L.Sub ι} (h : X ≤ Y) : φ X ≤ φ Y := by simpa using φ.le_comap (f := 1) (X := X) (Y := Y) (by simpa using h)
theorem map_le (f : Mat ι κ) : (φ X).map f ≤ φ (X.map f) := map_le_iff.2 (φ.le_comap (map_le_iff.1 le_rfl))
theorem comap_le (f : Mat κ ι) : φ (X.comap f) ≤ (φ X).comap f := φ.le_comap le_rfl
theorem inf_le : φ (X ⊓ Y) ≤ φ X ⊓ φ Y := le_inf (φ.mono inf_le_left) (φ.mono inf_le_right)
theorem sup_le : φ X ⊔ φ Y ≤ φ (X ⊔ Y) := by rw [sup_le_iff]; exact ⟨φ.mono le_sup_left, φ.mono le_sup_right⟩

theorem map_sum {κ : α → Type} [∀ a, Finite (κ a)] {p : ∀ a, Mat ι (κ a)} (hp : Mat.IsSum p) (X : ∀ a, L.Sub (κ a)) :
    φ (inter fun a => (X a).comap (p a)) = inter fun a => (φ (X a)).comap (p a) := by
  obtain ⟨s, hs⟩ := hp
  have := Fintype.ofFinite α
  refine le_antisymm (fun x h => mem_inter.2 fun a => ?_) fun x h => ?_
  · refine φ.le_comap (f := p a) (Y := X a) (fun y hy => ?_) h
    rw [mem_inter] at hy; exact hy a
  rw [← (hs _).2.2 x, finsum_eq_sum_of_fintype]
  refine sum_mem fun a _ => φ.le_comap (f := s a) (X := X a) (fun y hy => mem_inter.2 fun b => ?_) (mem_inter.1 h a)
  obtain rfl | e := eq_or_ne b a
  · rwa [mem_comap, (hs _).1]
  · rw [mem_comap, (hs _).2.1 _ _ _ e]; exact zero_mem _

@[simp] theorem map_sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : φ (sigma X) = sigma fun a => φ (X a) :=
  φ.map_sum (Mat.isSum_pull _ Function.bijective_id) X
@[simp] theorem map_pi (X : α → L.Sub ι) : φ (pi X) = pi fun a => φ (X a) :=
  φ.map_sum (Mat.isSum_pull _ (Equiv.sigmaEquivProd α ι).bijective) X
@[simp] theorem map_right : φ (X.right κ) = (φ X).right κ := φ.map_pi _
@[simp] theorem map_left : φ (X.left κ) = (φ X).left κ :=
  φ.map_sum (Mat.isSum_pull _ ((Equiv.sigmaEquivProd κ ι).trans (.prodComm ..)).bijective) _
@[simp] theorem map_pow (Q : L.Sub Unit) : φ (Q.pow κ) = (φ Q).pow κ :=
  φ.map_sum (Mat.isSum_pull _ ((Equiv.sigmaEquivProd κ Unit).trans (.prodPUnit _)).bijective) _

@[simp] theorem map_reindex (e : ι ≃ κ) : φ (X.reindex e) = (φ X).reindex e :=
  le_antisymm (φ.comap_le ..) (by simp only [reindex_eq_map]; exact φ.map_le ..)

@[simp] theorem map_prod (Y : L.Sub κ) : φ (X.prod Y) = (φ X).prod (φ Y) := by
  refine le_antisymm (le_inf (φ.le_comap inf_le_left) (φ.le_comap inf_le_right)) fun x h => ?_
  convert add_mem (s := φ (X.prod Y)) (φ.le_comap (f := .inl) (X := X) (fun y hy => by simpa using hy) h.1)
    (φ.le_comap (f := .inr) (X := Y) (fun y hy => by simpa using hy) h.2)
  ext (i | i) <;> simp

def comp (ψ : Lax L' L'') (φ : Lax L L') : Lax L L'' := ⟨fun X => ψ (φ X), by simp, by simp, fun h => ψ.le_comap (φ.le_comap h)⟩

@[simp] theorem comp_apply (ψ : Lax L' L'') : ψ.comp φ X = ψ (φ X) := rfl

end Lax

structure Hom (L L' : Lin) extends Lax L L' where
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : toFun (X.map f) = (toFun X).map f
  map_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ) : toFun (X.comap f) = (toFun X).comap f

instance : CoeFun (Hom L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

namespace Hom
variable (φ : Hom L L') (X Y : L.Sub ι)
@[simp] alias fgx6_5 := map_map
@[simp] alias fgx6_6 := map_comap

def mk' (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), F (X ⊓ Y) = F X ⊓ F Y)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), F (X.map f) = (F X).map f)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), F (X.comap f) = (F X).comap f) : Hom L L' where
  toFun := F
  map_top {ι} _ := (comap (0 : Mat ι ι) ⊤).trans (by apply GaussianFoundations.Lin.Sub.ext; intro; simp)
  map_bot {ι} _ := by rw [← Lin.Sub.map_bot (0 : Mat ι ι), map]; exact le_bot_iff.1 (map_le_iff.2 fun x _ => by simp)
  le_comap h := by rw [← comap, ← inf_eq_left, ← inf, inf_eq_left.2 h]
  map_map := map
  map_comap := comap

@[simp] theorem map_sup : φ (X ⊔ Y) = φ X ⊔ φ Y := by simp [Lin.Sub.sup_eq_map]
@[simp] theorem map_inf : φ (X ⊓ Y) = φ X ⊓ φ Y := by
  have e {L : Lin} (X Y : L.Sub ι) : X ⊓ Y = (X.prod Y).comap (.pair 1 1) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
  simp [e]
@[simp] theorem map_finsetInf {β : Type*} (s : Finset β) (X : β → L.Sub ι) : φ (s.inf X) = s.inf fun a => φ (X a) := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem map_finsetSup {β : Type*} (s : Finset β) (X : β → L.Sub ι) : φ (s.sup X) = s.sup fun a => φ (X a) := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem map_inter (X : α → L.Sub ι) : φ (inter X) = inter fun a => φ (X a) := φ.map_finsetInf ..

def id (L : Lin) : Hom L L := ⟨⟨fun X => X, rfl, rfl, fun h => h⟩, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : Hom L' L'') (φ : Hom L L') : Hom L L'' := ⟨ψ.toLax.comp φ.toLax, by simp, by simp⟩

@[simp] theorem id_apply : id L X = X := rfl
@[simp] theorem comp_apply (ψ : Hom L' L'') : ψ.comp φ X = ψ (φ X) := rfl

end Hom

variable [Ranked L] [Ranked L'] [Ranked L'']

structure Spec (L L' : Lin) [Ranked L] [Ranked L'] extends Lax L L' where
  rk_eq {ι : Type} [Finite ι] (X : L.Sub ι) : rk (toFun X) = rk X

instance : CoeFun (Spec L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
@[simp] alias fgx6_7 := Spec.rk_eq

theorem Spec.excess_spec_le (φ : Spec L L') (X Y : L.Sub ι) : exc (φ X) (φ Y) ≤ exc X Y := by
  simpa [exc] using rk_mono (φ.sup_le X Y)
theorem Spec.dist_le (φ : Spec L L') (X Y : L.Sub ι) : dist (φ X) (φ Y) ≤ dist X Y := add_le_add (φ.excess_spec_le ..) (φ.excess_spec_le ..)
theorem Spec.continuous (φ : Spec L L') : Continuous fun X : L.Sub ι => φ X := (LipschitzWith.mk_one φ.dist_le).continuous

structure Emb (L L' : Lin) [Ranked L] [Ranked L'] extends Hom L L' where
  rk_eq {ι : Type} [Finite ι] (X : L.Sub ι) : rk (toFun X) = rk X

instance : CoeFun (Emb L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

namespace Emb
variable (φ : Emb L L') (X Y : L.Sub ι)
@[simp] alias fgx6_8 := rk_eq

@[simp] theorem excess_hom_eq : exc (φ X) (φ Y) = exc X Y := by simp only [exc, ← φ.map_sup, rk_eq]
@[simp] theorem dist_eq : dist (φ X) (φ Y) = dist X Y := by simp [dist_eq_excess_add_excess]
theorem isometry : Isometry fun X : L.Sub ι => φ X := .of_dist_eq φ.dist_eq
theorem continuous : Continuous fun X : L.Sub ι => φ X := φ.isometry.continuous
@[simp] theorem le_iff {X Y : L.Sub ι} : φ X ≤ φ Y ↔ X ≤ Y := by simp only [← excess_eq_zero₂, φ.excess_hom_eq]
@[simp] theorem eq_iff {X Y : L.Sub ι} : φ X = φ Y ↔ X = Y := φ.isometry.injective.eq_iff

def toSpec : Spec L L' := ⟨φ.toLax, φ.rk_eq⟩
def id (L : Lin) [Ranked L] : Emb L L := ⟨.id L, fun _ => rfl⟩
def comp (ψ : Emb L' L'') (φ : Emb L L') : Emb L L'' := ⟨ψ.toHom.comp φ.toHom, by simp⟩

@[simp] theorem toSpec_apply : φ.toSpec X = φ X := rfl
@[simp] theorem id_apply : id L X = X := rfl
@[simp] theorem comp_apply (ψ : Emb L' L'') : ψ.comp φ X = ψ (φ X) := rfl

end Emb
end GaussianFoundations
end
end

-- Defs/TensorSubobjectAxioms.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def Site : Type := ℝ

instance : Uncountable Site := inferInstanceAs (Uncountable ℝ)
instance : DecidableEq Site := Classical.decEq _

class Sited (L : Lin) extends Ranked L where
  perm : Equiv.Perm Site → Emb L L
  perm_one {ι : Type} [Finite ι] (X : L.Sub ι) : perm 1 X = X
  perm_mul {ι : Type} [Finite ι] (g h) (X : L.Sub ι) : perm (g * h) X = perm g (perm h X)
  exists_fixed {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ S : Set Site, S.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → perm g X = X

export Sited (perm perm_one perm_mul)
@[simp] alias fgx7_1 := perm_one

def On [Sited L] (S : Set Site) : Class L where
  Mem X := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → perm g X = X
  top := ⟨∅, by simp⟩
  inf := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ => ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by
    rw [Hom.map_inf, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩
  map := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_map, e g hg]⟩
  comap := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_comap, e g hg]⟩

class Tensor (L : Lin) extends Sited L where
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} : On S X → On Sᶜ Y → rk (X.tens Y) = rk X * rk Y

structure Divisors where
  P : Type
  group : Submodule ℝ (P → ℝ)
  sup_mem {D E : P → ℝ} : D ∈ group → E ∈ group → D ⊔ E ∈ group
  degree : group →ₗ[ℝ] ℝ
  degree_nonneg (D : group) : 0 ≤ D → 0 ≤ degree D

instance (𝒟 : Divisors) : Lattice 𝒟.group :=
  Subtype.lattice (fun _ _ => 𝒟.sup_mem) fun D E h h' => by simpa [neg_sup] using neg_mem (𝒟.sup_mem (neg_mem h) (neg_mem h'))

def Mat.Integral {T : Type} [LE T] (f : Mat ι κ) (D : ι → T) (E : κ → T) : Prop :=
  ∀ k (x : ι → ℤ), (∀ i, D i ≤ E k → x i = 0) → f.app x k = 0

class Degrees (L : Lin) [Ranked L] where
  divisors : Divisors
  Bdl : Class L
  ht {ι : Type} [Finite ι] : L.Sub ι → ℝ
  vol {ι : Type} [Finite ι] (D : ι → divisors.group) (X : L.Sub ι) : ℝ
  dense {ι : Type} [Finite ι] : Dense {X : L.Sub ι | Bdl X}
  closed {ι : Type} [Finite ι] (c : ℝ) : IsClosed {X : L.Sub ι | Bdl X ∧ ht X ≤ c}
  ht_nonneg {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → 0 ≤ ht X
  ht_top {ι : Type} [Finite ι] : ht (⊤ : L.Sub ι) = 0
  ht_prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} : Bdl X → Bdl Y → ht (X.prod Y) = ht X + ht Y
  continuous_vol {ι : Type} [Finite ι] (D : ι → divisors.group) : Continuous (vol D)
  vol_zero {ι : Type} [Finite ι] (X : L.Sub ι) : vol (fun _ => 0) X = 0
  vol_bot {ι : Type} [Finite ι] (D : ι → divisors.group) : vol D (⊥ : L.Sub ι) = 0
  vol_add {ι : Type} [Finite ι] (D E) (X : L.Sub ι) : vol (fun i => D i + E) X = vol D X + rk X * divisors.degree E
  vol_prod {ι κ : Type} [Finite ι] [Finite κ] (D E) (X : L.Sub ι) (Y : L.Sub κ) : vol (Sum.elim D E) (X.prod Y) = vol D X + vol E Y
  vol_diagonal (D E : divisors.group) :
    vol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = divisors.degree (D ⊓ E)
  exact {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E} {X : L.Sub ι} : f.Integral D E → Bdl X →
    vol D X - ht X ≤ (vol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (vol E (X.map f) - ht (X.map f))

export Degrees (Bdl ht vol)

section
variable [Ranked L] [Degrees L]

abbrev Lin.Div (L : Lin) [Ranked L] [Degrees L] : Type := (Degrees.divisors L).group

def ddeg : L.Div →ₗ[ℝ] ℝ := (Degrees.divisors L).degree

def deg (D : ι → L.Div) (X : L.Sub ι) : ℝ := vol D X - ht X

def SlopesLe (D : ι → L.Div) (Y' Y : L.Sub ι) (a : ℝ) : Prop :=
  ∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X - deg D Y' ≤ a * (rk X - rk Y')

def lenAt (V : L.Div) (f : Mat ι κ) (X : L.Sub ι) : ℝ := -vol (Sum.elim (fun _ => 0) fun _ => -V) (X.map (.pair (1 : Mat ι ι) f))

def distAt (V : L.Div) (X Y : L.Sub ι) : ℝ := 2 * lenAt V (.fst + .snd) (X.prod Y) / ddeg V - rk X - rk Y

end

structure IsPacking (Φ : L.Sub (ι ⊕ Unit)) : Prop where
  source : ∃ Q : L.Sub Unit, Φ.map .fst = Q.pow ι
  target : Φ.map .snd = ⊤
  functional : Φ ⊓ ker .fst = ⊥
  injective : Φ ⊓ ker .snd = ⊥

class Invariant (L : Lin) [Sited L] [Degrees L] : Prop where
  bdl_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → Bdl (perm g X)
  ht_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → ht (perm g X) = ht X
  vol_perm {ι : Type} [Finite ι] (g D) (X : L.Sub ι) : vol D (perm g X) = vol D X

class World (L : Lin) extends Tensor L, Complete L, Degrees L, Invariant L where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
  deg_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} :
    On S X → On Sᶜ Y → Bdl X → Bdl Y → deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  slopes_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → Bdl X' → Bdl X → Bdl Y' → Bdl Y → X' ≤ X → Y' ≤ Y →
      let F (p : ι × κ) := D p.1 + E p.2
      deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y') ∧
        ∀ a b, SlopesLe D X' X a → SlopesLe E Y' Y b → SlopesLe F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)

end GaussianFoundations
end
end

-- Classes/IntegerMatrices.lean
section
noncomputable section
namespace GaussianFoundations.Mat
variable {ι ι' κ κ' μ α : Type} {M : Type} [AddCommGroup M]

theorem row_injective : Function.Injective (row : Mat ι κ → _) := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl

theorem app_single [DecidableEq ι] (f : Mat ι κ) (i : ι) (m : M) (k : κ) : f.app (Pi.single i m) k = f.row k i • m := by
  simp +contextual [app, Finsupp.linearCombination_apply, Pi.single_apply]

theorem app_eq_sum [Fintype ι] (f : Mat ι κ) (x : ι → M) (k : κ) : f.app x k = ∑ i, f.row k i • x i := by
  simp [app, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

theorem ext {f g : Mat ι κ} (h : ∀ (x : ι → ℤ) k, f.app x k = g.app x k) : f = g := by
  classical
  apply row_injective; ext k i; simpa [app_single] using h (Pi.single i 1) k

instance [Finite ι] [Finite κ] : Countable (Mat ι κ) := row_injective.countable
instance instSMulNat : SMul ℕ (Mat ι κ) := ⟨fun n f => ⟨n • f.row⟩⟩
instance instSMulInt : SMul ℤ (Mat ι κ) := ⟨fun n f => ⟨n • f.row⟩⟩
instance instAddCommGroup : AddCommGroup (Mat ι κ) :=
  row_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

def appHom (x : ι → M) : Mat ι κ →+ (κ → M) := .mk' (·.app x) (add_app · · x)

@[simp] theorem nsmul_app (n : ℕ) (f : Mat ι κ) (x : ι → M) : (n • f).app x = n • f.app x := map_nsmul (appHom x) n f
@[simp] theorem zsmul_app (n : ℤ) (f : Mat ι κ) (x : ι → M) : (n • f).app x = n • f.app x := map_zsmul (appHom x) n f
@[simp] theorem finsetSum_app {β : Type*} (s : Finset β) (f : β → Mat ι κ) (x : ι → M) :
    (∑ a ∈ s, f a).app x = ∑ a ∈ s, (f a).app x := map_sum (appHom x) f s

@[simp] theorem app_fun_zero (f : Mat ι κ) : f.app (fun _ => (0 : M)) = 0 := map_zero f.app
theorem app_fun_add (f : Mat ι κ) (x y : ι → M) : f.app (fun i => x i + y i) = f.app x + f.app y := map_add f.app x y
theorem app_fun_sub (f : Mat ι κ) (x y : ι → M) : f.app (fun i => x i - y i) = f.app x - f.app y := map_sub f.app x y
theorem app_fun_neg (f : Mat ι κ) (x : ι → M) : f.app (fun i => -x i) = -f.app x := map_neg f.app x

theorem app_pi (f : Mat ι κ) (x : ι → μ → M) (k : κ) : f.app x k = fun m => f.app (fun i => x i m) k :=
  funext fun m => (f.app_natural (Pi.evalAddMonoidHom (fun _ => M) m) x k).symm

theorem app_comm (f : Mat ι ι') (g : Mat κ κ') (x : ι → κ → M) (i' : ι') (k' : κ') :
    f.app (fun i => g.app (x i) k') i' = g.app (fun k => f.app (fun i => x i k) i') k' := by
  rw [← app_pi f x]; exact f.app_natural ((Pi.evalAddMonoidHom (fun _ => M) k').comp g.app) x i'

theorem app_mem {S : Type*} [SetLike S M] [AddSubgroupClass S M] {X : S} (f : Mat ι κ) {x : ι → M} (h : ∀ i, x i ∈ X) (k : κ) :
    f.app x k ∈ X := sum_mem (S := X) (f := fun i => f.row k i • x i) fun i _ => zsmul_mem (h i) _

def ofEntries [Finite ι] (c : κ → ι → ℤ) : Mat ι κ := ⟨fun k => Finsupp.equivFunOnFinite.symm (c k)⟩

@[simp] theorem ofEntries_app [Fintype ι] (c : κ → ι → ℤ) (x : ι → M) : (ofEntries c).app x = fun k => ∑ i, c k i • x i := by
  ext; simp [app_eq_sum, ofEntries]

abbrev swap : Mat (ι ⊕ κ) (κ ⊕ ι) := pull .swap

abbrev copair (f : Mat ι μ) (g : Mat κ μ) : Mat (ι ⊕ κ) μ := f.comp fst + g.comp snd

def prod (f : Mat ι ι') (g : Mat κ κ') : Mat (ι ⊕ κ) (ι' ⊕ κ') := pair (f.comp fst) (g.comp snd)

def tuple (f : α → Mat ι κ) : Mat ι (α × κ) := ⟨fun p => (f p.1).row p.2⟩

def sigmaTuple {κ : α → Type} (f : ∀ a, Mat ι (κ a)) : Mat ι (Σ a, κ a) := ⟨fun p => (f p.1).row p.2⟩

def pi (f : α → Mat ι κ) : Mat (α × ι) (α × κ) := tuple fun a => (f a).comp (pull (a, ·))

def sigma {ι κ : α → Type} (f : ∀ a, Mat (ι a) (κ a)) : Mat (Σ a, ι a) (Σ a, κ a) := sigmaTuple fun a => (f a).comp (pull (⟨a, ·⟩))

def left (κ : Type) (f : Mat ι ι') : Mat (ι × κ) (ι' × κ) := ⟨fun p => (f.comp (pull (·, p.2))).row p.1⟩

def right (ι : Type) (g : Mat κ κ') : Mat (ι × κ) (ι × κ') := pi fun _ => g

def tens (f : Mat ι ι') (g : Mat κ κ') : Mat (ι × κ) (ι' × κ') := (f.left κ').comp (g.right ι)

@[simp] theorem prod_app (f : Mat ι ι') (g : Mat κ κ') (x : ι ⊕ κ → M) :
    (prod f g).app x = Sum.elim (f.app fun i => x (.inl i)) (g.app fun k => x (.inr k)) := by simp [prod]
@[simp] theorem tuple_app (f : α → Mat ι κ) (x : ι → M) : (tuple f).app x = fun p => (f p.1).app x p.2 := rfl
@[simp] theorem sigmaTuple_app {κ : α → Type} (f : ∀ a, Mat ι (κ a)) (x : ι → M) : (sigmaTuple f).app x = fun p => (f p.1).app x p.2 := rfl
@[simp] theorem pi_app (f : α → Mat ι κ) (x : α × ι → M) : (pi f).app x = fun p => (f p.1).app (fun i => x (p.1, i)) p.2 := by simp [pi]
@[simp] theorem sigma_app {ι κ : α → Type} (f : ∀ a, Mat (ι a) (κ a)) (x : (Σ a, ι a) → M) :
    (sigma f).app x = fun p => (f p.1).app (fun i => x ⟨p.1, i⟩) p.2 := by simp [sigma]
@[simp] theorem left_app (f : Mat ι ι') (x : ι × κ → M) : (f.left κ).app x = fun p => f.app (fun i => x (i, p.2)) p.1 := by
  ext p; change (f.comp (pull (·, p.2))).app x p.1 = _; simp
@[simp] theorem right_app (g : Mat κ κ') (x : ι × κ → M) : (g.right ι).app x = fun p => g.app (fun k => x (p.1, k)) p.2 := pi_app ..
@[simp] theorem tens_app (f : Mat ι ι') (g : Mat κ κ') (x : ι × κ → M) :
    (f.tens g).app x = fun p => f.app (fun i => g.app (fun k => x (i, k)) p.2) p.1 := by simp [tens]

theorem tens_eq (f : Mat ι ι') (g : Mat κ κ') : f.tens g = (g.right ι').comp (f.left κ) := by
  apply Mat.ext; intro x p; simpa using app_comm f g (fun i k => x (i, k)) p.1 p.2

def push [Finite ι] (e : ι → κ) : Mat ι κ := open Classical in ofEntries fun k i => if e i = k then 1 else 0

def total (ι : Type) [Finite ι] : Mat ι Unit := ofEntries fun _ _ => 1

def sumFst (α : Type) [Finite α] : Mat (α × ι) ι := (pull ((), ·)).comp ((total α).left ι)

def sumSnd (α : Type) [Finite α] : Mat (ι × α) ι := (pull (·, ())).comp ((total α).right ι)

@[simp] theorem push_app [Fintype ι] [DecidableEq κ] (e : ι → κ) (x : ι → M) : (push e).app x = fun k => ∑ i with e i = k, x i := by
  simp [push, Finset.sum_filter]
@[simp] theorem total_app [Fintype ι] (x : ι → M) : (total ι).app x = fun _ => ∑ i, x i := by simp [total]
@[simp] theorem sumFst_app [Fintype α] (x : α × ι → M) : (sumFst α).app x = fun i => ∑ a, x (a, i) := by simp [sumFst]
@[simp] theorem sumSnd_app [Fintype α] (x : ι × α → M) : (sumSnd α).app x = fun i => ∑ a, x (i, a) := by simp [sumSnd]

end GaussianFoundations.Mat
end
end

-- Classes/DirectSums.lean
section
noncomputable section
namespace GaussianFoundations.Lin.Sub
variable {L : Lin} {ι ι' κ κ' μ α : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] [Finite μ] [Finite α]

section basic
variable {X Y : L.Sub ι} {x y : ι → L.M} {β : Type*}

theorem fun_add_mem (h : x ∈ X) (h' : y ∈ X) : (fun i => x i + y i) ∈ X := add_mem h h'
theorem fun_sub_mem (h : x ∈ X) (h' : y ∈ X) : (fun i => x i - y i) ∈ X := sub_mem h h'
@[simp] theorem fun_neg_mem_iff : (fun i => -x i) ∈ X ↔ x ∈ X := neg_mem_iff (x := x)
theorem fun_sum_mem {s : Finset β} {x : β → ι → L.M} (h : ∀ a ∈ s, x a ∈ X) : (fun i => ∑ a ∈ s, x a i) ∈ X := by
  simpa [Finset.sum_fn] using sum_mem h

theorem fun_app_mem (f : Mat κ μ) {x : κ → ι → L.M} (h : ∀ k, x k ∈ X) (m : μ) : (fun i => f.app (fun k => x k i) m) ∈ X :=
  f.app_pi x m ▸ f.app_mem h m

theorem mem_map_of_mem (f : Mat ι κ) (h : x ∈ X) : f.app x ∈ X.map f := ⟨x, h, rfl⟩
theorem mem_sup_iff_sub : x ∈ X ⊔ Y ↔ ∃ a ∈ X, (fun i => x i - a i) ∈ Y := by
  simp only [mem_sup, ← eq_sub_iff_add_eq', exists_eq_right]; rfl

theorem mem_finsetSup {s : Finset β} {X : β → L.Sub ι} : x ∈ s.sup X ↔ ∃ y : β → ι → L.M, (∀ a, y a ∈ X a) ∧ ∑ a ∈ s, y a = x := by
  classical
  refine ⟨fun h => ?_, fun ⟨y, h, e⟩ => e ▸ sum_mem fun a ha => Finset.le_sup (f := X) ha (h a)⟩
  induction s using Finset.cons_induction generalizing x with
  | empty => exact ⟨0, by simp, by simpa [eq_comm] using h⟩
  | cons a s ha ih =>
    rw [Finset.sup_cons, mem_sup] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    obtain ⟨y, hy, rfl⟩ := ih hv
    refine ⟨Function.update y a u, fun b => ?_, by rw [Finset.sum_cons, Finset.sum_update_of_notMem ha]; simp⟩
    obtain rfl | e := eq_or_ne b a <;> simp [*]

theorem inter_le (X : α → L.Sub ι) (a : α) : inter X ≤ X a := fun _ h => mem_inter.1 h a
@[simp] theorem le_inter_iff {X : α → L.Sub ι} : Y ≤ inter X ↔ ∀ a, Y ≤ X a := by simp [inter]
theorem inter_eq_inf [Fintype α] (X : α → L.Sub ι) : inter X = Finset.univ.inf X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem inter_mono {X Y : α → L.Sub ι} (h : ∀ a, X a ≤ Y a) : inter X ≤ inter Y :=
  le_inter_iff.2 fun a => (inter_le X a).trans (h a)
theorem comap_inter (f : Mat κ ι) (X : α → L.Sub ι) : (inter X).comap f = inter fun a => (X a).comap f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem comap_finsetInf (f : Mat κ ι) (s : Finset β) (X : β → L.Sub ι) : (s.inf X).comap f = s.inf fun a => (X a).comap f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem map_finsetSup (f : Mat ι κ) (s : Finset β) (X : β → L.Sub ι) : (s.sup X).map f = s.sup fun a => (X a).map f := by
  induction s using Finset.cons_induction <;> simp [*, map_sup]
@[simp] theorem map_zero_mat (X : L.Sub ι) : X.map (0 : Mat ι κ) = ⊥ := le_bot_iff.1 (map_le_iff.2 fun x _ => by simp)
@[simp] theorem comap_zero_mat (X : L.Sub ι) : X.comap (0 : Mat κ ι) = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem map_comap_eq (f : Mat κ ι) (X : L.Sub ι) : (X.comap f).map f = map f ⊤ ⊓ X := by simp [← map_inf_comap]

end basic

section reindex
variable (e : ι ≃ κ) (X Y : L.Sub ι)

@[simp] theorem reindex_refl : X.reindex (.refl ι) = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem reindex_reindex (e' : κ ≃ μ) : (X.reindex e).reindex e' = X.reindex (e.trans e') := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

def reindexIso : L.Sub ι ≃o L.Sub κ :=
  Equiv.toOrderIso ⟨reindex e, reindex e.symm, fun _ => by simp, fun _ => by simp⟩ (fun _ _ => comap_mono _) fun _ _ => comap_mono _

@[simp] theorem reindexIso_apply : reindexIso e X = X.reindex e := rfl
theorem reindex_inf : (X ⊓ Y).reindex e = X.reindex e ⊓ Y.reindex e := rfl
theorem reindex_sup : (X ⊔ Y).reindex e = X.reindex e ⊔ Y.reindex e := (reindexIso e).map_sup X Y
@[simp] theorem reindex_top : (⊤ : L.Sub ι).reindex e = ⊤ := rfl
@[simp] theorem reindex_bot : (⊥ : L.Sub ι).reindex e = ⊥ := (reindexIso e).map_bot
theorem map_reindex_eq (f : Mat κ μ) : (X.reindex e).map f = X.map (f.comp (.pull e.symm)) := by
  rw [← map_map]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro x; exact ⟨fun h => ⟨_, mem_reindex.1 h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩
variable {e X Y}
@[simp] theorem reindex_le_reindex : X.reindex e ≤ Y.reindex e ↔ X ≤ Y := (reindexIso e).le_iff_le
@[simp] theorem reindex_inj : X.reindex e = Y.reindex e ↔ X = Y := (reindexIso e).injective.eq_iff
theorem reindex_mono (h : X ≤ Y) : X.reindex e ≤ Y.reindex e := by simpa

end reindex

section prod
variable (X X' : L.Sub ι) (Y Y' : L.Sub κ)

@[simp] theorem map_fst_prod : (X.prod Y).map .fst = X :=
  le_antisymm (map_le_iff.2 inf_le_left) fun x h => ⟨Sum.elim x 0, by simpa using h, by simp⟩
@[simp] theorem map_snd_prod : (X.prod Y).map .snd = Y :=
  le_antisymm (map_le_iff.2 inf_le_right) fun x h => ⟨Sum.elim 0 x, by simpa using h, by simp⟩
theorem comap_pair_prod (f : Mat μ ι) (g : Mat μ κ) : (X.prod Y).comap (f.pair g) = X.comap f ⊓ Y.comap g := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem comap_inl_prod : (X.prod Y).comap .inl = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem comap_inr_prod : (X.prod Y).comap .inr = Y := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem comap_fst : X.comap .fst = X.prod (⊤ : L.Sub κ) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem comap_snd : Y.comap .snd = (⊤ : L.Sub ι).prod Y := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem map_inl : X.map .inl = X.prod (⊥ : L.Sub κ) :=
  le_antisymm (map_le_iff.2 (by simp)) fun x h => ⟨_, (mem_prod.1 h).1, by simp_all [funext_iff]⟩
theorem map_inr : Y.map .inr = (⊥ : L.Sub ι).prod Y :=
  le_antisymm (map_le_iff.2 (by simp)) fun x h => ⟨_, (mem_prod.1 h).2, by simp_all [funext_iff]⟩
@[simp] theorem prod_top : (⊤ : L.Sub ι).prod (⊤ : L.Sub κ) = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem prod_bot : (⊥ : L.Sub ι).prod (⊥ : L.Sub κ) = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff]
theorem prod_inf : (X ⊓ X').prod (Y ⊓ Y') = X.prod Y ⊓ X'.prod Y' := by apply GaussianFoundations.Lin.Sub.ext; intro; simp; tauto
theorem prod_sup : (X ⊔ X').prod (Y ⊔ Y') = X.prod Y ⊔ X'.prod Y' := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_prod, mem_sup_iff_sub]
  exact ⟨fun ⟨⟨a, h, h'⟩, b, k, k'⟩ => ⟨Sum.elim a b, ⟨h, k⟩, h', k'⟩, fun ⟨a, h, h'⟩ => ⟨⟨_, h.1, h'.1⟩, _, h.2, h'.2⟩⟩
theorem prod_eq_sup : X.prod Y = X.map .inl ⊔ Y.map .inr := by simp [map_inl, map_inr, ← prod_sup]
theorem map_copair_prod (f : Mat ι μ) (g : Mat κ μ) : (X.prod Y).map (f.copair g) = X.map f ⊔ Y.map g := by
  simp only [prod_eq_sup, map_sup, map_map]; congr 2 <;> (apply GaussianFoundations.Mat.ext; intro _ _) <;> simp
theorem prod_map (f : Mat ι ι') (g : Mat κ κ') : (X.map f).prod (Y.map g) = (X.prod Y).map (f.prod g) := by
  simp only [prod_eq_sup, map_sup, map_map]; congr 2 <;> (apply GaussianFoundations.Mat.ext; intro _ _) <;> simp
theorem prod_comap (f : Mat ι' ι) (g : Mat κ' κ) : (X.comap f).prod (Y.comap g) = (X.prod Y).comap (f.prod g) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem prod_comm : (X.prod Y).reindex (.sumComm ι κ) = Y.prod X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [and_comm]
theorem inf_eq_comap : X ⊓ X' = (X.prod X').comap (.pair 1 1) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
variable {X X' Y Y'}
theorem prod_mono (h : X ≤ X') (h' : Y ≤ Y') : X.prod Y ≤ X'.prod Y' := by unfold prod; exact inf_le_inf (comap_mono _ h) (comap_mono _ h')
@[simp] theorem prod_le_prod : X.prod Y ≤ X'.prod Y' ↔ X ≤ X' ∧ Y ≤ Y' :=
  ⟨fun h => ⟨by simpa using map_mono .fst h, by simpa using map_mono .snd h⟩, fun h => prod_mono h.1 h.2⟩
@[simp] theorem prod_inj : X.prod Y = X'.prod Y' ↔ X = X' ∧ Y = Y' := by simp only [le_antisymm_iff, prod_le_prod]; tauto

end prod

section sigma
variable {ι κ : α → Type} [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (X Y : ∀ a, L.Sub (ι a))

@[simp] theorem sigma_top : (sigma fun a => (⊤ : L.Sub (ι a))) = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem sigma_bot : (sigma fun a => (⊥ : L.Sub (ι a))) = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff, Sigma.forall]
theorem sigma_inf : (sigma fun a => X a ⊓ Y a) = sigma X ⊓ sigma Y := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [forall_and]
theorem sigma_sup : (sigma fun a => X a ⊔ Y a) = sigma X ⊔ sigma Y := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_sigma, mem_sup_iff_sub]
  exact ⟨fun h => by choose y h h' using h; exact ⟨fun p => y p.1 p.2, h, h'⟩, fun ⟨y, h, h'⟩ a => ⟨_, h a, h' a⟩⟩
theorem sigma_comap (f : ∀ a, Mat (κ a) (ι a)) : (sigma fun a => (X a).comap (f a)) = (sigma X).comap (.sigma f) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem sigma_map (f : ∀ a, Mat (ι a) (κ a)) : (sigma fun a => (X a).map (f a)) = (sigma X).map (.sigma f) := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_sigma, mem_map]
  exact ⟨fun h => by choose y h h' using h; exact ⟨fun p => y p.1 p.2, h, by simp [h']⟩, fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩⟩
@[simp] theorem map_pull_sigma (a : α) : (sigma X).map (.pull (⟨a, ·⟩)) = X a := by
  classical
  refine le_antisymm (map_le_iff.2 (inter_le _ a)) fun x h =>
    ⟨fun p => Pi.single (M := fun a => ι a → L.M) a x p.1 p.2, mem_sigma.2 fun b => ?_, by simp⟩
  obtain rfl | e := eq_or_ne b a <;> simp [*]
variable {X Y}
theorem sigma_mono (h : ∀ a, X a ≤ Y a) : sigma X ≤ sigma Y := inter_mono fun a => comap_mono _ (h a)
@[simp] theorem sigma_le_sigma : sigma X ≤ sigma Y ↔ ∀ a, X a ≤ Y a :=
  ⟨fun h a => by simpa using map_mono (.pull (⟨a, ·⟩)) h, sigma_mono⟩

end sigma

section pi
variable (X Y : α → L.Sub ι)

theorem pi_eq_sigma : pi X = (sigma X).reindex (.sigmaEquivProd α ι) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem pi_top : (pi fun _ : α => (⊤ : L.Sub ι)) = ⊤ := by simp [pi_eq_sigma]
@[simp] theorem pi_bot : (pi fun _ : α => (⊥ : L.Sub ι)) = ⊥ := by simp [pi_eq_sigma]
theorem pi_inf : (pi fun a => X a ⊓ Y a) = pi X ⊓ pi Y := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [forall_and]
theorem pi_sup : (pi fun a => X a ⊔ Y a) = pi X ⊔ pi Y := by simp only [pi_eq_sigma, sigma_sup, reindex_sup]
theorem pi_comap (f : α → Mat κ ι) : (pi fun a => (X a).comap (f a)) = (pi X).comap (.pi f) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem pi_map (f : α → Mat ι κ) : (pi fun a => (X a).map (f a)) = (pi X).map (.pi f) := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_pi, mem_map]
  exact ⟨fun h => by choose y h h' using h; exact ⟨fun p => y p.1 p.2, h, by simp [h']⟩, fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩⟩
@[simp] theorem map_pull_pi (a : α) : (pi X).map (.pull (a, ·)) = X a := by
  rw [pi_eq_sigma, map_reindex_eq, ← map_pull_sigma X a]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp
theorem comap_tuple_pi (f : α → Mat κ ι) : (pi X).comap (.tuple f) = inter fun a => (X a).comap (f a) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem inter_eq_comap : inter X = (pi X).comap (.pull Prod.snd) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem map_sumFst_pi [Fintype α] : (pi X).map (.sumFst α) = Finset.univ.sup X := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_pi, mem_map, mem_finsetSup, Mat.sumFst_app, Finset.sum_fn]
  exact ⟨fun ⟨y, h⟩ => ⟨fun a i => y (a, i), h⟩, fun ⟨y, h⟩ => ⟨fun p => y p.1 p.2, h⟩⟩
variable {X Y}
@[simp] theorem pi_le_pi : pi X ≤ pi Y ↔ ∀ a, X a ≤ Y a := by simp [pi_eq_sigma]
@[simp] theorem pi_inj : pi X = pi Y ↔ ∀ a, X a = Y a := by simp [le_antisymm_iff, forall_and]
theorem pi_mono (h : ∀ a, X a ≤ Y a) : pi X ≤ pi Y := by simpa

end pi

section copies
variable (X X' : L.Sub ι) (Y Y' : L.Sub κ) (Q Q' : L.Sub Unit) {β : Type*} (s : Finset β)

theorem left_eq_right : X.left κ = (X.right κ).reindex (.prodComm κ ι) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem pow_eq_right : Q.pow κ = (Q.right κ).reindex (.prodPUnit κ) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem pow_unit : Q.pow Unit = Q := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Unique.forall_iff]
@[simp] theorem pow_left : (Q.pow ι).left κ = Q.pow (ι × κ) := by apply GaussianFoundations.Lin.Sub.ext; intro; simpa using forall_comm
@[simp] theorem pow_right : (Q.pow κ).right ι = Q.pow (ι × κ) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem pow_sum : Q.pow (ι ⊕ κ) = (Q.pow ι).prod (Q.pow κ) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem pow_reindex (e : ι ≃ κ) : (Q.pow ι).reindex e = Q.pow κ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [e.surjective.forall]

@[simp] theorem right_top : (⊤ : L.Sub ι).right κ = ⊤ := pi_top
@[simp] theorem right_bot : (⊥ : L.Sub ι).right κ = ⊥ := pi_bot
@[simp] theorem left_top : (⊤ : L.Sub ι).left κ = ⊤ := by simp [left_eq_right]
@[simp] theorem left_bot : (⊥ : L.Sub ι).left κ = ⊥ := by simp [left_eq_right]
@[simp] theorem pow_top : (⊤ : L.Sub Unit).pow κ = ⊤ := by simp [pow_eq_right]
@[simp] theorem pow_bot : (⊥ : L.Sub Unit).pow κ = ⊥ := by simp [pow_eq_right]
theorem right_inf : (X ⊓ X').right κ = X.right κ ⊓ X'.right κ := pi_inf ..
theorem right_sup : (X ⊔ X').right κ = X.right κ ⊔ X'.right κ := pi_sup ..
theorem left_inf : (X ⊓ X').left κ = X.left κ ⊓ X'.left κ := by simp only [left_eq_right, right_inf, reindex_inf]
theorem left_sup : (X ⊔ X').left κ = X.left κ ⊔ X'.left κ := by simp only [left_eq_right, right_sup, reindex_sup]
theorem pow_inf : (Q ⊓ Q').pow κ = Q.pow κ ⊓ Q'.pow κ := by simp only [pow_eq_right, right_inf, reindex_inf]
theorem pow_sup : (Q ⊔ Q').pow κ = Q.pow κ ⊔ Q'.pow κ := by simp only [pow_eq_right, right_sup, reindex_sup]
theorem right_finsetInf (X : β → L.Sub ι) : (s.inf X).right κ = s.inf fun a => (X a).right κ := by
  induction s using Finset.cons_induction <;> simp [*, right_inf]
theorem right_finsetSup (X : β → L.Sub ι) : (s.sup X).right κ = s.sup fun a => (X a).right κ := by
  induction s using Finset.cons_induction <;> simp [*, right_sup]
theorem left_finsetInf (X : β → L.Sub ι) : (s.inf X).left κ = s.inf fun a => (X a).left κ := by
  induction s using Finset.cons_induction <;> simp [*, left_inf]
theorem left_finsetSup (X : β → L.Sub ι) : (s.sup X).left κ = s.sup fun a => (X a).left κ := by
  induction s using Finset.cons_induction <;> simp [*, left_sup]
theorem pow_finsetInf (Q : β → L.Sub Unit) : (s.inf Q).pow κ = s.inf fun a => (Q a).pow κ := by
  induction s using Finset.cons_induction <;> simp [*, pow_inf]
theorem pow_finsetSup (Q : β → L.Sub Unit) : (s.sup Q).pow κ = s.sup fun a => (Q a).pow κ := by
  induction s using Finset.cons_induction <;> simp [*, pow_sup]

theorem right_map (f : Mat ι ι') : (X.map f).right κ = (X.right κ).map (f.right κ) := pi_map ..
theorem right_comap (f : Mat ι' ι) : (X.comap f).right κ = (X.right κ).comap (f.right κ) := pi_comap ..
theorem left_comap (f : Mat ι' ι) : (X.comap f).left κ = (X.left κ).comap (f.left κ) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem left_map (f : Mat ι ι') : (X.map f).left κ = (X.left κ).map (f.left κ) := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_left, mem_map]
  exact ⟨fun h => by choose y h h' using h; exact ⟨fun p => y p.2 p.1, h, by simp [h']⟩, fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩⟩

theorem left_le_comap (g : Mat κ κ') : X.left κ ≤ (X.left κ').comap (g.right ι) := fun x h => by
  simpa using fun_app_mem g (mem_left.1 h)
theorem right_le_comap (g : Mat κ κ') : X.right κ ≤ (X.right κ').comap (g.left ι) := fun x h => by
  simpa using fun_app_mem g (mem_right.1 h)
theorem pow_le_comap (g : Mat κ κ') : Q.pow κ ≤ (Q.pow κ').comap g := fun x h => by
  simpa using fun_app_mem g (mem_pow.1 h)

@[simp] theorem tens_top : X.tens (⊤ : L.Sub κ) = X.left κ := by simp [tens]
@[simp] theorem top_tens : (⊤ : L.Sub ι).tens Y = Y.right ι := by simp [tens]
@[simp] theorem tens_bot : X.tens (⊥ : L.Sub κ) = ⊥ := by simp [tens]
@[simp] theorem bot_tens : (⊥ : L.Sub ι).tens Y = ⊥ := by simp [tens]
theorem tens_inf : (X ⊓ X').tens (Y ⊓ Y') = X.tens Y ⊓ X'.tens Y' := by simp only [tens, left_inf, right_inf, inf_inf_inf_comm]
theorem tens_comm : (X.tens Y).reindex (.prodComm ι κ) = Y.tens X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [and_comm]
theorem tens_assoc (Z : L.Sub μ) : ((X.tens Y).tens Z).reindex (.prodAssoc ι κ μ) = X.tens (Y.tens Z) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp; aesop
theorem tens_unit : (X.tens Q).reindex (.prodPUnit ι) = X ⊓ Q.pow ι := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

variable {X X' Y Y' Q Q'}
theorem right_mono (h : X ≤ X') : X.right κ ≤ X'.right κ := pi_mono fun _ => h
theorem left_mono (h : X ≤ X') : X.left κ ≤ X'.left κ := inter_mono fun _ => comap_mono _ h
theorem pow_mono (h : Q ≤ Q') : Q.pow κ ≤ Q'.pow κ := inter_mono fun _ => comap_mono _ h
theorem tens_mono (h : X ≤ X') (h' : Y ≤ Y') : X.tens Y ≤ X'.tens Y' := inf_le_inf (left_mono h) (right_mono h')
variable [Nonempty κ]
@[simp] theorem right_le_right : X.right κ ≤ X'.right κ ↔ X ≤ X' := by simp [right]
@[simp] theorem left_le_left : X.left κ ≤ X'.left κ ↔ X ≤ X' := by simp [left_eq_right]
@[simp] theorem pow_le_pow_iff : Q.pow κ ≤ Q'.pow κ ↔ Q ≤ Q' := by simp [pow_eq_right]
@[simp] theorem right_inj : X.right κ = X'.right κ ↔ X = X' := by simp [le_antisymm_iff]
@[simp] theorem left_inj : X.left κ = X'.left κ ↔ X = X' := by simp [le_antisymm_iff]
@[simp] theorem pow_inj : Q.pow κ = Q'.pow κ ↔ Q = Q' := by simp [le_antisymm_iff]

end copies
end GaussianFoundations.Lin.Sub
end
end

-- Classes/Metric.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology

section lattice
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (s : Finset β) (a b : β → α)

theorem exc_finsetSup_le_sum : exc (s.sup a) (s.sup b) ≤ ∑ i ∈ s, exc (a i) (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => simp only [Finset.sup_cons, Finset.sum_cons]; grw [excess_sup_sup, h]
theorem exc_finsetInf_le_sum₂ : exc (s.inf a) (s.inf b) ≤ ∑ i ∈ s, exc (a i) (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => simp only [Finset.inf_cons, Finset.sum_cons]; grw [excess_inf_inf, h]
theorem dist_finsetSup : dist (s.sup a) (s.sup b) ≤ ∑ i ∈ s, dist (a i) (b i) := by
  simp only [dist_eq_excess_add_excess, Finset.sum_add_distrib]; exact add_le_add (exc_finsetSup_le_sum ..) (exc_finsetSup_le_sum ..)
theorem dist_finsetInf : dist (s.inf a) (s.inf b) ≤ ∑ i ∈ s, dist (a i) (b i) := by
  simp only [dist_eq_excess_add_excess, Finset.sum_add_distrib]; exact add_le_add (exc_finsetInf_le_sum₂ ..) (exc_finsetInf_le_sum₂ ..)
@[simp] theorem dist_bot (a : α) : dist a ⊥ = rk a := by simp [dist_eq_rk]
@[simp] theorem bot_dist (a : α) : dist ⊥ a = rk a := by simp [dist_eq_rk]
theorem rk_inf_eq_dist (a b : α) : rk (a ⊓ b) = (rk a + rk b - dist a b) / 2 := by rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]
theorem rk_sup_eq_dist (a b : α) : rk (a ⊔ b) = (rk a + rk b + dist a b) / 2 := by rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]

end lattice

variable {L : Lin} [Ranked L] {ι κ α : Type} [Finite ι] [Finite κ]

section
variable (X X' : L.Sub ι) (Y Y' : L.Sub κ) (Q Q' : L.Sub Unit)

@[simp] theorem excess_reindex (e : ι ≃ κ) : exc (X.reindex e) (X'.reindex e) = exc X X' := by simp [exc, ← reindex_sup]
@[simp] theorem excess_prod₂ : exc (X.prod Y) (X'.prod Y') = exc X X' + exc Y Y' := by
  rw [exc, ← Lin.Sub.prod_sup]; simp only [rk_prod, exc]; ring
@[simp] theorem excess_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X Y : ∀ a, L.Sub (ι a)) :
    exc (sigma X) (sigma Y) = ∑ a, exc (X a) (Y a) := by simp [exc, ← sigma_sup]
@[simp] theorem excess_pi₂ [Fintype α] (X Y : α → L.Sub ι) : exc (pi X) (pi Y) = ∑ a, exc (X a) (Y a) := by simp [exc, ← pi_sup]
@[simp] theorem excess_left₂ : exc (X.left κ) (X'.left κ) = Nat.card κ * exc X X' := by simp [exc, ← left_sup, mul_sub]
@[simp] theorem excess_right₃ : exc (X.right κ) (X'.right κ) = Nat.card κ * exc X X' := by simp [exc, ← right_sup, mul_sub]
@[simp] theorem excess_pow : exc (Q.pow κ) (Q'.pow κ) = Nat.card κ * exc Q Q' := by simp [exc, ← Lin.Sub.pow_sup, mul_sub]
theorem excess_inter_le_sum [Fintype α] (X Y : α → L.Sub ι) : exc (inter X) (inter Y) ≤ ∑ a, exc (X a) (Y a) := by
  simpa only [inter_eq_inf] using exc_finsetInf_le_sum₂ _ X Y
theorem excess_tens_le_card : exc (X.tens Y) (X'.tens Y') ≤ Nat.card κ * exc X X' + Nat.card ι * exc Y Y' :=
  (excess_inf_inf ..).trans (by simp)

@[simp] theorem dist_reindex (e : ι ≃ κ) : dist (X.reindex e) (X'.reindex e) = dist X X' := by simp [dist_eq_excess_add_excess]
@[simp] theorem dist_prod : dist (X.prod Y) (X'.prod Y') = dist X X' + dist Y Y' := by simp [dist_eq_excess_add_excess]; ring
@[simp] theorem dist_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X Y : ∀ a, L.Sub (ι a)) :
    dist (sigma X) (sigma Y) = ∑ a, dist (X a) (Y a) := by simp [dist_eq_excess_add_excess, Finset.sum_add_distrib]
@[simp] theorem dist_pi [Fintype α] (X Y : α → L.Sub ι) : dist (pi X) (pi Y) = ∑ a, dist (X a) (Y a) := by
  simp [dist_eq_excess_add_excess, Finset.sum_add_distrib]
@[simp] theorem dist_left : dist (X.left κ) (X'.left κ) = Nat.card κ * dist X X' := by simp [dist_eq_excess_add_excess, mul_add]
@[simp] theorem dist_right : dist (X.right κ) (X'.right κ) = Nat.card κ * dist X X' := by simp [dist_eq_excess_add_excess, mul_add]
@[simp] theorem dist_pow : dist (Q.pow κ) (Q'.pow κ) = Nat.card κ * dist Q Q' := by simp [dist_eq_excess_add_excess, mul_add]
theorem dist_inter [Fintype α] (X Y : α → L.Sub ι) : dist (inter X) (inter Y) ≤ ∑ a, dist (X a) (Y a) := by
  simpa only [inter_eq_inf] using dist_finsetInf _ X Y
theorem dist_tens_le_card : dist (X.tens Y) (X'.tens Y') ≤ Nat.card κ * dist X X' + Nat.card ι * dist Y Y' :=
  (dist_inf_inf ..).trans (by simp)

theorem rk_eq_card {X : L.Sub ι} : rk X = Nat.card ι ↔ X = ⊤ := ⟨fun h => eq_of_le_of_rk_le le_top (by simp [h]), fun h => by simp [h]⟩

end

namespace Lin.Sub
variable [Finite α] {T : Type*} {X : T → L.Sub ι} {Y : T → L.Sub κ}

section
variable [TopologicalSpace T]

theorem continuous_reindex (e : ι ≃ κ) : Continuous (reindex (L := L) e) := continuous_comap _
theorem continuous_prod (h : Continuous X) (h' : Continuous Y) : Continuous fun t => (X t).prod (Y t) := by unfold prod; (have fRule := @continuous_comap; fun_prop)
theorem continuous_inter : Continuous (inter : (α → L.Sub ι) → _) := .finset_inf_apply fun a _ => continuous_apply a
theorem continuous_piSub : Continuous (pi : (α → L.Sub ι) → _) := by unfold pi; (have fRule := @continuous_inter; have fR := @continuous_comap; fun_prop)
theorem continuous_sigmaSub {ι : α → Type} [∀ a, Finite (ι a)] : Continuous (sigma : (∀ a, L.Sub (ι a)) → _) := by
  unfold sigma; (have fRule := @continuous_inter; have fR := @continuous_comap; fun_prop)
theorem continuous_left : Continuous (left κ : L.Sub ι → _) := by unfold left; (have fRule := @continuous_comap; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_inter; fun_prop))
theorem continuous_right : Continuous (right κ : L.Sub ι → _) := by unfold right; (have fRule := @continuous_comap; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_piSub; fun_prop))
theorem continuous_powSub : Continuous (pow κ : L.Sub Unit → _) := by unfold pow; (have fRule := @continuous_piSub; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_inter; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; fun_prop)))
theorem continuous_tens (h : Continuous X) (h' : Continuous Y) : Continuous fun t => (X t).tens (Y t) := by unfold tens; (have fR := @continuous_left; have fS := @continuous_right; fun_prop)

end

variable {l : Filter T} {X₀ : L.Sub ι} {Y₀ : L.Sub κ}

theorem tendsto_mapSub (f : Mat ι κ) (h : Tendsto X l (𝓝 X₀)) : Tendsto (fun t => (X t).map f) l (𝓝 (X₀.map f)) :=
  ((continuous_map f).tendsto _).comp h
theorem tendsto_comapSub (f : Mat κ ι) (h : Tendsto X l (𝓝 X₀)) : Tendsto (fun t => (X t).comap f) l (𝓝 (X₀.comap f)) :=
  ((continuous_comap f).tendsto _).comp h
theorem tendsto_prod (h : Tendsto X l (𝓝 X₀)) (h' : Tendsto Y l (𝓝 Y₀)) : Tendsto (fun t => (X t).prod (Y t)) l (𝓝 (X₀.prod Y₀)) :=
  (tendsto_comapSub _ h).inf_nhds (tendsto_comapSub _ h')
theorem tendsto_inter {X : T → α → L.Sub ι} {X₀ : α → L.Sub ι} (h : ∀ a, Tendsto (X · a) l (𝓝 (X₀ a))) :
    Tendsto (fun t => inter (X t)) l (𝓝 (inter X₀)) := (continuous_inter.tendsto _).comp (tendsto_pi_nhds.2 h)
theorem tendsto_piSub {X : T → α → L.Sub ι} {X₀ : α → L.Sub ι} (h : ∀ a, Tendsto (X · a) l (𝓝 (X₀ a))) :
    Tendsto (fun t => pi (X t)) l (𝓝 (pi X₀)) := tendsto_inter fun a => tendsto_comapSub _ (h a)
theorem tendsto_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : T → ∀ a, L.Sub (ι a)} {X₀ : ∀ a, L.Sub (ι a)}
    (h : ∀ a, Tendsto (X · a) l (𝓝 (X₀ a))) : Tendsto (fun t => sigma (X t)) l (𝓝 (sigma X₀)) := tendsto_inter fun a => tendsto_comapSub _ (h a)
theorem tendsto_left (h : Tendsto X l (𝓝 X₀)) : Tendsto (fun t => (X t).left κ) l (𝓝 (X₀.left κ)) := (continuous_left.tendsto _).comp h
theorem tendsto_right (h : Tendsto X l (𝓝 X₀)) : Tendsto (fun t => (X t).right κ) l (𝓝 (X₀.right κ)) := (continuous_right.tendsto _).comp h
theorem tendsto_powSub {Q : T → L.Sub Unit} {Q₀} (h : Tendsto Q l (𝓝 Q₀)) : Tendsto (fun t => (Q t).pow κ) l (𝓝 (Q₀.pow κ)) :=
  (continuous_powSub.tendsto _).comp h
theorem tendsto_tens (h : Tendsto X l (𝓝 X₀)) (h' : Tendsto Y l (𝓝 Y₀)) : Tendsto (fun t => (X t).tens (Y t)) l (𝓝 (X₀.tens Y₀)) :=
  (tendsto_left h).inf_nhds (tendsto_right h')

end Lin.Sub
end GaussianFoundations
end
end

-- Classes/GeneratedClasses.lean
section
noncomputable section
private abbrev topologicalClosure {α : Type*} [TopologicalSpace α] (s : Set α) := closure s
namespace GaussianFoundations.Class
open Lin.Sub Filter Topology
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {P Q C : Class L} {X : L.Sub ι} {I : Sort*}

theorem ext (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), P X ↔ Q X) : P = Q := by
  cases P; cases Q; congr; ext; exact h ..

theorem le_def : P ≤ Q ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → Q X := .rfl

instance : PartialOrder (Class L) where
  le_antisymm _ _ h h' := ext fun _ _ _ => ⟨fun x => h x, fun x => h' x⟩

instance : InfSet (Class L) where
  sInf S := ⟨fun X => ∀ P ∈ S, P X, fun P _ => P.top, fun h h' P m => P.inf (h P m) (h' P m), fun h P m => P.map (h P m),
    fun h P m => P.comap (h P m)⟩

instance instCompleteLattice : CompleteLattice (Class L) where
  __ := completeLatticeOfInf (Class L) fun _ => ⟨fun P m _ _ _ h => h P m, fun _ h _ _ _ x _ m => h m x⟩
  inf P Q := ⟨fun X => P X ∧ Q X, ⟨P.top, Q.top⟩, fun h h' => ⟨P.inf h.1 h'.1, Q.inf h.2 h'.2⟩, fun h => ⟨P.map h.1, Q.map h.2⟩,
    fun h => ⟨P.comap h.1, Q.comap h.2⟩⟩
  inf_le_left _ _ _ _ _ h := h.1
  inf_le_right _ _ _ _ _ h := h.2
  le_inf _ _ _ h h' _ _ _ x := ⟨h x, h' x⟩
  top := ⟨fun _ => True, trivial, fun _ => id, id, id⟩
  le_top _ _ _ _ _ := trivial

@[simp] theorem top_apply : (⊤ : Class L) X := trivial
@[simp] theorem inf_apply : (P ⊓ Q) X ↔ P X ∧ Q X := .rfl
@[simp] theorem sInf_apply {S : Set (Class L)} : (sInf S) X ↔ ∀ P ∈ S, P X := .rfl
@[simp] theorem iInf_apply {P : I → Class L} : (⨅ i, P i) X ↔ ∀ i, P i X := by simp [iInf]

theorem iSup_apply [Nonempty I] {P : I → Class L} (d : Directed (· ≤ ·) P) : (⨆ i, P i) X ↔ ∃ i, P i X := by
  let U : Class L := ⟨fun X => ∃ i, P i X, by simp,
    fun ⟨i, h⟩ ⟨j, h'⟩ => (d i j).imp fun k l => (P k).inf (l.1 h) (l.2 h'), .imp fun i => (P i).map, .imp fun i => (P i).comap⟩
  exact ⟨fun h => iSup_le (a := U) (fun i _ _ _ h => ⟨i, h⟩) h, fun ⟨i, h⟩ => le_iSup P i h⟩

def preimage (φ : Hom L' L) (P : Class L) : Class L' :=
  ⟨fun X => P (φ X), by simp, fun h h' => by simpa using P.inf h h', fun h => by simpa using P.map h, fun h => by simpa using P.comap h⟩

def image (φ : Hom L L') (P : Class L) : Class L' where
  Mem Y := ∃ X, P X ∧ φ X = Y
  top := ⟨⊤, by simp⟩
  inf := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, P.inf h h', by simp [e, e']⟩
  map {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.map (f := f) h, by simp [e]⟩
  comap {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.comap (f := f) h, by simp [e]⟩

def equalizer (φ ψ : Hom L L') : Class L :=
  ⟨fun X => φ X = ψ X, by simp, fun h h' => by simp [h, h'], fun h => by simp [h], fun h => by simp [h]⟩

@[simp] theorem preimage_apply {φ : Hom L' L} {X : L'.Sub ι} : P.preimage φ X ↔ P (φ X) := .rfl
@[simp] theorem image_apply {φ : Hom L L'} {Y : L'.Sub ι} : P.image φ Y ↔ ∃ X, P X ∧ φ X = Y := .rfl
@[simp] theorem equalizer_apply {φ ψ : Hom L L'} : equalizer φ ψ X ↔ φ X = ψ X := .rfl

variable {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] {A : ∀ g, L.Sub (σ g)}

def gen (A : ∀ g, L.Sub (σ g)) : Class L := sInf {P | ∀ g, P (A g)}

def adjoin (C : Class L) (A : ∀ g, L.Sub (σ g)) : Class L := C ⊔ gen A

@[simp] theorem gen_self (A : ∀ g, L.Sub (σ g)) (g : G) : gen A (A g) := fun _ h => h g
theorem gen_le : gen A ≤ P ↔ ∀ g, P (A g) := ⟨fun h g => h (gen_self A g), fun h => sInf_le h⟩
theorem adjoin_le : C.adjoin A ≤ P ↔ C ≤ P ∧ ∀ g, P (A g) := by rw [adjoin, sup_le_iff, gen_le]
theorem le_adjoin (C : Class L) (A : ∀ g, L.Sub (σ g)) : C ≤ C.adjoin A := le_sup_left
@[simp] theorem adjoin_self (C : Class L) (A : ∀ g, L.Sub (σ g)) (g : G) : C.adjoin A (A g) := (adjoin_le.1 le_rfl).2 g
@[simp] theorem bot_adjoin : (⊥ : Class L).adjoin A = gen A := bot_sup_eq _
theorem adjoin_mono (h : P ≤ Q) : P.adjoin A ≤ Q.adjoin A := sup_le_sup_right h _

section induction
variable {p : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop}

def sep (P : Class L) (p : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop) (top : ∀ {ι : Type} [Finite ι], p (⊤ : L.Sub ι))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), P X → P Y → p X → p Y → p (X ⊓ Y))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), P X → p X → p (X.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), P X → p X → p (X.comap f)) : Class L :=
  ⟨fun X => P X ∧ p X, ⟨P.top, top⟩, fun h h' => ⟨P.inf h.1 h'.1, inf _ _ h.1 h'.1 h.2 h'.2⟩, fun h => ⟨P.map h.1, map _ _ h.1 h.2⟩,
    fun h => ⟨P.comap h.1, comap _ _ h.1 h.2⟩⟩

theorem adjoin_induction (h : C.adjoin A X) (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → p X) (gen : ∀ g, p (A g))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), C.adjoin A X → C.adjoin A Y → p X → p Y → p (X ⊓ Y))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), C.adjoin A X → p X → p (X.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), C.adjoin A X → p X → p (X.comap f)) : p X :=
  ((adjoin_le (P := (C.adjoin A).sep p (const _ C.top) inf map comap)).2
    ⟨fun _ _ _ h => ⟨C.le_adjoin A h, const _ h⟩, fun g => ⟨C.adjoin_self A g, gen g⟩⟩ h).2

theorem gen_induction (h : gen A X) (top : ∀ {ι : Type} [Finite ι], p (⊤ : L.Sub ι)) (self : ∀ g, p (A g))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), gen A X → gen A Y → p X → p Y → p (X ⊓ Y))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), gen A X → p X → p (X.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), gen A X → p X → p (X.comap f)) : p X :=
  ((gen_le (P := (gen A).sep p top inf map comap)).2 (fun g => ⟨gen_self A g, self g⟩) h).2

end induction

theorem exists_finset {P : G → Class L} (h : (⨆ g, P g) X) : ∃ s : Finset G, (⨆ g ∈ s, P g) X := by
  classical
  have m : Monotone fun s : Finset G => ⨆ g ∈ s, P g := fun s t h => biSup_mono fun _ m => h m
  rwa [iSup_eq_iSup_finset, iSup_apply m.directed_le] at h

theorem adjoin_finset (h : C.adjoin A X) : ∃ s : Finset G, C.adjoin (fun g : s => A g) X := by
  classical
  let P (s : Finset G) := C.adjoin fun g : s => A g
  have m : Monotone P := fun s t h => adjoin_le.2 ⟨le_adjoin .., fun g => C.adjoin_self (fun g : t => A g) ⟨g, h g.2⟩⟩
  refine (iSup_apply m.directed_le).1 ((adjoin_le (C := C) (A := A) (P := ⨆ s, P s)).2 ⟨le_iSup_of_le ∅ (le_adjoin _ _), fun g => le_iSup P {g} ?_⟩ h)
  exact C.adjoin_self (fun g' : ({g} : Finset G) => A g') ⟨g, by simp⟩

variable [Ranked L]

def closure (P : Class L) : Class L where
  Mem X := X ∈ topologicalClosure {Y | P Y}
  top := subset_closure P.top
  inf h h' := map_mem_closure₂ continuous_inf h h' fun _ h _ h' => P.inf h h'
  map h := map_mem_closure (continuous_map _) h fun _ => P.map
  comap h := map_mem_closure (continuous_comap _) h fun _ => P.comap

theorem closure_apply : P.closure X ↔ X ∈ topologicalClosure {Y | P Y} := .rfl
theorem closure_iff : P.closure X ↔ ∀ ε > 0, ∃ Y, P Y ∧ dist X Y < ε := Metric.mem_closure_iff
theorem closure_iff_seq : P.closure X ↔ ∃ Y : ℕ → L.Sub ι, (∀ n, P (Y n)) ∧ Tendsto Y atTop (𝓝 X) := mem_closure_iff_seq_limit
theorem le_closure (P : Class L) : P ≤ P.closure := fun _ _ _ h => subset_closure h
theorem closed_closure (P : Class L) : P.closure.Closed := fun _ _ => isClosed_closure
theorem Closed.closure_le (c : Q.Closed) : P.closure ≤ Q ↔ P ≤ Q :=
  ⟨P.le_closure.trans, fun h _ _ _ x => closure_minimal (t := {X | Q X}) (fun _ x => h x) (c _) x⟩
theorem Closed.closure_eq (c : P.Closed) : P.closure = P := (c.closure_le.2 le_rfl).antisymm P.le_closure
@[simp] theorem closure_closure : P.closure.closure = P.closure := P.closed_closure.closure_eq
theorem closure_mono (h : P ≤ Q) : P.closure ≤ Q.closure := Q.closed_closure.closure_le.2 (h.trans Q.le_closure)

theorem closed_top : (⊤ : Class L).Closed := fun _ _ => isClosed_univ
theorem Closed.inf (c : P.Closed) (c' : Q.Closed) : (P ⊓ Q).Closed := fun ι _ => (c ι).inter (c' ι)
theorem closed_iInf {P : I → Class L} (c : ∀ i, (P i).Closed) : (⨅ i, P i).Closed := fun ι _ => by
  convert isClosed_iInter (fun i => c i ι) using 1; ext; simp
theorem Closed.of_tendsto (c : P.Closed) {T : Type*} {l : Filter T} [l.NeBot] {Y : T → L.Sub ι} (t : Tendsto Y l (𝓝 X))
    (h : ∀ᶠ n in l, P (Y n)) : P X := (c ι).mem_of_tendsto t h
theorem Closed.of_dist (c : P.Closed) (h : ∀ ε > 0, ∃ Y, P Y ∧ dist X Y < ε) : P X := c.closure_eq ▸ closure_iff.2 h
theorem Closed.preimage [Ranked L'] (c : P.Closed) (φ : Emb L' L) : (P.preimage φ.toHom).Closed := fun ι _ => (c ι).preimage φ.continuous
theorem Closed.image [Ranked L'] [Complete L] (c : P.Closed) (φ : Emb L L') : (P.image φ.toHom).Closed := fun ι _ =>
  φ.isometry.isClosedEmbedding.isClosedMap _ (c ι)
theorem closed_equalizer [Ranked L'] (φ ψ : Emb L L') : (equalizer φ.toHom ψ.toHom).Closed := fun _ _ => isClosed_eq φ.continuous ψ.continuous

theorem closure_induction {p : L.Sub ι → Prop} (h : P.closure X) (closed : IsClosed {X | p X}) (mem : ∀ X, P X → p X) : p X :=
  closure_minimal (s := {X : L.Sub ι | P X}) (t := {X | p X}) (fun _ a => mem _ a) closed h

def span (C : Class L) (A : ∀ g, L.Sub (σ g)) : Class L := (C.adjoin A).closure

theorem closed_span (C : Class L) (A : ∀ g, L.Sub (σ g)) : (C.span A).Closed := closed_closure _
theorem adjoin_le_span (C : Class L) (A : ∀ g, L.Sub (σ g)) : C.adjoin A ≤ C.span A := le_closure _
theorem le_span (C : Class L) (A : ∀ g, L.Sub (σ g)) : C ≤ C.span A := (C.le_adjoin A).trans (le_closure _)
@[simp] theorem span_self (C : Class L) (A : ∀ g, L.Sub (σ g)) (g : G) : C.span A (A g) := le_closure _ (C.adjoin_self A g)
theorem Closed.span_le (c : P.Closed) : C.span A ≤ P ↔ C ≤ P ∧ ∀ g, P (A g) := c.closure_le.trans adjoin_le
theorem span_mono (h : P ≤ Q) : P.span A ≤ Q.span A := closure_mono (adjoin_mono h)

theorem span_le_span {H : Type*} {τ : H → Type} [∀ h, Finite (τ h)] {B : ∀ h, L.Sub (τ h)} (h : ∀ g, C.span B (A g)) : C.span A ≤ C.span B :=
  (C.closed_span B).span_le.2 ⟨C.le_span B, h⟩
theorem span_comp_le {H : Type*} (e : H → G) : (C.span fun h => A (e h)) ≤ C.span A := span_le_span fun _ => C.span_self A _
theorem span_comp {H : Type*} {e : H → G} (s : e.Surjective) : (C.span fun h => A (e h)) = C.span A :=
  (span_comp_le e).antisymm (span_le_span (s.forall.2 (C.span_self fun h => A (e h))))

theorem exists_countable {P : G → Class L} (h : (⨆ g, P g).closure X) : ∃ S : Set G, S.Countable ∧ (⨆ g ∈ S, P g).closure X := by
  obtain ⟨Y, h, t⟩ := closure_iff_seq.1 h
  choose s h using fun n => exists_finset (h n)
  refine ⟨⋃ n, s n, Set.countable_iUnion fun n => (s n).countable_toSet, closure_iff_seq.2 ⟨Y, fun n => ?_, t⟩⟩
  exact biSup_mono (f := P) (fun g m => Set.mem_iUnion_of_mem n m) (h n)

theorem span_countable (h : C.span A X) : ∃ S : Set G, S.Countable ∧ C.span (fun g : S => A g) X := by
  obtain ⟨Y, h, t⟩ := closure_iff_seq.1 h
  choose s h using fun n => adjoin_finset (h n)
  refine ⟨⋃ n, s n, Set.countable_iUnion fun n => (s n).countable_toSet, (closed_span _ _).of_tendsto t (.of_forall fun n => ?_)⟩
  exact span_comp_le (A := fun g : ⋃ n, (s n : Set G) => A g) (fun g : s n => ⟨g, Set.mem_iUnion_of_mem n g.2⟩) (le_closure _ (h n))

end GaussianFoundations.Class
end
end

-- Classes/PartialEmbeddings.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Lin.Sub Filter Topology
variable {L L' L'' : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {P Q : Class L} {P' : Class L'} {X Y : L.Sub ι}

structure GaussianFoundations.PHom (P : Class L) (L' : Lin) where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  map_inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : P X → P Y → toFun (X ⊓ Y) = toFun X ⊓ toFun Y
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : P X → toFun (X.map f) = (toFun X).map f
  map_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub κ} : P X → toFun (X.comap f) = (toFun X).comap f

instance : CoeFun (PHom P L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨@PHom.toFun _ _ _⟩

def GaussianFoundations.Hom.toPHom (φ : Hom L L') (P : Class L) : PHom P L' := ⟨fun X => φ X, by simp, by simp, by simp⟩

@[simp] theorem GaussianFoundations.Hom.toPHom_apply (φ : Hom L L') : φ.toPHom P X = φ X := rfl

namespace GaussianFoundations.PHom
end GaussianFoundations.PHom
section
open GaussianFoundations GaussianFoundations.PHom
variable (φ : PHom P L')
@[simp] alias fgx36_1 := GaussianFoundations.PHom.map_inf
@[simp] alias fgx36_2 := GaussianFoundations.PHom.map_map
@[simp] alias fgx36_3 := GaussianFoundations.PHom.map_comap

@[simp] theorem GaussianFoundations.PHom.map_top : φ (⊤ : L.Sub ι) = ⊤ := (φ.map_comap (0 : Mat ι ι) P.top).trans (comap_zero_mat _)
@[simp] theorem GaussianFoundations.PHom.map_bot : φ (⊥ : L.Sub ι) = ⊥ := by simpa only [map_zero_mat] using φ.map_map (0 : Mat ι ι) P.top
@[simp] theorem GaussianFoundations.PHom.map_prod {Y : L.Sub κ} (h : P X) (h' : P Y) : φ (X.prod Y) = (φ X).prod (φ Y) := by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [prod]
@[simp] theorem GaussianFoundations.PHom.map_sup (h : P X) (h' : P Y) : φ (X ⊔ Y) = φ X ⊔ φ Y := by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [Lin.Sub.sup_eq_map]
theorem GaussianFoundations.PHom.mono (h : P X) (h' : P Y) (l : X ≤ Y) : φ X ≤ φ Y := by rw [← inf_eq_left, ← φ.map_inf h h', inf_eq_left.2 l]
@[simp] theorem GaussianFoundations.PHom.map_finsetInf {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : φ (s.inf X) = s.inf fun a => φ (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simp only [Finset.inf_cons, φ.map_inf h.1 (P.finsetInf h.2), ih h.2]
@[simp] theorem GaussianFoundations.PHom.map_finsetSup {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : φ (s.sup X) = s.sup fun a => φ (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simp only [Finset.sup_cons, φ.map_sup h.1 (P.finsetSup h.2), ih h.2]
@[simp] theorem GaussianFoundations.PHom.map_inter {X : α → L.Sub ι} (h : ∀ a, P (X a)) : φ (inter X) = inter fun a => φ (X a) := φ.map_finsetInf fun a _ => h a
@[simp] theorem GaussianFoundations.PHom.map_reindex (e : ι ≃ κ) (h : P X) : φ (X.reindex e) = (φ X).reindex e := φ.map_comap _ h
@[simp] theorem GaussianFoundations.PHom.map_pi {X : α → L.Sub ι} (h : ∀ a, P (X a)) : φ (pi X) = pi fun a => φ (X a) :=
  (φ.map_inter fun a => P.comap (h a)).trans (by simp [h, Lin.Sub.pi])
@[simp] theorem GaussianFoundations.PHom.map_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, P (X a)) :
    φ (sigma X) = sigma fun a => φ (X a) := (φ.map_inter fun a => P.comap (h a)).trans (by simp [h, sigma])
@[simp] theorem GaussianFoundations.PHom.map_left (h : P X) : φ (X.left κ) = (φ X).left κ := (φ.map_inter fun _ => P.comap h).trans (by simp [h, left])
@[simp] theorem GaussianFoundations.PHom.map_right (h : P X) : φ (X.right κ) = (φ X).right κ := φ.map_pi fun _ => h
@[simp] theorem GaussianFoundations.PHom.map_pow {Q : L.Sub Unit} (h : P Q) : φ (Q.pow κ) = (φ Q).pow κ := (φ.map_inter fun _ => P.comap h).trans (by simp [h, pow])
@[simp] theorem GaussianFoundations.PHom.map_tens {Y : L.Sub κ} (h : P X) (h' : P Y) : φ (X.tens Y) = (φ X).tens (φ Y) := by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [tens]

def GaussianFoundations.PHom.id (P : Class L) : PHom P L := (Hom.id L).toPHom P

def GaussianFoundations.PHom.restrict (l : Q ≤ P) : PHom Q L' :=
  ⟨fun X => φ X, fun h h' => φ.map_inf (l h) (l h'), fun f _ h => φ.map_map f (l h), fun f _ h => φ.map_comap f (l h)⟩

def GaussianFoundations.PHom.preimage (P' : Class L') : Class L :=
  P.sep (fun X => P' (φ X)) (by simp) (fun _ _ h h' => φ.map_inf h h' ▸ P'.inf) (fun f _ h => φ.map_map f h ▸ P'.map)
    fun f _ h => φ.map_comap f h ▸ P'.comap

def GaussianFoundations.PHom.range : Class L' where
  Mem Y := ∃ X, P X ∧ φ X = Y
  top := ⟨⊤, by simp⟩
  inf := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, P.inf h h', by rw [φ.map_inf h h', e, e']⟩
  map {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.map (f := f) h, by rw [φ.map_map f h, e]⟩
  comap {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.comap (f := f) h, by rw [φ.map_comap f h, e]⟩

def GaussianFoundations.PHom.equalizer (ψ : PHom Q L') : Class L :=
  (P ⊓ Q).sep (fun X => φ X = ψ X) (by simp) (by simp +contextual) (by simp +contextual) (by simp +contextual)

def GaussianFoundations.PHom.comp (ψ : PHom P' L'') (φ : PHom P L') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P' (φ X)) : PHom P L'' :=
  ⟨fun X => ψ (φ X), fun h h' => by rw [φ.map_inf h h', ψ.map_inf (m h) (m h')], fun f _ h => by rw [φ.map_map f h, ψ.map_map f (m h)],
    fun f _ h => by rw [φ.map_comap f h, ψ.map_comap f (m h)]⟩

@[simp] theorem GaussianFoundations.PHom.id_apply : id P X = X := rfl
@[simp] theorem GaussianFoundations.PHom.restrict_apply (l : Q ≤ P) : φ.restrict l X = φ X := rfl
@[simp] theorem GaussianFoundations.PHom.preimage_apply : φ.preimage P' X ↔ P X ∧ P' (φ X) := .rfl
theorem GaussianFoundations.PHom.range_apply {Y : L'.Sub ι} : φ.range Y ↔ ∃ X, P X ∧ φ X = Y := .rfl
@[simp] theorem GaussianFoundations.PHom.range_self (h : P X) : φ.range (φ X) := ⟨X, h, rfl⟩
@[simp] theorem GaussianFoundations.PHom.equalizer_apply (ψ : PHom Q L') : φ.equalizer ψ X ↔ (P X ∧ Q X) ∧ φ X = ψ X := .rfl
@[simp] theorem GaussianFoundations.PHom.comp_apply (ψ : PHom P' L'') (m) : ψ.comp φ m X = ψ (φ X) := rfl

def GaussianFoundations.PHom.toHom (φ : PHom (⊤ : Class L) L') : Hom L L' := .mk' (fun X => φ X) (by simp) (by simp) (by simp)

@[simp] theorem GaussianFoundations.PHom.toHom_apply (φ : PHom (⊤ : Class L) L') : φ.toHom X = φ X := rfl

end

variable [Ranked L] [Ranked L'] [Ranked L'']

structure GaussianFoundations.PartialRankEmbedding (P : Class L) (L' : Lin) [Ranked L'] extends PHom P L' where
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → rk (toFun X) = rk X

instance : CoeFun (PartialRankEmbedding P L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

def GaussianFoundations.Emb.toPartialRankEmbedding (φ : Emb L L') (P : Class L) : PartialRankEmbedding P L' := ⟨φ.toPHom P, by simp⟩

@[simp] theorem GaussianFoundations.Emb.toPEmb_apply (φ : Emb L L') : φ.toPartialRankEmbedding P X = φ X := rfl

namespace GaussianFoundations.PartialRankEmbedding
end GaussianFoundations.PartialRankEmbedding
section
open GaussianFoundations GaussianFoundations.PartialRankEmbedding
variable (φ : PartialRankEmbedding P L')
@[simp] alias fgx36_4 := rk_eq

@[simp] theorem GaussianFoundations.PartialRankEmbedding.exc_apply_apply (h : P X) (h' : P Y) : exc (φ X) (φ Y) = exc X Y := by rw [exc, exc, ← φ.map_sup h h', φ.rk_eq h', φ.rk_eq (P.sup h h')]
@[simp] theorem GaussianFoundations.PartialRankEmbedding.dist_eq (h : P X) (h' : P Y) : dist (φ X) (φ Y) = dist X Y := by simp [dist_eq_excess_add_excess, h, h']
@[simp] theorem GaussianFoundations.PartialRankEmbedding.le_iff (h : P X) (h' : P Y) : φ X ≤ φ Y ↔ X ≤ Y := by simp only [← excess_eq_zero₂, φ.exc_apply_apply h h']
@[simp] theorem GaussianFoundations.PartialRankEmbedding.eq_iff (h : P X) (h' : P Y) : φ X = φ Y ↔ X = Y := by simp [le_antisymm_iff, h, h']
theorem GaussianFoundations.PartialRankEmbedding.lipschitzOn : LipschitzOnWith 1 (fun X : L.Sub ι => φ X) {X | P X} := .mk_one fun _ h _ h' => (φ.dist_eq h h').le
theorem GaussianFoundations.PartialRankEmbedding.continuousOn : ContinuousOn (fun X : L.Sub ι => φ X) {X | P X} := φ.lipschitzOn.continuousOn
theorem GaussianFoundations.PartialRankEmbedding.continuous {T : Type*} [TopologicalSpace T] {X : T → L.Sub ι} (h : ∀ t, P (X t)) (c : Continuous X) : Continuous fun t => φ (X t) :=
  φ.continuousOn.comp_continuous c h
theorem GaussianFoundations.PartialRankEmbedding.uniformContinuous {T : Type*} [UniformSpace T] {X : T → L.Sub ι} (h : ∀ t, P (X t)) (c : UniformContinuous X) :
    UniformContinuous fun t => φ (X t) := by
  simpa only [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero, φ.dist_eq (h _) (h _)] using c
theorem GaussianFoundations.PartialRankEmbedding.tendsto_iff {T : Type*} {l : Filter T} {Y : T → L.Sub ι} (h : ∀ᶠ t in l, P (Y t)) (h' : P X) :
    Tendsto (fun t => φ (Y t)) l (𝓝 (φ X)) ↔ Tendsto Y l (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero, tendsto_iff_dist_tendsto_zero (a := X)]; exact tendsto_congr' (h.mono fun _ h => φ.dist_eq h h')

def GaussianFoundations.PartialRankEmbedding.id (P : Class L) : PartialRankEmbedding P L := ⟨.id P, fun _ => rfl⟩
def GaussianFoundations.PartialRankEmbedding.restrict (l : Q ≤ P) : PartialRankEmbedding Q L' := ⟨φ.toPHom.restrict l, fun h => φ.rk_eq (l h)⟩
def GaussianFoundations.PartialRankEmbedding.comp (ψ : PartialRankEmbedding P' L'') (φ : PartialRankEmbedding P L') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P' (φ X)) : PartialRankEmbedding P L'' :=
  ⟨ψ.toPHom.comp φ.toPHom m, fun h => (ψ.rk_eq (m h)).trans (φ.rk_eq h)⟩
def GaussianFoundations.Emb.compPEmb (ψ : Emb L' L'') (φ : PartialRankEmbedding P L') : PartialRankEmbedding P L'' := (ψ.toPartialRankEmbedding ⊤).comp φ fun _ _ _ _ => trivial
def GaussianFoundations.PartialRankEmbedding.compEmb (ψ : PartialRankEmbedding P' L'') (φ : Emb L L') (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), P' (φ X)) : Emb L L'' :=
  ⟨(ψ.comp (φ.toPartialRankEmbedding ⊤) fun _ _ X _ => m X).toHom, fun X => (ψ.rk_eq (m X)).trans (φ.rk_eq X)⟩

@[simp] theorem GaussianFoundations.PartialRankEmbedding.id_apply : id P X = X := rfl
@[simp] theorem GaussianFoundations.PartialRankEmbedding.restrict_apply (l : Q ≤ P) : φ.restrict l X = φ X := rfl
@[simp] theorem GaussianFoundations.PartialRankEmbedding.comp_apply (ψ : PartialRankEmbedding P' L'') (m) : ψ.comp φ m X = ψ (φ X) := rfl
@[simp] theorem GaussianFoundations.Emb.compPEmb_apply (ψ : Emb L' L'') : ψ.compPEmb φ X = ψ (φ X) := rfl
@[simp] theorem GaussianFoundations.PartialRankEmbedding.compEmb_apply (ψ : PartialRankEmbedding P' L'') (φ : Emb L L') (m) : ψ.compEmb φ m X = ψ (φ X) := rfl

private theorem GaussianFoundations.PartialRankEmbedding.inv_apply (h : P X) : Function.invFunOn (fun X : L.Sub ι => φ X) {X | P X} (φ X) = X :=
  Set.InjOn.leftInvOn_invFunOn (f := fun X : L.Sub ι => φ X) (s := {X | P X}) (fun _ h _ h' => (φ.eq_iff h h').1) h

def GaussianFoundations.PartialRankEmbedding.symm : PartialRankEmbedding φ.range L where
  toFun := Function.invFunOn (fun X => φ X) {X | P X}
  map_inf := by rintro _ _ _ _ ⟨X, h, rfl⟩ ⟨Y, h', rfl⟩; simp only [← φ.map_inf h h', φ.inv_apply, h, h', P.inf h h']
  map_map := by rintro _ _ _ _ f _ ⟨X, h, rfl⟩; simp only [← φ.map_map f h, φ.inv_apply, h, P.map h]
  map_comap := by rintro _ _ _ _ f _ ⟨X, h, rfl⟩; simp only [← φ.map_comap f h, φ.inv_apply, h, P.comap h]
  rk_eq := by rintro _ _ _ ⟨X, h, rfl⟩; simp only [φ.inv_apply h, φ.rk_eq h]

@[simp] theorem GaussianFoundations.PartialRankEmbedding.symm_apply_apply (h : P X) : φ.symm (φ X) = X := φ.inv_apply h
@[simp] theorem GaussianFoundations.PartialRankEmbedding.symm_mem {Y : L'.Sub ι} : φ.range Y → P (φ.symm Y) := by rintro ⟨X, h, rfl⟩; simp [h]
@[simp] theorem GaussianFoundations.PartialRankEmbedding.apply_symm_apply {Y : L'.Sub ι} : φ.range Y → φ (φ.symm Y) = Y := by rintro ⟨X, h, rfl⟩; simp [h]

theorem GaussianFoundations.PartialRankEmbedding.closed_range [Complete L] (c : P.Closed) : φ.range.Closed := fun ι _ => by
  have := (c ι).completeSpace_coe
  convert (Isometry.of_dist_eq (f := fun X : {X : L.Sub ι | P X} => φ X.1) fun X Y => φ.dist_eq X.2 Y.2).isClosedEmbedding.isClosed_range using 1
  ext; simp [PHom.range_apply]

theorem GaussianFoundations.PartialRankEmbedding.closed_preimage (c : P.Closed) (c' : P'.Closed) : (φ.preimage P').Closed := fun ι _ =>
  φ.continuousOn.preimage_isClosed_of_isClosed (c ι) (c' ι)

end
end
end
end

-- Sites/Supports.lean
section
noncomputable section
namespace GaussianFoundations
open Set Function Filter Topology Equiv
variable {α β : Type*} {S T A : Set Site} {g h : Perm Site}

namespace Site

theorem exists_new (α : Type*) [Countable α] (hA : A.Countable) : ∃ u : α → Site, Injective u ∧ ∀ a, u a ∉ A := by
  have : Aᶜ.Infinite := fun h => not_countable_univ (α := Site) (by simpa using hA.union h.countable)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  exact ⟨fun a => this.natEmbedding _ (f a), Subtype.val_injective.comp ((Embedding.injective _).comp hf),
    fun a => (this.natEmbedding _ (f a)).2⟩

theorem exists_extend (hS : S.Countable) {f : Site → Site} (hf : InjOn f S) : ∃ g : Perm Site, ∀ s ∈ S, g s = f s := by
  obtain ⟨g, hg⟩ := Cardinal.extend_function_of_lt ⟨_, hf.injective⟩ (hS.le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩
  exact ⟨g, fun s h => hg ⟨s, h⟩⟩

theorem exists_perm [Countable α] {u v : α → Site} (h : ∀ a b, u a = u b ↔ v a = v b) : ∃ g : Perm Site, ∀ a, g (u a) = v a := by
  have e a : extend u v id (u a) = v a := FactorsThrough.extend_apply (fun a b => (h a b).1) _ _
  obtain ⟨g, hg⟩ := exists_extend (countable_range u) (f := extend u v id) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; simp [e, h])
  exact ⟨g, fun a => (hg _ ⟨a, rfl⟩).trans (e a)⟩

theorem exists_glue [Countable α] {T : α → Set Site} (hT : ∀ a, (T a).Countable) (g : α → Perm Site)
    (hd : Pairwise fun a b => Disjoint (T a) (T b)) (hg : Pairwise fun a b => Disjoint (g a '' T a) (g b '' T b)) :
    ∃ k : Perm Site, ∀ a, ∀ s ∈ T a, k s = g a s := by
  have := fun a => (hT a).to_subtype
  obtain ⟨k, hk⟩ := exists_perm (u := fun p : Σ a, T a => p.2) (v := fun p => g p.1 p.2) fun ⟨a, s⟩ ⟨b, t⟩ => by
    obtain rfl | n := eq_or_ne a b
    · simp
    · exact iff_of_false ((hd n).ne_of_mem s.2 t.2) ((hg n).ne_of_mem ⟨s, s.2, rfl⟩ ⟨t, t.2, rfl⟩)
  exact ⟨k, fun a s h => hk ⟨a, s, h⟩⟩

theorem exists_glue₂ (hS : S.Countable) (hT : T.Countable) (g h : Perm Site) (hd : Disjoint S T) (hg : Disjoint (g '' S) (h '' T)) :
    ∃ k : Perm Site, (∀ s ∈ S, k s = g s) ∧ ∀ s ∈ T, k s = h s := by
  obtain ⟨k, hk⟩ := exists_glue (T := fun b => cond b S T) (by simp [*]) (fun b => cond b g h)
    (by simp [Pairwise, hd, hd.symm]) (by simp [Pairwise, hg, hg.symm])
  exact ⟨k, hk true, hk false⟩

theorem image_of_fix (hg : ∀ s ∈ S, g s = s) : g '' S = S := EqOn.image_eq_self hg

def large : Filter (Set Site) := .ofCountableInter {p | ∃ A : Set Site, A.Countable ∧ ∀ S, A ⊆ S → S.Countable → S ∈ p}
  (fun F hF h => by
    choose! A hA e using h
    exact ⟨⋃ p ∈ F, A (a := p), hF.biUnion hA, fun S hS c p hp => e hp S (iUnion₂_subset_iff.1 hS p hp) c⟩)
  fun _ _ ⟨A, hA, e⟩ h => ⟨A, hA, fun S hS c => h (e S hS c)⟩

instance : CountableInterFilter large := countableInter_ofCountableInter ..

theorem eventually_subset (hA : A.Countable) : ∀ᶠ S in large, A ⊆ S := ⟨A, hA, fun _ h _ => h⟩

theorem exists_large {p : Set Site → Prop} (h : ∀ᶠ S in large, p S) : ∃ S : Set Site, S.Countable ∧ p S :=
  let ⟨A, hA, e⟩ := h; ⟨A, hA, e A le_rfl hA⟩

end Site

structure Copies (S T : Set Site) (g : α → Perm Site) : Prop where
  fix (a) : ∀ s ∈ S, g a s = s
  disjoint : Disjoint S T
  pairwise : Pairwise fun a b => Disjoint (g a '' T) (g b '' T)

theorem Copies.shared {g : α → Perm Site} (c : Copies S T g) (a) : Disjoint S (g a '' T) := by
  simpa only [Site.image_of_fix (c.fix a)] using (disjoint_image_iff (g a).injective).2 c.disjoint

theorem Copies.comp {g : α → Perm Site} (c : Copies S T g) {e : β → α} (he : Injective e) : Copies S T fun b => g (e b) :=
  ⟨fun _ => c.fix _, c.disjoint, c.pairwise.comp_of_injective he⟩

theorem Copies.mono {g : α → Perm Site} (c : Copies S T g) {S' T'} (hS : S' ⊆ S) (hT : T' ⊆ T) : Copies S' T' g :=
  ⟨fun a s h => c.fix a s (hS h), c.disjoint.mono hS hT, fun _ _ n => (c.pairwise n).mono (image_mono hT) (image_mono hT)⟩

theorem exists_copies (α : Type*) [Countable α] (hS : S.Countable) (hT : T.Countable) (hA : A.Countable) (hd : Disjoint S T) :
    ∃ g : α → Perm Site, Copies S T g ∧ ∀ a, Disjoint A (g a '' T) := by
  have := hS.to_subtype
  have := hT.to_subtype
  obtain ⟨u, hu, new⟩ := Site.exists_new (α × T) (hS.union hA)
  have ne (s : S) p : s.1 ≠ u p := fun h => new p (.inl (h ▸ s.2))
  have ne' (s : S) (t : T) : s.1 ≠ t := hd.ne_of_mem s.2 t.2
  choose g hg using fun a => Site.exists_perm (α := S ⊕ T) (u := Sum.elim (↑) (↑)) (v := Sum.elim (↑) fun t => u (a, t)) (by
    rintro (s | s) (t | t) <;> simp [ne, ne', (ne _ _).symm, (ne' _ _).symm, hu.eq_iff, Subtype.ext_iff])
  have e a s (h : s ∈ T) : g a s = u (a, ⟨s, h⟩) := hg a (.inr ⟨s, h⟩)
  refine ⟨g, ⟨fun a s h => hg a (.inl ⟨s, h⟩), hd, fun a b n => ?_⟩, fun a => disjoint_right.2 ?_⟩
  · exact disjoint_image_image fun s hs t ht => by simp [e, hs, ht, hu.eq_iff, n]
  · rintro _ ⟨s, hs, rfl⟩ h; exact new _ (.inr (e a s hs ▸ h))

theorem exists_copy (hS : S.Countable) (hT : T.Countable) (hA : A.Countable) (hd : Disjoint S T) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ Disjoint A (g '' T) :=
  let ⟨g, c, h⟩ := exists_copies Unit hS hT hA hd; ⟨g (), c.fix _, h _⟩

theorem Site.exists_disjoint (hT : T.Countable) (hA : A.Countable) : ∃ g : Perm Site, Disjoint A (g '' T) :=
  (exists_copy countable_empty hT hA (by simp)).imp fun _ => And.right

theorem Copies.exists_conj [Countable α] {g g' : α → Perm Site} (c : Copies S T g) (c' : Copies S T g') (hS : S.Countable)
    (hT : T.Countable) : ∃ k : Perm Site, (∀ s ∈ S, k s = s) ∧ ∀ a, ∀ s ∈ S ∪ T, k (g a s) = g' a s := by
  have d {g : α → Perm Site} (c : Copies S T g) : Pairwise fun a b : Option α => Disjoint (a.elim S (g · '' T)) (b.elim S (g · '' T)) := by
    rintro (_ | a) (_ | b) n
    exacts [(n rfl).elim, c.shared b, (c.shared a).symm, c.pairwise (by simpa using n)]
  obtain ⟨k, hk⟩ := Site.exists_glue (by rintro (_ | a); exacts [hS, hT.image _]) (fun a => a.elim 1 fun a => g' a * (g a)⁻¹) (d c) (by
    intro a b n; convert d c' n using 1 <;> [cases a; cases b] <;> simp [image_image])
  refine ⟨k, hk none, fun a s h => h.elim (fun h => ?_) fun h => by simpa using hk (some a) _ ⟨s, h, rfl⟩⟩
  rw [c.fix a s h, c'.fix a s h]; exact hk none s h

variable {L : Lin} [Sited L] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι}

@[simp] theorem perm_inv_perm (g : Perm Site) (X : L.Sub ι) : perm g⁻¹ (perm g X) = X := by simp [← perm_mul]
@[simp] theorem perm_perm_inv (g : Perm Site) (X : L.Sub ι) : perm g (perm g⁻¹ X) = X := by simp [← perm_mul]
@[simp] theorem perm_tens (g : Perm Site) (X : L.Sub ι) (Y : L.Sub κ) : perm g (X.tens Y) = (perm g X).tens (perm g Y) := by
  simp [Lin.Sub.tens]

namespace On

theorem mono (hX : On S X) (h : S ⊆ T) : On T X := let ⟨A, hA, e⟩ := hX; ⟨A, hA.trans h, e⟩
theorem inl (hX : On S X) : On (S ∪ T) X := mono hX subset_union_left
theorem inr (hX : On T X) : On (S ∪ T) X := mono hX subset_union_right
theorem compl (hX : On T X) (h : Disjoint S T) : On Sᶜ X := mono hX h.subset_compl_left

theorem fixed (hX : On S X) (hg : ∀ s ∈ S, g s = s) : perm g X = X := let ⟨_, hA, _, e⟩ := hX; e g fun s h => hg s (hA h)

theorem congr (hX : On S X) (e : ∀ s ∈ S, g s = h s) : perm g X = perm h X := by
  simpa [perm_mul] using congrArg (perm h ·) (fixed hX (g := h⁻¹ * g) fun s hs => by simp [e s hs])

theorem image (hX : On S X) (g : Perm Site) : On (g '' S) (perm g X) := by
  obtain ⟨A, hA, c, e⟩ := hX
  refine ⟨g '' A, image_mono hA, c.image _, fun k hk => ?_⟩
  rw [← perm_mul]; exact congr (S := A) ⟨A, le_rfl, c, e⟩ fun s hs => hk _ ⟨s, hs, rfl⟩

theorem copy (hX : On (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) : On (S ∪ g '' T) (perm g X) := by
  simpa only [image_union, Site.image_of_fix hg] using image hX g

theorem exists_countable (hX : On S X) : ∃ T ⊆ S, T.Countable ∧ On T X := let ⟨A, hA, c, e⟩ := hX; ⟨A, hA, c, A, le_rfl, c, e⟩

theorem exists_countable_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (hX : ∀ a, On S (X a)) :
    ∃ T ⊆ S, T.Countable ∧ ∀ a, On T (X a) := by
  choose T hT c h using fun a => exists_countable (hX a)
  exact ⟨⋃ a, T a, iUnion_subset hT, countable_iUnion c, fun a => mono (h a) (subset_iUnion T a)⟩

theorem inter (hS : On S X) (hT : On T X) : On (S ∩ T) X := by
  obtain ⟨A, hA, cA, oA⟩ := exists_countable hS
  obtain ⟨B, hB, cB, oB⟩ := exists_countable hT
  refine ⟨A ∩ B, inter_subset_inter hA hB, cA.mono inter_subset_left, fun g hg => ?_⟩
  have cD : (B \ A).Countable := cB.mono fun _ h => h.1
  obtain ⟨h, fix, d⟩ := exists_copy cA cD (cA.union (cA.image g)) disjoint_sdiff_right
  rw [disjoint_union_left] at d
  obtain ⟨k, k1, k2⟩ := Site.exists_glue₂ cA (cD.image h) g 1 d.1 (by simpa using d.2)
  rw [← congr oA k1]
  refine fixed (fixed oA fix ▸ image oB h) ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m, k1 s m, hg s ⟨m, hs⟩]
  · exact k2 _ ⟨s, ⟨hs, m⟩, rfl⟩

theorem of_copy (hX : On (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) (hd : Disjoint T (g '' T)) (e : perm g X = X) : On S X := by
  have := inter hX (e ▸ copy hX hg)
  rwa [← union_inter_distrib_left, hd.inter_eq, union_empty] at this

theorem of_copies (hX : On (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) (hh : ∀ s ∈ S, h s = s) (hd : Disjoint (g '' T) (h '' T))
    (e : perm g X = perm h X) : On S X := by
  have := inter (copy hX hg) (e ▸ copy hX hh)
  rw [← union_inter_distrib_left, hd.inter_eq, union_empty] at this
  rwa [(perm g).eq_iff.1 (fixed this hg)] at this

theorem closed (S : Set Site) : (On (L := L) S).Closed := fun ι _ => IsSeqClosed.isClosed fun X Y hX lim => by
  obtain ⟨T, hT, c, h⟩ := exists_countable_family (X := X) hX
  refine ⟨T, hT, c, fun g hg => tendsto_nhds_unique (((perm g).continuous.tendsto _).comp lim) ?_⟩
  simpa only [comp_def, fixed (h _) hg] using lim

theorem of_tendsto {l : Filter α} [l.NeBot] {X : α → L.Sub ι} (lim : Tendsto X l (𝓝 Y)) (hX : ∀ᶠ a in l, On S (X a)) : On S Y :=
  (closed S ι).mem_of_tendsto lim hX

theorem of_tendsto_disjoint {X : ℕ → L.Sub ι} {T : ℕ → Set Site} (lim : Tendsto X atTop (𝓝 Y)) (hX : ∀ n, On (S ∪ T n) (X n))
    (hd : Pairwise fun m n => Disjoint (T m) (T n)) : On S Y := by
  have o r : On (S ∪ ⋃ n, T (2 * n + r)) Y :=
    of_tendsto (lim.comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n + r by omega) tendsto_id)) <|
      .of_forall fun n => mono (hX _) (union_subset_union_right _ (subset_iUnion (fun n => T (2 * n + r)) n))
  have d : Disjoint (⋃ n, T (2 * n + 0)) (⋃ n, T (2 * n + 1)) :=
    disjoint_iUnion_left.2 fun m => disjoint_iUnion_right.2 fun n => hd (by omega)
  simpa only [← union_inter_distrib_left, d.inter_eq, union_empty] using inter (o 0) (o 1)

end On

theorem on_iff (hS : S.Countable) : On S X ↔ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → perm g X = X :=
  ⟨fun h _ => On.fixed h, fun h => ⟨S, le_rfl, hS, h⟩⟩

@[simp] theorem on_image_perm : On (g '' S) (perm g X) ↔ On S X :=
  ⟨fun h => by simpa [image_image] using On.image h g⁻¹, fun h => On.image h g⟩

theorem on_perm : On S (perm g X) ↔ On (g ⁻¹' S) X := by rw [← on_image_perm (g := g) (X := X), g.image_preimage]

theorem exists_on (X : L.Sub ι) : ∃ S : Set Site, S.Countable ∧ On S X :=
  let ⟨S, c, h⟩ := Sited.exists_fixed X; ⟨S, c, S, le_rfl, c, h⟩

@[simp] theorem on_univ (X : L.Sub ι) : On univ X := let ⟨_, _, h⟩ := exists_on X; On.mono h (subset_univ _)

theorem eventually_on (X : L.Sub ι) : ∀ᶠ S in Site.large, On S X := let ⟨A, c, h⟩ := exists_on X; ⟨A, c, fun _ l _ => On.mono h l⟩

theorem exists_on_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) :
    ∃ S : Set Site, S.Countable ∧ ∀ a, On S (X a) := Site.exists_large (eventually_countable_forall.2 fun _ => eventually_on _)

theorem exists_on_union (S : Set Site) (X : L.Sub ι) : ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ On (S ∪ T) X :=
  let ⟨A, c, h⟩ := exists_on X; ⟨A \ S, c.mono fun _ h => h.1, disjoint_sdiff_right, On.mono h (by simp)⟩

theorem exists_on_of_separable {F : Set (L.Sub ι)} (hF : TopologicalSpace.IsSeparable F) :
    ∃ S : Set Site, S.Countable ∧ ∀ X ∈ F, On S X := by
  obtain ⟨D, c, h⟩ := hF
  obtain ⟨S, c, o⟩ := Site.exists_large ((eventually_countable_ball c).2 fun X _ => eventually_on X)
  exact ⟨S, c, fun X hX => closure_minimal (s := D) (t := {Y : L.Sub ι | On S Y}) (fun _ h => o _ h) (On.closed S ι) (h hX)⟩

theorem exists_on_of_continuous [TopologicalSpace α] [TopologicalSpace.SeparableSpace α] {X : α → L.Sub ι} (hX : Continuous X) :
    ∃ S : Set Site, S.Countable ∧ ∀ a, On S (X a) := by
  simpa only [forall_mem_range] using exists_on_of_separable (TopologicalSpace.isSeparable_range hX)

theorem exists_on_compl (hA : A.Countable) (X : L.Sub ι) : ∃ g : Perm Site, On Aᶜ (perm g X) :=
  let ⟨_, c, h⟩ := exists_on X; (Site.exists_disjoint c hA).imp fun g => On.compl (On.image h g)

theorem Copies.exists_perm [Countable α] {g g' : α → Perm Site} (c : Copies S T g) (c' : Copies S T g') (hS : S.Countable)
    (hT : T.Countable) : ∃ k : Perm Site, (∀ s ∈ S, k s = s) ∧ ∀ {L : Lin} [Sited L] {ι : Type} [Finite ι] (a) {X : L.Sub ι},
      On (S ∪ T) X → perm k (perm (g a) X) = perm (g' a) X :=
  let ⟨k, fix, e⟩ := c.exists_conj c' hS hT
  ⟨k, fix, fun a _ hX => by rw [← perm_mul]; exact On.congr hX (e a)⟩

end GaussianFoundations
end
end

-- Sites/Product.lean
section
namespace GaussianFoundations
variable {α β γ σ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [Lattice γ] [OrderBot γ] [RankLattice γ]

structure IsProduct (I : α → β → Prop) (t : α → β → γ) : Prop where
  inf (a a' b b') : t a b ⊓ t a' b' = t (a ⊓ a') (b ⊓ b')
  rk_eq {a b} : I a b → rk (t a b) = rk a * rk b
  left {a a' b} : I a b → I a' b → I (a ⊔ a') b ∧ I (a ⊓ a') b
  right {a b b'} : I a b → I a b' → I a (b ⊔ b') ∧ I a (b ⊓ b')
  ends_left (b) : I ⊥ b ∧ I ⊤ b
  ends_right (a) : I a ⊥ ∧ I a ⊤

namespace IsProduct
variable {I : α → β → Prop} {t : α → β → γ} (p : IsProduct I t) {a a' c : α} {b b' : β}
include p

theorem flip : IsProduct (fun b a => I a b) fun b a => t a b :=
  ⟨fun _ _ _ _ => p.inf .., fun h => (p.rk_eq h).trans (mul_comm ..), p.right, p.left, p.ends_right, p.ends_left⟩

theorem mono (h : a ≤ a') (h' : b ≤ b') : t a b ≤ t a' b' := inf_eq_left.1 (by rw [p.inf, inf_eq_left.2 h, inf_eq_left.2 h'])

theorem bot (b : β) : t ⊥ b = ⊥ := rk_eq_zero.1 (by simp [p.rk_eq (p.ends_left b).1])

theorem sup (h : I a b) (h' : I a' b) : t (a ⊔ a') b = t a b ⊔ t a' b := by
  refine (eq_of_le_of_rk_le (sup_le (p.mono le_sup_left le_rfl) (p.mono le_sup_right le_rfl)) ?_).symm
  have := rk_sup_add_inf (t a b) (t a' b)
  rw [p.inf, inf_idem, p.rk_eq (p.left h h').2, p.rk_eq h, p.rk_eq h', ← add_mul, ← rk_sup_add_inf a] at this
  rw [p.rk_eq (p.left h h').1]; linarith

theorem indep_finsetSup {s : Finset σ} {a : σ → α} (h : ∀ i ∈ s, I (a i) b) : I (s.sup a) b :=
  Finset.sup_induction (p := (I · b)) (p.ends_left b).1 (fun _ h _ h' => (p.left h h').1) h

theorem finsetSup {s : Finset σ} {a : σ → α} (h : ∀ i ∈ s, I (a i) b) : t (s.sup a) b = s.sup fun i => t (a i) b := by
  induction s using Finset.cons_induction with
  | empty => exact p.bot b
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, Finset.sup_cons, p.sup h.1 (p.indep_finsetSup h.2), ih h.2]

theorem excess_tensor_eq (h : I a b) (h' : I a' b) : exc (t a b) (t a' b) = exc a a' * rk b := by
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, p.inf, inf_idem, p.rk_eq h, p.rk_eq (p.left h h').2, sub_mul]

theorem dist_eq (h : I a b) (h' : I a' b) : dist (t a b) (t a' b) = dist a a' * rk b := by
  simp only [dist_eq_excess_add_excess, p.excess_tensor_eq, h, h', add_mul]

theorem le_iff (h : I a b) (h' : I a' b) (n : b ≠ ⊥) : t a b ≤ t a' b ↔ a ≤ a' := by
  rw [← excess_eq_zero₂, p.excess_tensor_eq h h']; simp [n]

theorem eq_iff (h : I a b) (h' : I a' b) (n : b ≠ ⊥) : t a b = t a' b ↔ a = a' := by
  simp only [le_antisymm_iff, p.le_iff h h' n, p.le_iff h' h n]

theorem rk_sup (h : I a b) (h' : I a b') (hc : I c b') (la : a ≤ c) (l : b' ≤ b) :
    rk (t c b' ⊔ t a b) = rk c * rk b' + rk a * (rk b - rk b') := by
  have := rk_sup_add_inf (t c b') (t a b)
  rw [p.inf, inf_eq_right.2 la, inf_eq_left.2 l, p.rk_eq h, p.rk_eq h', p.rk_eq hc] at this; linarith

theorem rk_layer (h : I a b) (h' : I a b') (l : b' ≤ b) : rk (t ⊤ b' ⊔ t a b) = rk (⊤ : α) * rk b' + rk a * (rk b - rk b') :=
  p.rk_sup h h' (p.ends_left _).2 le_top l

theorem layer_sup (h : I a b) (k : I a' b) : t ⊤ b' ⊔ t (a ⊔ a') b = (t ⊤ b' ⊔ t a b) ⊔ (t ⊤ b' ⊔ t a' b) := by
  rw [p.sup h k, sup_sup_distrib_left]

variable (h : I a b) (h' : I a b') (k : I a' b) (k' : I a' b') (l : b' ≤ b)
include h h' k k' l

theorem layer_inf : t ⊤ b' ⊔ t (a ⊓ a') b = (t ⊤ b' ⊔ t a b) ⊓ (t ⊤ b' ⊔ t a' b) := by
  refine eq_of_le_of_rk_le (le_inf (sup_le_sup_left (p.mono inf_le_left le_rfl) _) (sup_le_sup_left (p.mono inf_le_right le_rfl) _)) ?_
  have := rk_sup_add_inf (t ⊤ b' ⊔ t a b) (t ⊤ b' ⊔ t a' b)
  rw [← p.layer_sup h k, p.rk_layer h h' l, p.rk_layer k k' l, p.rk_layer (p.left h k).1 (p.left h' k').1 l] at this
  rw [p.rk_layer (p.left h k).2 (p.left h' k').2 l]; linear_combination this - (rk b - rk b') * rk_sup_add_inf a a'

theorem excess_layer₂ : exc (t ⊤ b' ⊔ t a b) (t ⊤ b' ⊔ t a' b) = exc a a' * (rk b - rk b') := by
  rw [exc, exc, ← p.layer_sup h k, p.rk_layer k k' l, p.rk_layer (p.left h k).1 (p.left h' k').1 l]; ring

theorem dist_layer : dist (t ⊤ b' ⊔ t a b) (t ⊤ b' ⊔ t a' b) = dist a a' * (rk b - rk b') := by
  simp only [dist_eq_excess_add_excess, p.excess_layer₂, h, h', k, k', l, add_mul]

end IsProduct
end GaussianFoundations
end

-- Defs/FactorExchange.lean
section
namespace GaussianFoundations
open Lin.Sub

def Class.HasSwaps {L : Lin} [Sited L] (P : Class L) : Prop :=
  ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∀ ε > 0,
    ∃ (θ : L.M ≃+ L.M) (G : L.Sub (Unit ⊕ Unit)) (Y : L.Sub ι), P G ∧ On Rᶜ G ∧ (∀ x, x ∈ G ↔ x (.inr ()) = θ (x (.inl ()))) ∧
      (∀ x, x ∈ X ↔ (fun i => θ (x i)) ∈ Y) ∧ dist Y (perm g X) < ε

end GaussianFoundations
end

-- Flag/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]

structure Flag.IsLaw (Y : ℝ → α) (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  univ : μ.real univ = rk (⊤ : α)
  tail (t : ℝ) : μ.real (Ici t) = rk (Y t)
  memLp : MemLp (fun x => x) 2 μ

variable (α) in
structure Flag where
  step : ℝ → α
  antitone' : Antitone step
  exists_law : ∃ μ, Flag.IsLaw step μ

namespace Flag

instance : FunLike (Flag α) ℝ α where
  coe := step
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

theorem ext {y z : Flag α} (h : ∀ t, y t = z t) : y = z := DFunLike.ext _ _ h
@[simp] theorem coe_mk (Y : ℝ → α) (h h') : ⇑(mk Y h h') = Y := rfl
theorem antitone (y : Flag α) : Antitone y := y.antitone'
theorem step_le (y : Flag α) {s t : ℝ} (h : s ≤ t) : y t ≤ y s := y.antitone h

instance : PartialOrder (Flag α) := .lift (fun y => (y : ℝ → α)) DFunLike.coe_injective

theorem le_def {y z : Flag α} : y ≤ z ↔ ∀ t, y t ≤ z t := .rfl

variable (y z : Flag α)

def law : Measure ℝ := y.exists_law.choose

theorem isLaw : IsLaw y y.law := y.exists_law.choose_spec
instance : IsFiniteMeasure y.law := y.isLaw.finite
@[simp] theorem law_univ : y.law.real univ = rk (⊤ : α) := y.isLaw.univ
@[simp] theorem law_Ici (t : ℝ) : y.law.real (Ici t) = rk (y t) := y.isLaw.tail t
theorem memLp : MemLp (fun x => x) 2 y.law := y.isLaw.memLp
theorem integrable : Integrable (fun x => x) y.law := y.memLp.integrable one_le_two
theorem integrable_sq : Integrable (fun x => x ^ 2) y.law := y.memLp.integrable_sq

def mean : ℝ := ∫ x, x ∂y.law

structure IsJoint (μ : Measure (ℝ × ℝ)) : Prop where
  fst : μ.map Prod.fst = y.law
  quadrant (s t : ℝ) : μ.real (Ici s ×ˢ Ici t) = rk (y s ⊓ z t)

def joint : Measure (ℝ × ℝ) := Classical.epsilon (IsJoint y z)

def pair : ℝ := ∫ p, p.1 * p.2 ∂joint y z

instance : Norm (Flag α) := ⟨fun y => √(∫ x, x ^ 2 ∂y.law)⟩

def d2 : ℝ := √(∫ p, (p.1 - p.2) ^ 2 ∂joint y z)

def LawSupportedIn (S : Set ℝ) : Prop := ∀ᵐ x ∂y.law, x ∈ S

structure IsLat (P : α → Prop) : Prop where
  bot : P ⊥
  top : P ⊤
  inf {a b} : P a → P b → P (a ⊓ b)
  sup {a b} : P a → P b → P (a ⊔ b)

def In (P : α → Prop) : Prop := ∀ t, P (y t)

variable (α β) in
structure Map where
  toFun : α → β
  mono' : Monotone toFun
  bot' : toFun ⊥ = ⊥
  top' : toFun ⊤ = ⊤
  bound' : ∃ C : ℝ, ∀ a b, a ≤ b → rk (toFun b) - rk (toFun a) ≤ C * (rk b - rk a)

instance : FunLike (Map α β) α β where
  coe := Map.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

end Flag
end GaussianFoundations
end
end

