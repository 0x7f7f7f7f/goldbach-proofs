import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_37_EnergyWave

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09, packet scaling, directed edges, widths and raw sky laws. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

@[simp] lemma Conjectures.Bsd.SeedC07.Z.tau_time {G : QGroup} (t : ℝ) :
    (Z.tau t : Z G).t = t := rfl

/- C09/Energy/Biscale -/
namespace Conjectures.Bsd.LowerWaveFV1

namespace Wave

variable (w : Wave) (x y : ℝ)

@[simp] lemma q_biscale : (w.biscale x y).q = Real.exp ((x+y)/2) • w.q := rfl

@[simp] lemma b_biscale : (w.biscale x y).b = Real.exp ((x+y)/2) * w.b := rfl

@[simp] lemma left_biscale : (w.biscale x y).left = w.left + (x-y) := rfl

@[simp] lemma right_biscale : (w.biscale x y).right = w.right + (x-y) := rfl

@[simp] lemma L_biscale : (w.biscale x y).L = w.L := by simp [L]

@[simp] lemma δ_biscale : (w.biscale x y).δ = Real.exp ((x+y)/2) * w.δ := by
  simp [δ, mul_div_assoc]

lemma biscale_eq (G : QGroup) :
    w.biscale x y = (w.rt (Z.tau (x-y) : Z G)).scale (Real.exp y) := by
  have h : Real.exp ((x+y)/2) = Real.exp y * Real.exp ((x-y)/2) := by
    rw [← Real.exp_add]; ring_nf
  apply Wave.ext
  · rw [q_biscale, q_scale, q_rt, max_eq_right (Real.exp_pos _).le,
      h, mul_smul, Z.s, mul_smul_comm]
    simp
  · simp [max_eq_right (Real.exp_pos _).le, h, mul_assoc]
  · simp
  · simp

lemma star_biscale :
    star (w.biscale x y) = (star w).biscale y x := by
  apply Wave.ext <;> simp [add_comm x y] <;> ring


@[simp] lemma mass_biscale :
    (w.biscale x y).mass = Real.exp y * w.mass := by
  have shift (u : ℝ) : Real.exp (-(u + (x-y))/2) * Real.exp ((x+y)/2) =
      Real.exp y * Real.exp (-u/2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mass, mass, L_biscale, b_biscale, left_biscale, right_biscale]
  rw [← mul_assoc _ _ w.b, mul_assoc 2, sub_mul, shift, shift]
  ring

@[simp] lemma comass_biscale :
    (w.biscale x y).comass = Real.exp x * w.comass := by
  rw [← mass_star, star_biscale, mass_biscale, mass_star]

lemma biscale_add_add (x' y' : ℝ) :
    w.biscale (x+x') (y+y') = (w.biscale x y).biscale x' y' := by
  have h : Real.exp ((x+x'+(y+y'))/2) = Real.exp ((x'+y')/2) * Real.exp ((x+y)/2) := by
    rw [← Real.exp_add]; ring_nf
  apply Wave.ext <;> simp [h, mul_assoc, mul_smul] <;> ring

@[simp] lemma biscale_zero_zero : w.biscale 0 0 = w := by apply Wave.ext <;> simp

lemma biscale_self :
    w.biscale x x = w.scale (Real.exp x) := by
  apply Wave.ext <;> simp [max_eq_right (Real.exp_pos _).le, add_self_div_two]

@[simp] lemma scale_one : w.scale 1 = w := by apply Wave.ext <;> simp

end Wave

namespace Packet

@[simp] lemma biscale_zero (x y : ℝ) : biscale x y 0 = 0 := fold_zero _

@[simp] lemma biscale_packet (x y : ℝ) (w : Wave) :
    w.packet.biscale x y = (w.biscale x y).packet := fold_packet _ _

@[simp] lemma biscale_add (x y : ℝ) (p t : Packet) :
    (p+t).biscale x y = p.biscale x y + t.biscale x y :=
  fold_add _ _ _


variable (p : Packet) (x y : ℝ)

lemma biscale_eq (G : QGroup) :
    p.biscale x y = (p.rt (Z.tau (x-y) : Z G)).scale (Real.exp y) := by
  induction p using Packet.induction <;> simp [Wave.biscale_eq _ _ _ G, *]


@[simp] lemma q_biscale : (p.biscale x y).q = Real.exp ((x+y)/2) • p.q := by
  induction p using Packet.induction <;> simp [*, smul_add]

@[simp] lemma b_biscale : (p.biscale x y).b = Real.exp ((x+y)/2) * p.b := by
  induction p using Packet.induction <;> simp [*, mul_add]

@[simp] lemma δ_biscale : (p.biscale x y).δ = Real.exp ((x+y)/2) * p.δ := by
  induction p using Packet.induction <;> simp [*, mul_add]

@[simp] lemma mass_biscale : (p.biscale x y).mass = Real.exp y * p.mass := by
  induction p using Packet.induction <;> simp [*, mul_add]

@[simp] lemma comass_biscale : (p.biscale x y).comass = Real.exp x * p.comass := by
  induction p using Packet.induction <;> simp [*, mul_add]

lemma profile_biscale (G : QGroup) :
    (p.biscale x y).profile G = ((p.profile G).rt (Z.tau (x-y))).scale (Real.exp y) := by
  rw [p.biscale_eq x y G, profile_scale, profile_rt]

lemma star_biscale :
    star (p.biscale x y) = (star p).biscale y x := by
  induction p using Packet.induction <;> simp [*, Wave.star_biscale]

lemma biscale_add_add (x' y' : ℝ) :
    p.biscale (x+x') (y+y') = (p.biscale x y).biscale x' y' := by
  induction p using Packet.induction <;> simp [*, Wave.biscale_add_add]

@[simp] lemma biscale_zero_zero : p.biscale 0 0 = p := by induction p using Packet.induction <;> simp [*]

lemma biscale_self : p.biscale x x = p.scale (Real.exp x) := by
  induction p using Packet.induction <;> simp [*, Wave.biscale_self]

@[simp] lemma scale_one : p.scale 1 = p := by induction p using Packet.induction <;> simp [*]

lemma biscale_zero_right (G : QGroup) :
    p.biscale x 0 = p.rt (Z.tau x : Z G) := by
  rw [p.biscale_eq x 0 G, Real.exp_zero, scale_one, sub_zero]

end Packet
end Conjectures.Bsd.LowerWaveFV1

/- C09/Volume/Edges -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

variable {ι κ M N α : Type}

open scoped Classical

/-! ### Index helpers -/

/-- Put a value on one coordinate. -/
def atOne [Zero α] (i : ι) (x : α) : ι → α := fun j => if j = i then x else 0

@[simp] lemma atOne_self [Zero α] (i : ι) (x : α) : atOne i x i = x := by simp [atOne]

@[simp] lemma atOne_other [Zero α] {i j : ι} (h : j ≠ i) (x : α) :
    atOne i x j = 0 := by simp [atOne, h]

@[simp] lemma atOne_zero [Zero α] (i : ι) : atOne i (0 : α) = 0 := by
  funext; simp [atOne]

lemma atOne_add [AddMonoid α] (i : ι) (x y : α) :
    atOne i (x + y) = atOne i x + atOne i y := by
  funext j
  by_cases h : j = i <;> simp [h]

/-- Append one coordinate. -/
def vaug (k : ι → α) (x : α) : ι ⊕ Unit → α := Sum.elim k (fun _ => x)

@[simp] lemma vaug_inl (k : ι → α) (x : α) (i : ι) : vaug k x (.inl i) = k i := rfl

@[simp] lemma vaug_inr (k : ι → α) (x : α) (u : Unit) : vaug k x (.inr u) = x := rfl

@[simp] lemma vaug_zero [Zero α] : vaug (0 : ι → α) 0 = 0 := by funext i; cases i <;> rfl

lemma vaug_add [Add α] (k l : ι → α) (x y : α) :
    vaug (k + l) (x + y) = vaug k x + vaug l y := by funext i; cases i <;> rfl

/-- Forget one coordinate. -/
def verase (k : ι → α) (i : ι) : {j // j ≠ i} → α := k ∘ Subtype.val

@[simp] lemma verase_apply (k : ι → α) (i : ι) (j : {j // j ≠ i}) :
    verase k i j = k j := rfl

@[simp] lemma verase_zero [Zero α] (i : ι) : verase (0 : ι → α) i = 0 := rfl

@[simp] lemma verase_add [Add α] (k l : ι → α) (i : ι) :
    verase (k + l) i = verase k i + verase l i := rfl

@[simp] lemma verase_atOne [Zero α] (i : ι) (x : α) : verase (atOne i x) i = 0 := by
  funext j; exact atOne_other j.2 x

/-- Edge data with orientation reversal; `E i j` belongs to orientation `i → j`. -/
structure Edges (ι M : Type) [AddCommMonoid M] [StarAddMonoid M] where
  toFun : ι → ι → M
  diag : ∀ i, toFun i i = 0
  flip : ∀ i j, star (toFun i j) = toFun j i

namespace Edges

variable [AddCommMonoid M] [StarAddMonoid M] [AddCommMonoid N] [StarAddMonoid N]

instance : CoeFun (Edges ι M) (fun _ => ι → ι → M) := ⟨toFun⟩

@[simp] lemma diag_apply (E : Edges ι M) (i : ι) : E i i = 0 := E.diag i

lemma coe_injective : Function.Injective (fun E : Edges ι M => E.toFun) := by
  rintro ⟨x, _, _⟩ ⟨y, _, _⟩ (h : x = y)
  cases h; rfl

lemma ext {E F : Edges ι M} (h : ∀ i j, E i j = F i j) : E = F :=
  coe_injective (funext fun i => funext (h i))

@[simp] lemma mk_apply (f : ι → ι → M) (h h') (i j : ι) :
    mk f h h' i j = f i j := rfl

instance : Zero (Edges ι M) := ⟨⟨0, by simp, by simp⟩⟩

instance : Add (Edges ι M) where
  add E F := ⟨E.toFun + F.toFun, by simp, by simp [flip]⟩

instance : SMul ℕ (Edges ι M) where
  smul n E := ⟨n • E.toFun, by simp, by simp [flip]⟩

instance : AddCommMonoid (Edges ι M) :=
  Function.Injective.addCommMonoid toFun coe_injective rfl (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_apply (i j : ι) : (0 : Edges ι M) i j = 0 := rfl

@[simp] lemma add_apply (E F : Edges ι M) (i j : ι) : (E + F) i j = E i j + F i j := rfl

@[simp] lemma nsmul_apply (n : ℕ) (E : Edges ι M) (i j : ι) :
    (n • E) i j = n • E i j := rfl

/-- Read one entry. -/
def eval (i j : ι) : Edges ι M →+ M where
  toFun E := E i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma eval_apply (E : Edges ι M) (i j : ι) : eval i j E = E i j := rfl

@[simp] lemma sum_apply {τ : Type*} (s : Finset τ) (E : τ → Edges ι M) (i j : ι) :
    (∑ t ∈ s, E t) i j = ∑ t ∈ s, E t i j := map_sum (eval i j) E s

/-- Change vertices. -/
def submatrix (E : Edges ι M) (f : κ → ι) : Edges κ M where
  toFun i j := E (f i) (f j)
  diag _ := E.diag _
  flip _ _ := E.flip _ _

@[simp] lemma submatrix_apply (E : Edges ι M) (f : κ → ι) (i j : κ) :
    E.submatrix f i j = E (f i) (f j) := rfl

@[simp] lemma submatrix_zero (f : κ → ι) : (0 : Edges ι M).submatrix f = 0 := rfl

@[simp] lemma submatrix_add (E F : Edges ι M) (f : κ → ι) :
    (E + F).submatrix f = E.submatrix f + F.submatrix f := rfl

@[simp] lemma submatrix_id (E : Edges ι M) : E.submatrix id = E := rfl

lemma submatrix_submatrix (E : Edges ι M) (f : κ → ι) (g : α → κ) :
    (E.submatrix f).submatrix g = E.submatrix (f ∘ g) := rfl

/-- Delete one vertex. -/
def erase (E : Edges ι M) (i : ι) : Edges {j // j ≠ i} M := E.submatrix Subtype.val

@[simp] lemma erase_apply (E : Edges ι M) (i : ι) (j k : {j // j ≠ i}) :
    E.erase i j k = E j k := rfl

@[simp] lemma erase_zero (i : ι) : (0 : Edges ι M).erase i = 0 := rfl

@[simp] lemma erase_add (E F : Edges ι M) (i : ι) :
    (E + F).erase i = E.erase i + F.erase i := rfl

/-- Change coefficients. -/
def map (E : Edges ι M) (f : M → N) (h0 : f 0 = 0)
    (hs : ∀ x, f (star x) = star (f x)) : Edges ι N where
  toFun i j := f (E i j)
  diag i := by rw [diag, h0]
  flip i j := by rw [← hs, flip]

@[simp] lemma map_apply (E : Edges ι M) (f : M → N) (h0 hs) (i j : ι) :
    E.map f h0 hs i j = f (E i j) := rfl

@[simp] lemma map_zero (f : M → N) (h0 hs) :
    (0 : Edges ι M).map f h0 hs = 0 := by apply ext; intro i j; simp [h0]

/-- Concatenate, specifying forward edges between old and new. -/
def block (E : Edges ι M) (F : Edges κ M) (g : ι → κ → M) : Edges (ι ⊕ κ) M where
  toFun := Sum.elim
    (fun i => Sum.elim (E i) (g i))
    (fun j => Sum.elim (fun i => star (g i j)) (F j))
  diag := by rintro (_|_) <;> simp
  flip := by rintro (_|_) (_|_) <;> simp [flip]

@[simp] lemma block_zero :
    block 0 0 0 = (0 : Edges (ι ⊕ κ) M) := by
  apply ext; rintro (_|_) (_|_) <;> simp [block]

section

variable (E E' : Edges ι M) (F F' : Edges κ M) (g g' : ι → κ → M)

@[simp] lemma block_inl_inl (i j : ι) :
    E.block F g (.inl i) (.inl j) = E i j := rfl

@[simp] lemma block_inl_inr (i : ι) (j : κ) :
    E.block F g (.inl i) (.inr j) = g i j := rfl

@[simp] lemma block_inr_inl (i : κ) (j : ι) :
    E.block F g (.inr i) (.inl j) = star (g j i) := rfl

@[simp] lemma block_inr_inr (i j : κ) :
    E.block F g (.inr i) (.inr j) = F i j := rfl

@[simp] lemma block_submatrix_inl : (E.block F g).submatrix Sum.inl = E := rfl

@[simp] lemma block_submatrix_inr : (E.block F g).submatrix Sum.inr = F := rfl

lemma block_add : block (E + E') (F + F') (g + g') = E.block F g + E'.block F' g' := by
  apply ext; rintro (_|_) (_|_) <;> simp

end

/-- Append probe, specifying edges to it. -/
def aug (E : Edges ι M) (p : ι → M) : Edges (ι ⊕ Unit) M :=
  E.block 0 (fun i _ => p i)

@[simp] lemma aug_zero : aug (0 : Edges ι M) 0 = 0 := block_zero

section

variable (E E' : Edges ι M) (p p' : ι → M)

@[simp] lemma aug_inl_inl (i j : ι) :
    E.aug p (.inl i) (.inl j) = E i j := rfl

@[simp] lemma aug_inl_inr (i : ι) (j : Unit) :
    E.aug p (.inl i) (.inr j) = p i := rfl

@[simp] lemma aug_inr_inl (i : Unit) (j : ι) :
    E.aug p (.inr i) (.inl j) = star (p j) := rfl

@[simp] lemma aug_inr_inr (i j : Unit) :
    E.aug p (.inr i) (.inr j) = 0 := rfl

@[simp] lemma aug_submatrix_inl : (E.aug p).submatrix Sum.inl = E := rfl

lemma aug_add : (E + E').aug (p + p') = E.aug p + E'.aug p' := by
  apply ext; rintro (_|_) (_|_) <;> simp

end

/-- Pair of oriented edges; zero on repeated vertex. -/
def single (i j : ι) (x : M) : Edges ι M where
  toFun a b := if i = j then 0 else if a = i ∧ b = j then x
    else if a = j ∧ b = i then star x else 0
  diag a := by split_ifs <;> grind
  flip a b := by split_ifs <;> grind [star_zero, star_star]

@[simp] lemma single_diag (i : ι) (x : M) : single i i x = 0 := by
  apply ext; intro a b; simp [single]

lemma single_apply (i j : ι) (x : M) (a b : ι) :
    single i j x a b = if i = j then 0 else if a = i ∧ b = j then x
      else if a = j ∧ b = i then star x else 0 := rfl

@[simp] lemma single_self {i j : ι} (h : i ≠ j) (x : M) :
    single i j x i j = x := by simp [single_apply, h]

@[simp] lemma single_self_symm {i j : ι} (h : i ≠ j) (x : M) :
    single i j x j i = star x := by rw [← flip, single_self h]

lemma single_star (i j : ι) (x : M) : single i j (star x) = single j i x := by
  apply ext; intro a b
  simp only [single_apply, star_star]
  split_ifs <;> grind

@[simp] lemma single_zero (i j : ι) : single i j (0 : M) = 0 := by
  apply ext; intro a b; simp [single_apply]

lemma single_add (i j : ι) (x y : M) :
    single i j (x + y) = single i j x + single i j y := by
  apply ext; intro a b
  simp only [single_apply, add_apply, star_add]
  split_ifs <;> simp

@[simp] lemma erase_single_left (i j : ι) (x : M) : (single i j x).erase i = 0 := by
  apply ext; intro a b; simp [single_apply, a.2, b.2]

@[simp] lemma erase_single_right (i j : ι) (x : M) : (single i j x).erase j = 0 := by
  rw [← single_star, erase_single_left]

/-- Expand over any transversal of oriented vertex pairs. -/
lemma sum_single (E : Edges ι M) (s : Finset (ι × ι))
    (h : ∀ i j : ι, i ≠ j → ((i,j) ∈ s ↔ (j,i) ∉ s)) :
    (∑ p ∈ s, single p.1 p.2 (E p.1 p.2)) = E := by
  let F := ∑ p ∈ s, single p.1 p.2 (E p.1 p.2)
  have step (i j : ι) (hne : i ≠ j) (hin : (i,j) ∈ s) : F i j = E i j := by
    unfold F
    rw [sum_apply, Finset.sum_eq_single_of_mem _ hin]
    · exact single_self hne _
    · have hout := (h i j hne).mp hin
      rintro ⟨a,b⟩ hin' hne'
      simp only [single_apply]; split_ifs <;> grind
  change F = E
  apply ext; intro i j
  by_cases hne : i = j
  · simp [hne]
  by_cases hin : (i,j) ∈ s
  · exact step i j hne hin
  · rw [← flip, step j i (Ne.symm hne) ((h _ _ (Ne.symm hne)).mpr hin), flip]

/-- Every coefficient. -/
def All (E : Edges ι M) (p : M → Prop) : Prop := ∀ i j, p (E i j)

lemma All.submatrix {E : Edges ι M} {p : M → Prop} (h : E.All p) (f : κ → ι) :
    (E.submatrix f).All p := fun _ _ => h _ _

end Edges
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Budget -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

variable {ι κ : Type}

def budget (k : ι → ℝ) := Real.exp (∑ᶠ i, (k i - 1))

lemma budget_pos (k : ι → ℝ) : 0 < budget k := Real.exp_pos _

lemma budget_nonneg (k : ι → ℝ) : 0 ≤ budget k := (budget_pos k).le

lemma budget_eq [Fintype ι] (k : ι → ℝ) :
    budget k = Real.exp (∑ i, (k i - 1)) := by rw [budget, finsum_eq_sum_of_fintype]

lemma budget_add [Fintype ι] (k l : ι → ℝ) :
    budget (k + l) = budget k * Real.exp (∑ i, l i) := by
  rw [budget_eq, budget_eq, ← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => add_sub_right_comm _ _ _

lemma le_budget [Fintype ι] (k : ι → ℝ) :
    (∏ i, max (k i) 0) ≤ budget k := by
  rw [budget_eq, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) fun i _ => ?_
  refine max_le ?_ (Real.exp_pos _).le
  simpa using Real.add_one_le_exp (k i - 1)

@[simp] lemma budget_one : budget (1 : ι → ℝ) = 1 := by simp [budget]

lemma sum_verase {M : Type*} [AddCommMonoid M] [Fintype ι] (i : ι) (f : ι → M)
    [Fintype {j // j ≠ i}] :
    (∑ j : {j // j ≠ i}, f j) + f i = ∑ j, f j := by
  classical
  rw [add_comm]
  convert (Fintype.sum_eq_add_sum_compl i f).symm using 1
  congr 1
  exact (Finset.sum_subtype _ (fun _ => by simp) f).symm

variable [Finite ι] [Finite κ]

lemma budget_mono {k l : ι → ℝ} (h : k ≤ l) : budget k ≤ budget l := by
  let := Fintype.ofFinite ι
  rw [budget_eq, budget_eq, Real.exp_le_exp]
  exact Finset.sum_le_sum fun i _ => sub_le_sub_right (h i) 1

lemma budget_reindex (k : ι → ℝ) (f : κ ≃ ι) : budget (k ∘ f) = budget k := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [budget_eq, budget_eq, ← Equiv.sum_comp f (fun i => k i - 1)]
  rfl

@[simp] lemma budget_sum (k : ι → ℝ) (l : κ → ℝ) :
    budget (Sum.elim k l) = budget k * budget l := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp only [budget_eq, Fintype.sum_sum_type, Real.exp_add]
  rfl

@[simp] lemma budget_vaug (k : ι → ℝ) (t : ℝ) :
    budget (vaug k t) = budget k * Real.exp (t - 1) := by
  rw [vaug, budget_sum]
  simp [budget_eq]

lemma budget_verase (k : ι → ℝ) (i : ι) :
    budget (verase k i) = budget k * Real.exp (1 - k i) := by
  classical
  let := Fintype.ofFinite ι
  rw [budget_eq, budget_eq, ← Real.exp_add, ← sum_verase i (fun j => k j - 1)]
  simp only [verase_apply, add_assoc, sub_add_sub_cancel, sub_self, add_zero]

lemma budget_verase_le {k : ι → ℝ} {i : ι} (h : 0 ≤ k i) :
    budget (verase k i) ≤ budget k * Real.exp 1 := by
  rw [budget_verase]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ h)) (budget_nonneg _)

@[simp] lemma budget_add_atOne (k : ι → ℝ) (i : ι) (s : ℝ) :
    budget (k + atOne i s) = budget k * Real.exp s := by
  classical
  let := Fintype.ofFinite ι
  simp [budget_add, atOne]

lemma continuous_budget : Continuous (budget (ι := ι)) := by
  let := Fintype.ofFinite ι
  simp_rw [show budget (ι := ι) = _ from funext budget_eq]
  fun_prop

end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Error -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

namespace Edges

variable {ι κ : Type}

/-- Sum of incoming masses. -/
def fee (B : Edges ι Packet) (i : ι) := ∑ᶠ j, (B j i).mass

lemma fee_eq [Fintype ι] (B : Edges ι Packet) (i : ι) :
    B.fee i = ∑ j, (B j i).mass := finsum_eq_sum_of_fintype _

lemma fee_eq_comass [Fintype ι] (B : Edges ι Packet) (i : ι) :
    B.fee i = ∑ j, (B i j).comass := by
  simp only [fee_eq, ← Packet.mass_star, flip]

@[simp] lemma fee_zero : (0 : Edges ι Packet).fee = 0 := by
  funext; simp [fee]

lemma fee_nonneg [Finite ι] (B : Edges ι Packet) (i : ι) : 0 ≤ B.fee i := by
  let := Fintype.ofFinite ι
  exact fee_eq B i ▸ Finset.sum_nonneg (fun _ _ => Packet.mass_nonneg _)

@[simp] lemma fee_add [Finite ι] (B B' : Edges ι Packet) :
    (B+B').fee = B.fee + B'.fee := by
  let := Fintype.ofFinite ι
  funext
  simp [fee_eq, Finset.sum_add_distrib]

lemma fee_reindex [Finite ι] [Finite κ] (B : Edges ι Packet) (f : κ ≃ ι) :
    (B.submatrix f).fee = B.fee ∘ f := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  funext i
  simp only [Function.comp_apply, fee_eq]
  exact f.sum_comp fun j => (B j (f i)).mass

lemma fee_erase [Finite ι] (B : Edges ι Packet) (x : ι) (i : {j // j ≠ x}) :
    (B.erase x).fee i = B.fee i - (B x i).mass := by
  classical
  let := Fintype.ofFinite ι
  rw [eq_sub_iff_add_eq, fee_eq, fee_eq]
  exact sum_verase x (fun j => (B j i).mass)

lemma fee_block_inl [Finite ι] [Fintype κ] (B : Edges ι Packet) (C : Edges κ Packet)
    (g : ι → κ → Packet) (i : ι) :
    (B.block C g).fee (.inl i) = B.fee i + ∑ j, (g i j).comass := by
  let := Fintype.ofFinite ι
  simp [fee_eq, Fintype.sum_sum_type]

lemma fee_block_inr [Fintype ι] [Finite κ] (B : Edges ι Packet) (C : Edges κ Packet)
    (g : ι → κ → Packet) (j : κ) :
    (B.block C g).fee (.inr j) = C.fee j + ∑ i, (g i j).mass := by
  let := Fintype.ofFinite κ
  simp [fee_eq, Fintype.sum_sum_type, add_comm]

@[simp] lemma fee_aug_inl [Finite ι] (B : Edges ι Packet) (p : ι → Packet) (i : ι) :
    (B.aug p).fee (.inl i) = B.fee i + (p i).comass := by
  simp [aug, fee_block_inl]

lemma fee_aug_inr [Fintype ι] (B : Edges ι Packet) (p : ι → Packet) (u : Unit) :
    (B.aug p).fee (.inr u) = ∑ i, (p i).mass := by
  simp [aug, fee_block_inr]

lemma fee_single [Finite ι] {i j : ι} (h : i ≠ j) (p : Packet) :
    (single i j p).fee = atOne i p.comass + atOne j p.mass := by
  classical
  let := Fintype.ofFinite ι
  funext a
  by_cases h₁ : a = i
  · subst a
    rw [Pi.add_apply, atOne_self, atOne_other h, add_zero, fee_eq,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [h]
    · intro x _ h'
      simp [single_apply, h, h']
  by_cases h₂ : a = j
  · subst a
    rw [Pi.add_apply, atOne_self, atOne_other h₁, zero_add, fee_eq,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [h]
    · intro x _ h'
      simp [single_apply, h, h', h₁]
  simp [fee_eq, single_apply, h, h₁, h₂]

/--
Forward centering error with a (possibly tied) vertex order `r`.
Used with finite vertex sets.
-/
def err (B : Edges ι Packet) (r : ι → ℕ) :=
  ∑ᶠ i, ∑ᶠ j, if r i ≤ r j then (B i j).δ + (B i j).comass else 0

lemma err_eq [Fintype ι] (B : Edges ι Packet) (r : ι → ℕ) :
    B.err r = ∑ i, ∑ j, if r i ≤ r j then (B i j).δ + (B i j).comass else 0 := by
  simp only [err, finsum_eq_sum_of_fintype]

@[simp] lemma err_zero (r : ι → ℕ) : (0 : Edges ι Packet).err r = 0 := by
  simp [err]

variable [Finite ι]

omit [Finite ι] in
private lemma term_nonneg (B : Edges ι Packet) (r : ι → ℕ) (i j : ι) :
    0 ≤ if r i ≤ r j then (B i j).δ + (B i j).comass else 0 :=
  ite_nonneg (add_nonneg (Packet.δ_nonneg _) (Packet.comass_nonneg _)) le_rfl

lemma err_nonneg (B : Edges ι Packet) (r : ι → ℕ) : 0 ≤ B.err r := by
  let := Fintype.ofFinite ι
  rw [err_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => term_nonneg _ _ i j

lemma le_err (B : Edges ι Packet) {r : ι → ℕ} {i j : ι} (h : r i ≤ r j) :
    (B i j).δ + (B i j).comass ≤ B.err r := by
  let := Fintype.ofFinite ι
  rw [err_eq]
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg
      fun b _ => term_nonneg _ _ a b) (Finset.mem_univ i))
  simpa only [ite_eq_left h] using Finset.single_le_sum (fun b _ => term_nonneg B r i b)
    (Finset.mem_univ j)

lemma comass_le_err (B : Edges ι Packet) {r : ι → ℕ} {i j : ι} (h : r i ≤ r j) :
    (B i j).comass ≤ B.err r :=
  (le_add_of_nonneg_left (Packet.δ_nonneg _)).trans (B.le_err h)

lemma delta_le_err (B : Edges ι Packet) (r : ι → ℕ) (i j : ι) :
    (B i j).δ ≤ B.err r := by
  rcases le_total (r i) (r j) with h|h
  · exact (le_add_of_nonneg_right (Packet.comass_nonneg _)).trans (B.le_err h)
  · rw [← flip, Packet.δ_star]
    exact (le_add_of_nonneg_right (Packet.comass_nonneg _)).trans (B.le_err h)

@[simp] lemma err_add (B C : Edges ι Packet) (r : ι → ℕ) :
    (B + C).err r = B.err r + C.err r := by
  let := Fintype.ofFinite ι
  simp only [err_eq, ← Finset.sum_add_distrib, add_apply, Packet.δ_add, Packet.comass_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact add_add_add_comm _ _ _ _
  · rw [add_zero]

open Filter
open scoped Topology

lemma tendsto_err_iff {α : Type*} (B : α → Edges ι Packet) (r : ι → ℕ) (l : Filter α) :
    Tendsto (fun n => (B n).err r) l (𝓝 0) ↔
    (∀ i j, Tendsto (fun n => (B n i j).δ) l (𝓝 0)) ∧
    (∀ i j, r i ≤ r j → Tendsto (fun n => (B n i j).comass) l (𝓝 0)) := by
  constructor
  · intro h
    exact ⟨fun i j => squeeze_zero (fun _ => Packet.δ_nonneg _) (fun _ => delta_le_err _ r i j) h,
      fun i j hij => squeeze_zero (fun _ => Packet.comass_nonneg _) (fun _ => comass_le_err _ hij) h⟩
  · let := Fintype.ofFinite ι
    rintro ⟨h₁,h₂⟩
    simp_rw [err_eq]
    have zero : (0 : ℝ) = ∑ _i : ι, ∑ _j : ι, (0 : ℝ) := by simp
    conv_rhs => rw [zero]
    refine tendsto_finsetSum _ ?_
    intro i _
    refine tendsto_finsetSum _ ?_
    intro j _
    by_cases h : r i ≤ r j
    · simpa only [h, ite_true, add_zero] using (h₁ i j).add (h₂ i j h)
    · simp [h, tendsto_const_nhds]

end Edges
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Width -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter
open scoped Topology Classical

variable {ι : Type}

/-- Vanishing and secant bounds in effective widths. -/
structure WidthFn (f : (ι → ℝ) → ℝ) : Prop where
  vanish {k : ι → ℝ} {i : ι} (h : k i ≤ 0) : f k = 0
  secant (k : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    f (k + atOne i s) - f k ∈ Set.Icc 0 (s * budget (verase k i))

lemma atOne_nonneg (i : ι) {x : ℝ} (h : 0 ≤ x) : 0 ≤ atOne i x := by
  intro j
  by_cases h' : j = i <;> simp [h', h]

lemma atOne_mono (i : ι) : Monotone (atOne i (α := ℝ)) := by
  intro x y h j
  by_cases h' : j = i <;> simp [h', h]

@[simp] lemma atOne_neg (i : ι) (x : ℝ) : atOne i (-x) = -atOne i x := by
  funext j; by_cases h : j = i <;> simp [h]

lemma atOne_sub (i : ι) (x y : ℝ) : atOne i (x-y) = atOne i x - atOne i y := by
  rw [sub_eq_add_neg, atOne_add, atOne_neg, sub_eq_add_neg]

lemma continuous_atOne (i : ι) : Continuous (atOne i (α := ℝ)) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = i
  · simpa [h] using (continuous_id' (X := ℝ))
  · simp [h, continuous_const]

lemma sum_atOne {M : Type} [AddCommMonoid M] [Fintype ι] (k : ι → M) :
    (∑ i, atOne i (k i)) = k := by funext; simp [atOne]

lemma vaug_mono {k l : ι → ℝ} (h : k ≤ l) {s t : ℝ} (h' : s ≤ t) :
    vaug k s ≤ vaug l t := by rintro (i|u); exact h i; exact h'

lemma continuous_vaug : Continuous (fun p : (ι → ℝ) × ℝ => vaug p.1 p.2) := by
  apply continuous_pi
  rintro (i|u) <;> simp only [vaug_inl, vaug_inr] <;> fun_prop

lemma continuous_vaug' {α : Type*} [TopologicalSpace α] {k : α → ι → ℝ} {s : α → ℝ}
    (h : Continuous k) (hs : Continuous s) :
    Continuous (fun x => vaug (k x) (s x)) := continuous_vaug.comp (h.prodMk hs)

lemma continuous_verase (i : ι) :
    Continuous (fun k : ι → ℝ => verase k i) :=
  continuous_pi fun j => continuous_apply j.val

namespace WidthFn

variable {f : (ι → ℝ) → ℝ}

lemma secant_abs (hf : WidthFn f) (k : ι → ℝ) (i : ι) (s t : ℝ) :
    |f (k + atOne i s) - f (k + atOne i t)| ≤ |s-t| * budget (verase k i) := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this t s (le_of_not_ge h)
  have h' := sub_nonneg.mpr h
  have g := hf.secant (k + atOne i t) i h'
  rw [add_assoc, ← atOne_add, add_sub_cancel, verase_add, verase_atOne, add_zero] at g
  rw [abs_of_nonneg g.1, abs_of_nonneg h']
  exact g.2

lemma box [Fintype ι] (hf : WidthFn f) {k l u : ι → ℝ} (h : k ≤ l) (hu : l ≤ u) :
    f l - f k ∈ Set.Icc 0 ((∑ i, (l i - k i)) * (budget u * Real.exp 1)) := by
  let d := l - k
  have hd : 0 ≤ d := sub_nonneg.mpr h
  by_cases hu' : ∀ i, 0 ≤ u i
  case neg =>
    push Not at hu'
    obtain ⟨i, hi⟩ := hu'
    rw [hf.vanish ((hu i).trans hi.le), hf.vanish (((h.trans hu) i).trans hi.le), sub_zero]
    exact ⟨le_rfl, mul_nonneg (Finset.sum_nonneg fun i _ => hd i)
      (mul_nonneg (budget_nonneg _) (Real.exp_pos _).le)⟩
  let w (s : Finset ι) := k + ∑ i ∈ s, atOne i (d i)
  have last : w Finset.univ = l := by unfold w d; rw [sum_atOne, add_sub_cancel]

  have step (s : Finset ι) : f (w s) - f k ∈
      Set.Icc 0 ((∑ i ∈ s, d i) * (budget u * Real.exp 1)) := by
    induction s using Finset.induction with
    | empty => simp [w]
    | @insert i s hi ih =>
      have hs : w s ≤ u := by
        refine LE.le.trans ?_ hu
        rw [← last]
        exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => atOne_nonneg _ (hd j))) k
      have hsec := hf.secant (w s) i (hd i)
      have wi : w (insert i s) = w s + atOne i (d i) := by
        unfold w; rw [Finset.sum_insert hi]; abel
      rw [wi, Finset.sum_insert hi, add_mul, ← sub_add_sub_cancel _ (f (w s)) (f k)]
      refine ⟨add_nonneg hsec.1 ih.1, add_le_add (hsec.2.trans ?_) ih.2⟩
      exact mul_le_mul_of_nonneg_left
        ((budget_mono (show verase (w s) i ≤ verase u i from fun j => hs j)).trans
          (budget_verase_le (hu' i))) (hd i)
  have z := step Finset.univ
  rw [last] at z
  exact z

lemma mono [Finite ι] (hf : WidthFn f) : Monotone f := by
  let := Fintype.ofFinite ι
  intro _ _ h
  exact sub_nonneg.mp (hf.box h le_rfl).1

lemma sub_le [Fintype ι] (hf : WidthFn f) {k l u : ι → ℝ} (hk : k ≤ u) (hl : l ≤ u) :
    |f k - f l| ≤ (∑ i, |k i - l i|) * budget u * Real.exp 1 := by
  rw [mul_assoc]
  have h : k ⊔ l ≤ u := sup_le hk hl
  refine (abs_sub_le _ (f (k ⊔ l)) _).trans ?_
  have z := hf.box le_sup_left h
  have z' := hf.box le_sup_right h
  rw [abs_sub_comm, abs_of_nonneg z.1, abs_of_nonneg z'.1]
  refine (add_le_add z.2 z'.2).trans (le_of_eq ?_)
  rw [← add_mul, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change max (k i) (l i) - k i + (max (k i) (l i) - l i) = |k i - l i|
  rcases le_total (k i) (l i) with hi|hi
  · rw [max_eq_right hi, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi), sub_self, add_zero]
  · rw [max_eq_left hi, abs_of_nonneg (sub_nonneg.mpr hi), sub_self, zero_add]

lemma sub_tendsto [Finite ι] {α : Type*} {L : Filter α} {F : α → (ι → ℝ) → ℝ}
    (hf : ∀ n, WidthFn (F n)) {k l : α → ι → ℝ} {u : ι → ℝ}
    (hk : Tendsto k L (𝓝 u)) (hl : Tendsto l L (𝓝 u)) :
    Tendsto (fun n => F n (k n) - F n (l n)) L (𝓝 0) := by
  let := Fintype.ofFinite ι
  have hsum := tendsto_finsetSum (Finset.univ (α := ι)) fun i _ =>
    ((tendsto_pi_nhds.mp hk i).sub (tendsto_pi_nhds.mp hl i)).abs
  have hsup : Tendsto (fun n => k n ⊔ l n) L (𝓝 (u ⊔ u)) := by
    exact tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hk i).max (tendsto_pi_nhds.mp hl i)
  have hx := (hsum.mul (continuous_budget.continuousAt.tendsto.comp hsup)).mul_const (Real.exp 1)
  simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_mul, Function.comp_def] at hx
  apply squeeze_zero_norm (fun n => ?_) hx
  rw [Real.norm_eq_abs]
  exact (hf n).sub_le le_sup_left le_sup_right

lemma continuous [Finite ι] (hf : WidthFn f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  exact sub_tendsto (fun _ => hf) tendsto_id tendsto_const_nhds

end WidthFn

/-! ### Deleting one vertex -/

variable {κ M α : Type} [AddCommMonoid M] [StarAddMonoid M]

/-- Reassemble a vertex after deletion, by appending. -/
def eraseEquiv (x : ι) : {j // j ≠ x} ⊕ Unit ≃ ι where
  toFun := vaug Subtype.val x
  invFun j := if h : j = x then .inr () else .inl ⟨j,h⟩
  left_inv := by rintro (i|u); simp [i.2]; simp
  right_inv := by intro j; by_cases h : j = x <;> simp [h]

@[simp] lemma eraseEquiv_inl (x : ι) (j : {j // j ≠ x}) :
    eraseEquiv x (.inl j) = j := rfl
@[simp] lemma eraseEquiv_inr (x : ι) (u : Unit) :
    eraseEquiv x (.inr u) = x := rfl

lemma comp_eraseEquiv (k : ι → α) (x : ι) :
    k ∘ eraseEquiv x = vaug (verase k x) (k x) := by funext i; cases i <;> rfl

lemma Edges.submatrix_eraseEquiv (E : Edges ι M) (x : ι) :
    E.submatrix (eraseEquiv x) = (E.erase x).aug (fun j => E j x) := by
  apply ext; rintro (_|_) (_|_) <;> simp [flip]

/-- Delete appended probe. -/
def eraseProbe (ι : Type) : ι ≃ {j : ι ⊕ Unit // j ≠ .inr ()} :=
  Equiv.ofBijective (fun i => ⟨.inl i, by simp⟩) (by
    refine ⟨?_, ?_⟩
    · intro i j; simp
    · rintro ⟨i|u,h⟩; exact ⟨i,rfl⟩; exact False.elim (h rfl))

@[simp] lemma eraseProbe_val (i : ι) : (eraseProbe ι i).val = .inl i := rfl

@[simp] lemma comp_eraseProbe (k : ι → α) (x : α) :
    verase (vaug k x) (.inr ()) ∘ eraseProbe ι = k := rfl

@[simp] lemma Edges.submatrix_eraseProbe (E : Edges ι M) (p : ι → M) :
    ((E.aug p).erase (.inr ())).submatrix (eraseProbe ι) = E := rfl

/-- Commute deletion in left summand through an extension. -/
def eraseInl (x : ι) (κ : Type) :
    {i // i ≠ x} ⊕ κ ≃ {j : ι ⊕ κ // j ≠ .inl x} :=
  Equiv.ofBijective
    (Sum.elim (fun i => ⟨.inl i, by simp [i.2]⟩) (fun j => ⟨.inr j, by simp⟩)) (by
      refine ⟨?_, ?_⟩
      · rintro (i|j) (i'|j') <;> simp [Subtype.val_inj]
      · rintro ⟨i|j,h⟩
        · exact ⟨.inl ⟨i, fun hi => h (congrArg _ hi)⟩, rfl⟩
        · exact ⟨.inr j, rfl⟩)

@[simp] lemma eraseInl_inl_val (x : ι) (i : {i // i ≠ x}) :
    (eraseInl x κ (.inl i)).val = .inl i := rfl
@[simp] lemma eraseInl_inr_val (x : ι) (j : κ) :
    (eraseInl x κ (.inr j)).val = .inr j := rfl

@[simp] lemma comp_eraseInl (k : ι → α) (s : α) (x : ι) :
    verase (vaug k s) (.inl x) ∘ eraseInl x Unit = vaug (verase k x) s := by
  funext i; cases i <;> rfl

@[simp] lemma Edges.submatrix_eraseInl (E : Edges ι M) (p : ι → M) (x : ι) :
    ((E.aug p).erase (.inl x)).submatrix (eraseInl x Unit) =
      (E.erase x).aug (verase p x) := by
  apply ext; rintro (_|_) (_|_) <;> rfl

/-! ### Changing one width or edge -/

section
variable {N : Type} [AddMonoid N]

@[simp] lemma vaug_add_atOne_inl (k : ι → N) (t : N) (x : ι) (s : N) :
    vaug k t + atOne (.inl x) s = vaug (k + atOne x s) t := by
  funext i; cases i <;> simp [atOne]

@[simp] lemma vaug_add_atOne_inr (k : ι → N) (t s : N) (u : Unit) :
    vaug k t + atOne (.inr u) s = vaug k (t+s) := by
  funext i; cases i <;> simp [atOne]

end

@[simp] lemma vaug_sub_atOne_inl (k : ι → ℝ) (t : ℝ) (x : ι) (s : ℝ) :
    vaug k t - atOne (.inl x) s = vaug (k - atOne x s) t := by
  simp only [sub_eq_add_neg, ← atOne_neg, vaug_add_atOne_inl]

@[simp] lemma vaug_sub_atOne_inr (k : ι → ℝ) (t s : ℝ) (u : Unit) :
    vaug k t - atOne (.inr u) s = vaug k (t-s) := by
  simp only [sub_eq_add_neg, ← atOne_neg, vaug_add_atOne_inr]

lemma vaug_sub [Sub α] (k l : ι → α) (s t : α) :
    vaug (k-l) (s-t) = vaug k s - vaug l t := by funext i; cases i <;> rfl

@[simp] lemma Edges.aug_add_single (E : Edges ι M) (p : ι → M) (x : ι) (q : M) (u : Unit) :
    E.aug p + single (.inl x) (.inr u) q = E.aug (p + atOne x q) := by
  apply ext; rintro (_|_) (_|_) <;> simp [single_apply, atOne, apply_ite star]

end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Sky -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

open MeasureTheory Filter
open scoped Topology Classical
variable {ι κ : Type} {G : QGroup} {a : ℕ}

namespace Edges

def profile (B : Edges ι Packet) (G : QGroup) : Edges ι (Profile G) :=
  B.map (Packet.profile G) (Packet.profile_zero G) (Packet.profile_star G)

def cost (E : Edges ι (Profile G)) (i : ι) := ∑ᶠ j, (E j i).mass

def Lsc (E : Edges ι (Profile G)) := E.All Profile.Lsc

def rescale (B : Edges ι Packet) (r : ι → ℝ) : Edges ι Packet where
  toFun i j := (B i j).biscale (r i) (r j)
  diag _ := by simp
  flip _ _ := by rw [Packet.star_biscale, flip]

end Edges

structure Sky (G : QGroup) (a : ℕ) where
  /-- Volume in effective widths. -/
  vol {ι : Type} [Finite ι] : Edges ι (Profile G) → (ι → ℝ) → ℝ
  regular : Profile G → Prop
  /-- At actual width; used on regular profiles only. -/
  price : ℝ → Profile G → ℝ
  /-- Layer slope measure, actual width. -/
  layer : ℝ → Profile G → Profile G → Measure ℝ
  C : ℝ

namespace Sky
variable (S : Sky G a)

def energy (p : Packet) (t : ℝ) := S.price (t+p.mass) (p.profile G) - t*p.comass

def raw [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ) :=
  S.vol E (w - E.cost)

def v [Finite ι] (B : Edges ι Packet) := S.vol (B.profile G)

def probeLoss [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) (t : ℝ) :=
  t * S.v B k - S.v (B.aug p) (vaug k t)

/-- Basic volume rules and wave energy. -/
class Basic (S : Sky G a) : Prop where
  full' : G.Full
  pos' : 0 < a
  C_nonneg' : 0 ≤ S.C

  nonneg {ι : Type} [Finite ι] (E : Edges ι (Profile G)) (k) :
    0 ≤ S.vol E k
  bound {ι : Type} [Fintype ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) :
    S.vol E k ≤ ∏ i, max (k i) 0
  zero {ι : Type} [Fintype ι] (k : ι → ℝ) :
    S.vol 0 k = ∏ i, max (k i) 0
  secant {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) (i : ι)
      {s : ℝ} (hs : 0 ≤ s) :
    S.vol E (k + atOne i s) - S.vol E k ∈
      Set.Icc 0 (s * S.vol (E.erase i) (verase k i))
  convex {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.vol E (k + atOne i s))
  reindex {ι κ : Type} [Finite ι] [Finite κ] {E : Edges ι (Profile G)} (h : E.Lsc)
      (f : κ ≃ ι) (k) :
    S.vol (E.submatrix f) (k ∘ f) = S.vol E k
  block {ι κ : Type} [Finite ι] [Finite κ]
      {E : Edges ι (Profile G)} {F : Edges κ (Profile G)} (h : E.Lsc) (h' : F.Lsc)
      (k l) :
    S.vol (E.block F 0) (Sum.elim k l) = S.vol E k * S.vol F l
  raw_le {ι : Type} [Finite ι] {E F : Edges ι (Profile G)}
      (h : E.Lsc) (h' : F.Lsc) (hle : ∀ i j, E i j ≤ F i j) (w) :
    S.raw F w ≤ S.raw E w
  scale {ι : Type} [Fintype ι] (B : Edges ι Packet) (k r : ι → ℝ) :
    S.v (B.rescale r) (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * S.v B k

  energy_est (p : Packet) {t : ℝ} (ht : 0 < t) :
    S.energy p t - a * ‖p.q‖ ^ 2 ∈ Set.Icc 0 (S.C * p.δ ^ 2)
  regular_lsc {P} (h : S.regular P) : P.Lsc
  regular_profile (p : Packet) : S.regular (p.profile G)
  chain {P Q} (h : S.regular P) (h' : S.regular Q) (hle : P ≤ Q)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ g : ℕ → Profile G, g 0 = P ∧ g n = Q ∧
      ∀ i < n, g i ≤ g (i+1) ∧ S.regular (g i) ∧ ∃ z, (g (i+1)-g i).ThinAt z ε
  layer_law {P Q} (h : S.regular P) (h' : S.regular Q) (hle : P ≤ Q)
      {w : ℝ} (hw : Q.mass < w) :
    IsFiniteMeasure (S.layer w P Q) ∧
    (S.layer w P Q).real Set.univ = Q.mass - P.mass ∧
    Integrable id (S.layer w P Q) ∧
    (∫ x, x ∂S.layer w P Q) = S.price w Q - S.price w P

/-- Single layer inequality and width comparison. -/
class Layered (S : Sky G a) : Prop where
  project {ι : Type} [Finite ι] (i : ι)
      (E F : Edges ι (Profile G))
      (hE : E.All S.regular) (hF : F.Lsc) (hEF : (E + F).All S.regular)
      (hoff : F.erase i = 0)
      (p p' : ι → Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i))
      (hsame : ∀ j, j ≠ i → p' j = p j)
      (hle : p i ≤ p' i)
      (hrect : ∀ j, j ≠ i → (p j).Rect (F i j) (p' i - p i))
      (w) {W : ℝ} (hW : (p' i).mass < W) :
    S.raw (E.aug p) (vaug w W) - S.raw (E.aug p') (vaug w W) ≤
      ∫ x, S.raw (E + F) (w + atOne i x) ∂S.layer W (p i) (p' i)
  width {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
      {x y : ι} (hne : x ≠ y) (hy : 0 < k y)
      (p : Packet) {t : ℝ} (ht : 0 < t) :
    S.v B (k - atOne x (S.energy p t / t)) / k y ≤
      S.v (B + Edges.single x y p) (k + atOne y t) / (k y + t)

/-- Full raw inequalities. -/
class Laws (S : Sky G a) : Prop extends Basic S, Layered S where
  zeroCenter {ι : Type} [Finite ι]
      (B : Edges ι Packet) (k : ι → ℝ) (r : ι → ℕ)
      (A : ℕ → Edges ι Packet) (he : Tendsto (fun n => (A n).err r) atTop (𝓝 0))
      (hzero : ∀ n i j, (A n i j).q = 0) :
    Tendsto (fun n => S.v (B + A n) k) atTop (𝓝 (S.v B k))

  projectTwo {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (x : ι)
      (p : ι → Packet) {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T) ≤
      (T-t) * (S.v B (k + atOne x s) - S.v B k) +
        s * S.v ((B.erase x).aug (verase p x)) (vaug (verase k x) t)

  probeSplit {ι : Type} [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
      (p p' p'' : ι → Packet)
      (hdisj : ∀ i, Disjoint ((p' i).profile G).support ((p'' i).profile G).support)
      {t T : ℝ}
      (h' : (∑ i, (p' i).mass) ≤ t) (h'' : (∑ i, (p'' i).mass) ≤ t) (hT : t ≤ T) :
    let u := fun i => (p' i).comass
    let v := fun i => (p'' i).comass
    S.probeLoss B k p T - S.probeLoss B k p t ≤
      S.probeLoss B (k-u) (p+p') (T-∑ i, (p' i).mass) +
      S.probeLoss B (k-v) (p+p'') (T-∑ i, (p'' i).mass) +
      (T-t) * (S.v B k - S.v B (k-u) - S.v B (k-v) + S.v B (k-u-v))

  probeDouble {ι : Type} [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
      (p q : ι → Packet) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let w := s + ∑ i, (p i).mass
    let u := t + ∑ i, (q i).mass
    u * S.v (B.aug p) (vaug k s) + w * S.v (B.aug q) (vaug k t)
        - w * u * S.v B k ≤
      S.v ((B.aug p).aug (vaug q 0)) (vaug (vaug k s) t)

  three {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (hk : ∀ i, 0 < k i)
      (x y : ι) (hne : x ≠ y) (hcover : ∀ i, i = x ∨ i = y)
      (p : ι → Packet) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    let k' := k + fun i => (p i).comass
    let k'' := verase (k + fun i => (B x i).mass) x
    k y * (S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T)) ≤
      (S.v B (k' + atOne x s) - S.v B k') *
        S.v ((B.erase x).aug (verase p x)) (vaug k'' T)

  internal {ι κ : Type} [Fintype ι] [Fintype κ]
      (B : Edges (ι ⊕ κ) Packet) (k : ι ⊕ κ → ℝ) (hk : ∀ i, 0 < k i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (p : ι ⊕ κ → Packet) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) :
    let B' := B + A.block 0 0
    let k' := k - Sum.elim d 0
    let c := ∑ i : ι, (p (.inl i)).mass
    let w := fun i : ι => k (.inl i) + B.fee (.inl i) + (p (.inl i)).comass
    let E := (B.aug p).submatrix (Sum.map (Sum.inr (α := ι)) id)
    let l := fun j : κ => k (.inr j) + ∑ i : ι, (B (.inl i) (.inr j)).mass
    S.v (B.aug p) (vaug k t) - S.v (B'.aug p) (vaug k' t) ≤
      (t+c-b) * (S.v B k - S.v B' k') +
        budget w * S.v E (vaug l b)

end Sky
end Conjectures.Bsd.SpineP677.C09.Raw

end
