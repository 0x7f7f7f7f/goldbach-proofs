import Mathlib
import Conjectures.CaccettaHaggkvist.FirstSubdiagonalOrder

namespace LW

open scoped Classical
open FirstSubdiagonalOrderPort

variable {V : Type*}

-- The imported module's walk reduction is private. We use its public
-- reachability lemmas and record a shortest closed walk here.
private lemma lwWalk {G : FirstSubdiagonalOrderPort.Digraph V} {m : ℕ} (f : Fin m → V)
    (hf : ∀ i : Fin m, G.adj (f i)
      (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))
    (i : Fin m) (d : ℕ) :
    ReachIn G d (f i) (f ⟨(i.val + d) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  induction d with
  | zero => simp [ReachIn, Nat.mod_eq_of_lt i.isLt]
  | succ d ih =>
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    let j : Fin m := ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩
    have he : (j.val + 1) % m = (i.val + (d + 1)) % m := by
      change ((i.val + d) % m + 1) % m = (i.val + (d + 1)) % m
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hstep : G.adj (f j) (f ⟨(i.val + (d + 1)) % m, Nat.mod_lt _ hm⟩) := by
      simpa only [he] using hf j
    have hlast : ReachIn G 1 (f j) (f ⟨(i.val + (d + 1)) % m, Nat.mod_lt _ hm⟩) :=
      ⟨_, hstep, rfl⟩
    exact reachIn_trans ih hlast

lemma free (D : V → V → Prop) (hl : ∀ x, ¬ D x x) {q : ℕ}
    (hn : ∀ m, 2 ≤ m → m ≤ q → ¬ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ i, D (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) :
    QFree (⟨D,hl⟩ : FirstSubdiagonalOrderPort.Digraph V) q := by
  let G : FirstSubdiagonalOrderPort.Digraph V := ⟨D, hl⟩
  intro m hm hmq hcycle
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ∧ HasCycleOfLen G k := ⟨m, hm, hmq, hcycle⟩
  let k := Nat.find hex
  have hk : 1 ≤ k ∧ k ≤ q ∧ HasCycleOfLen G k := Nat.find_spec hex
  obtain ⟨v, hv⟩ := hk.2.2
  have hk2 : 2 ≤ k := by
    by_contra h
    have hkpos : 1 ≤ k := hk.1
    have hk1 : k = 1 := by omega
    rw [hk1] at hv
    obtain ⟨u, hu, he⟩ := hv
    change u = v at he
    subst u
    exact hl v hu
  obtain ⟨f, hf⟩ := reachIn_closed_to_fun hk.1 hv
  have sep (i j : Fin k) (hij : i.val < j.val) (he : f i = f j) : False := by
    have hw := lwWalk (G := G) f hf i (j.val - i.val)
    have hind : (⟨(i.val + (j.val - i.val)) % k,
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin k) = j := by
      apply Fin.ext
      dsimp only
      rw [Nat.add_sub_of_le hij.le, Nat.mod_eq_of_lt j.isLt]
    rw [hind, ← he] at hw
    have hlt : j.val - i.val < k := by omega
    exact Nat.find_min hex hlt ⟨by omega, le_trans hlt.le hk.2.1, f i, hw⟩
  refine hn k hk2 hk.2.1 ⟨f, ?_, hf⟩
  intro i j he
  by_contra h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hij | hji
  · exact sep i j hij he
  · exact sep j i hji he.symm

variable [Fintype V]

lemma weight (D : V → V → Prop) (hl : ∀ x, ¬ D x x) {q e : ℕ}
    (hq : 1 ≤ q) (he : 1 ≤ e) (heq : e ≤ q + 1)
    (hfree : QFree (⟨D,hl⟩ : FirstSubdiagonalOrderPort.Digraph V) q)
    (w : V → ℕ) (hpos : ∃ x, 0 < w x)
    (hdeg : ∀ x, 0 < w x → e ≤ ∑ y ∈ Finset.univ.filter (D x), w y) :
    q * e + 1 ≤ ∑ y, w y := by
  let G : FirstSubdiagonalOrderPort.Digraph V := ⟨D,hl⟩
  let S := Finset.univ.filter fun v => 0 < w v
  have hp (v : ↥S) : 0 < w v.val := (Finset.mem_filter.mp v.property).2
  have hz (v : V) (hv : v ∉ S) : w v = 0 := by
    by_contra h
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h⟩)
  obtain ⟨z, h₀⟩ := hpos
  let _ : Nonempty ↥S := ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩⟩
  have transfer (g : V → ℕ) (hg : ∀ v, v ∉ S → g v = 0) :
      (∑ v : ↥S, g v.val) = ∑ v, g v := by
    rw [Finset.sum_coe_sort S g]
    exact Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => hg v hv)
  let W := fun v : ↥S => (w v.val : ℝ)
  have hW : ∀ v, (1 : ℝ) ≤ W v := by
    intro v
    have h : 1 ≤ w v.val := hp v
    change (1 : ℝ) ≤ (w v.val : ℝ)
    exact_mod_cast h
  have hrow (x : ↥S) : (e : ℝ) ≤ wOutDeg (G.induce S) W x := by
    have hout : (G.induce S).outN {x} =
        Finset.univ.filter (fun y : ↥S => D x.val y.val) := by
      ext y
      simp [FirstSubdiagonalOrderPort.Digraph.mem_outN,
        FirstSubdiagonalOrderPort.Digraph.induce, G]
    have hnat : e ≤ ∑ y ∈ (G.induce S).outN {x}, w (y : ↥S).val := by
      rw [hout, Finset.sum_filter]
      have hsum := transfer (fun v => if D x.val v then w v else 0)
        (fun v hv => by simp [hz v hv])
      rw [hsum]
      simpa only [Finset.sum_filter] using hdeg x.val (hp x)
    have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_sum] at hreal
    exact hreal
  have her : 0 < (e : ℝ) := by exact_mod_cast (show 0 < e from he)
  have hle : (e : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast heq
  have h := realWeighted_subdiagonal_order_allQ (G.induce S) hq
    (qFree_induce (G := G) hfree S) (w := W) hW her hle hrow
  rw [← transfer w hz]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sum]
  exact h

lemma peel (D : V → V → Prop) (hl : ∀ x, ¬ D x x) {q e : ℕ}
    (hq : 1 ≤ q) (he : 1 ≤ e) (heq : e ≤ q + 1)
    (hfree : QFree (⟨D,hl⟩ : FirstSubdiagonalOrderPort.Digraph V) q)
    (A : Finset V) (ha : A.card ≤ q * e) (hne : A.Nonempty) :
    ∃ x ∈ A, (A.filter (D x)).card < e := by
  by_contra h
  let w := fun v => if v ∈ A then (1 : ℕ) else 0
  obtain ⟨z, hz⟩ := hne
  have hw : ∃ v, 0 < w v := ⟨z, by simp [w, hz]⟩
  have hdeg (x : V) (hx : 0 < w x) :
      e ≤ ∑ y ∈ Finset.univ.filter (D x), w y := by
    have hxA : x ∈ A := by
      by_contra hn
      simp [w, hn] at hx
    have hh : e ≤ (A.filter (D x)).card :=
      le_of_not_gt (fun hlt => h ⟨x, hxA, hlt⟩)
    have hs : (Finset.univ.filter (D x)).filter (fun y => y ∈ A) = A.filter (D x) := by
      ext y
      simp [and_comm]
    unfold w
    rw [Finset.sum_boole, hs, Nat.cast_id]
    exact hh
  have hbound := weight D hl hq he heq hfree w hw hdeg
  have hsum : (∑ y, w y) = A.card := by
    exact (Finset.card_eq_sum_ite (Finset.subset_univ A)).symm
  rw [hsum] at hbound
  omega

end LW


/-! Finite uniform sampling. Independence is the transposition of one
coordinate with an auxiliary uniformly sampled coordinate. -/
namespace LW

open scoped Classical
noncomputable section

def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ s, f s

section Mean
variable {Ω : Type} [Fintype Ω]

lemma avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ h c

lemma avg_add (f g : Ω → ℝ) : avg (fun s => f s + g s) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

lemma avg_sub (f g : Ω → ℝ) : avg (fun s => f s - g s) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

lemma avg_sum {ι : Type} (I : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]

lemma avg_mono {f g : Ω → ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g := by
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => h s)) (by positivity)

lemma avg_exists [Nonempty Ω] (f : Ω → ℝ) : ∃ s, f s ≤ avg f := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨s, (avg_const (Ω := Ω) (f s)).symm.le.trans
    (avg_mono fun t => hs t (Finset.mem_univ _))⟩
end Mean

abbrev Draw (V : Type) (b : ℕ) := V → Fin b

section Draws
variable {V : Type} {b : ℕ}

private def exchange (x : V) : Draw V b × Fin b ≃ Draw V b × Fin b where
  toFun z := (Function.update z.1 x z.2, z.1 x)
  invFun z := (Function.update z.1 x z.2, z.1 x)
  left_inv := by rintro ⟨s, t⟩; simp
  right_inv := by rintro ⟨s, t⟩; simp

variable [NeZero b]

def miss (A : Finset V) (s : Draw V b) : Prop := ∀ y ∈ A, s y ≠ 0

lemma miss_update {A : Finset V} {z : V} (hz : z ∉ A) (s : Draw V b) (t : Fin b) :
    miss A (Function.update s z t) ↔ miss A s := by
  have h (y : V) (hy : y ∈ A) : Function.update s z t y = s y :=
    Function.update_of_ne (show y ≠ z from fun e => hz (e ▸ hy)) _ _
  exact ⟨fun hm y hy => (h y hy) ▸ hm y hy, fun hm y hy => by rw [h y hy]; exact hm y hy⟩

variable [Fintype V]

lemma avg_pick (x : V) (f : Draw V b → ℝ)
    (hi : ∀ s t, f (Function.update s x t) = f s) :
    avg (fun s => if s x = 0 then f s else 0) = (b : ℝ)⁻¹ * avg f := by
  have hsum := Fintype.sum_equiv (exchange (b := b) x)
    (fun z : Draw V b × Fin b => if z.1 x = 0 then f z.1 else 0)
    (fun z : Draw V b × Fin b => if z.2 = 0 then f z.1 else 0)
    (by
      rintro ⟨s, t⟩
      change (if s x = 0 then f s else 0) =
        if s x = 0 then f (Function.update s x t) else 0
      rw [hi])
  have h : (b : ℝ) * (∑ s, if s x = 0 then f s else 0) = ∑ s, f s := by
    simpa [Fintype.sum_prod_type, Finset.mul_sum] using hsum
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne b)
  unfold avg
  rw [← h, mul_left_comm (b : ℝ)⁻¹, inv_mul_cancel_left₀ hb]

def rho (b : ℕ) : ℝ := 1 - (b : ℝ)⁻¹

lemma avg_miss (A : Finset V) (f : Draw V b → ℝ)
    (hi : ∀ z ∈ A, ∀ s t, f (Function.update s z t) = f s) :
    avg (fun s => if miss A s then f s else 0) = rho b ^ A.card * avg f := by
  induction A using Finset.induction_on with
  | empty =>
    simp [miss]
  | @insert x A hx ih =>
    let g := fun s => if miss A s then f s else 0
    have hg (s : Draw V b) (t : Fin b) : g (Function.update s x t) = g s := by
      unfold g
      rw [miss_update hx, hi x (Finset.mem_insert_self _ _)]
    have hd : (fun s => if miss (insert x A) s then f s else 0) =
        (fun s => g s - (if s x = 0 then g s else 0)) := by
      funext s
      by_cases he : s x = 0
      · have hn : ¬ miss (insert x A) s := fun h => h x (Finset.mem_insert_self _ _) he
        rw [if_neg hn, if_pos he, sub_self]
      · have hm : miss (insert x A) s ↔ miss A s := by
          constructor
          · exact fun h z hz => h z (Finset.mem_insert_of_mem hz)
          · intro h z hz
            rcases Finset.mem_insert.mp hz with hzx | hz'
            · subst z
              exact he
            · exact h z hz'
        rw [if_neg he, sub_zero]
        unfold g
        by_cases ha : miss A s
        · rw [if_pos (hm.mpr ha), if_pos ha]
        · rw [if_neg (fun h => ha (hm.mp h)), if_neg ha]
    have hh : avg g = rho b ^ A.card * avg f :=
      ih (fun z hz => hi z (Finset.mem_insert_of_mem hz))
    rw [hd, avg_sub g (fun s => if s x = 0 then g s else 0), avg_pick x g hg, hh,
      Finset.card_insert_of_notMem hx, pow_succ]
    unfold rho
    ring
end Draws

section Decay
variable {b : ℕ} (hb : 2 ≤ b)
include hb

lemma rho_nonneg : 0 ≤ rho b := by
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)

lemma rho_bound (i : ℕ) : rho b ^ i * (1 + (i : ℝ) * (b : ℝ)⁻¹) ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (rho_nonneg hb) i)) ih
    unfold rho
    calc
      (1 - (b : ℝ)⁻¹) * (1 + ((i : ℝ) + 1) * (b : ℝ)⁻¹) =
          (1 + (i : ℝ) * (b : ℝ)⁻¹) - ((i : ℝ) + 1) * ((b : ℝ)⁻¹)^2 := by ring
      _ ≤ _ := sub_le_self _ (by positivity)

lemma rho_half {i : ℕ} (hi : b ≤ i) : rho b ^ i * 2 ≤ 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbi : (b : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : (1 : ℝ) ≤ (i : ℝ) * (b : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div hb').mpr hbi
  exact (mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 1 + (i : ℝ) * (b : ℝ)⁻¹ by
    linarith only [h1]) (pow_nonneg (rho_nonneg hb) _)).trans (rho_bound hb i)

lemma rho_card (i : ℕ) : rho b ^ i * (i : ℝ) ≤ b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hh : rho b ^ i * (i : ℝ) / (b : ℝ) ≤ 1 := by
    rw [div_eq_mul_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (pow_nonneg (rho_nonneg hb) i)).trans (rho_bound hb i)
  simpa only [one_mul] using (div_le_iff₀ hb').mp hh

end Decay
end
end LW


namespace LW
open scoped Classical
noncomputable section

variable {V : Type} {b : ℕ}

def bump (x : V) (n : ℕ) (y : V) : ℕ := if y = x then n else 0

@[simp] lemma bump_self (x : V) (n : ℕ) : bump x n x = n := by simp [bump]

section Mass
variable [Fintype V]

def mass (w : V → ℕ) := ∑ y, w y

@[simp] lemma mass_zero : mass (0 : V → ℕ) = 0 := by simp [mass]

@[simp] lemma mass_bump (x : V) (n : ℕ) : mass (bump x n) = n := by
  simp [mass, bump]

lemma mass_add (w u : V → ℕ) : mass (w + u) = mass w + mass u := by
  simp only [mass, Pi.add_apply, Finset.sum_add_distrib]

lemma mass_sum {ι : Type} (A : Finset ι) (p : ι → V → ℕ) :
    mass (∑ i ∈ A, p i) = ∑ i ∈ A, mass (p i) := by
  simp only [mass, Finset.sum_apply]
  exact Finset.sum_comm

def cost (p : Draw V b → V → ℕ) : ℝ := avg (fun s => (mass (p s) : ℝ))

lemma cost_add (p q : Draw V b → V → ℕ) :
    cost (fun s => p s + q s) = cost p + cost q := by
  unfold cost
  simp only [mass_add, Nat.cast_add]
  exact avg_add _ _

lemma cost_sum {ι : Type} (A : Finset ι) (p : ι → Draw V b → V → ℕ) :
    cost (fun s => ∑ i ∈ A, p i s) = ∑ i ∈ A, cost (p i) := by
  unfold cost
  simp only [mass_sum, Nat.cast_sum]
  exact avg_sum A (fun i s => (mass (p i s) : ℝ))

variable [NeZero b]

lemma cost_fixed (w : V → ℕ) :
    cost (fun _ : Draw V b => w) = (mass w : ℝ) := avg_const _

lemma cost_pick (x : V) (p : Draw V b → V → ℕ)
    (hi : ∀ s t, mass (p (Function.update s x t)) = mass (p s)) :
    cost (fun s => if s x = 0 then p s else 0) = (b : ℝ)⁻¹ * cost p := by
  unfold cost
  refine Eq.trans ?_ (avg_pick x (fun s => (mass (p s) : ℝ)) (fun s t => by rw [hi]))
  apply congrArg avg
  funext s
  by_cases h : s x = 0 <;> simp [h]

lemma cost_miss (A : Finset V) (p : Draw V b → V → ℕ)
    (hi : ∀ z ∈ A, ∀ s t, mass (p (Function.update s z t)) = mass (p s)) :
    cost (fun s => if miss A s then p s else 0) = rho b ^ A.card * cost p := by
  unfold cost
  refine Eq.trans ?_ (avg_miss A (fun s => (mass (p s) : ℝ)) (fun z hz s t => by rw [hi z hz]))
  apply congrArg avg
  funext s
  by_cases h : miss A s <;> simp [h]
end Mass

lemma peel_order (D : V → V → Prop) (C : Finset V)
    (hp : ∀ A : Finset V, A ⊆ C → A.Nonempty → ∃ x ∈ A, (A.filter (D x)).card ≤ 2) :
    ∃ r : V → ℕ, ∀ x ∈ C, (C.filter (fun y => D x y ∧ r x ≤ r y)).card ≤ 2 := by
  revert hp
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro hp
    by_cases hC : C.Nonempty
    · obtain ⟨z, hz, hz'⟩ := hp C (Finset.Subset.refl _) hC
      obtain ⟨r, hr⟩ := ih (C.erase z) (Finset.erase_ssubset hz)
        (fun A hA => hp A (Finset.Subset.trans hA (Finset.erase_subset z C)))
      let r' : V → ℕ := fun x => if x = z then 0 else r x + 1
      refine ⟨r', ?_⟩
      intro x hx
      by_cases hxz : x = z
      · subst x
        refine le_trans (Finset.card_le_card ?_) hz'
        intro y hy
        obtain ⟨hyC, hD, _⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hyC, hD⟩
      · refine le_trans (Finset.card_le_card ?_) (hr x (Finset.mem_erase.mpr ⟨hxz, hx⟩))
        intro y hy
        obtain ⟨hyC, hD, hle⟩ := Finset.mem_filter.mp hy
        change r' x ≤ r' y at hle
        have hyz : y ≠ z := by
          intro hyz
          subst y
          simp [r', hxz] at hle
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyz, hyC⟩, hD, ?_⟩
        simpa [r', hxz, hyz] using hle
    · exact ⟨fun _ => 0, fun x hx => (hC ⟨x, hx⟩).elim⟩

structure Board (V : Type) where
  D : V → V → Prop
  e : ℕ
  F : Finset V
  C : Finset V
  Y : Finset V
  rank : V → ℕ

namespace Board

variable (G : Board V)

def zone := G.F ∪ G.C ∪ G.Y

lemma early (x : V)
    (ho : (G.C.filter (fun y => G.D x y ∧ G.rank x ≤ G.rank y)).card ≤ 2)
    (hc : b + 2 ≤ (G.zone.filter (G.D x)).card)
    (hn : ¬ ∃ y ∈ G.F ∪ G.Y, G.D x y) :
    ∃ A : Finset V, b ≤ A.card ∧
       ∀ y ∈ A, y ∈ G.C ∧ G.D x y ∧ G.rank y < G.rank x := by
  let N := G.C.filter (G.D x)
  have hN : b + 2 ≤ N.card := by
    apply hc.trans
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyZ, hd⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨?_, hd⟩
    rcases Finset.mem_union.mp hyZ with h | h
    · rcases Finset.mem_union.mp h with hF | hC
      · exact (hn ⟨y, Finset.mem_union.mpr (Or.inl hF), hd⟩).elim
      · exact hC
    · exact (hn ⟨y, Finset.mem_union.mpr (Or.inr h), hd⟩).elim
  let p := fun y => G.rank y < G.rank x
  have hh : (N.filter fun y => ¬ p y).card ≤ 2 := by
    refine le_trans (Finset.card_le_card ?_) ho
    intro y hy
    obtain ⟨hyN, hle⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyC, hd⟩ := Finset.mem_filter.mp hyN
    exact Finset.mem_filter.mpr ⟨hyC, hd, le_of_not_gt hle⟩
  refine ⟨N.filter p, ?_, ?_⟩
  · have hh' := Finset.card_filter_add_card_filter_not (s := N) p
    omega
  · intro y hy
    obtain ⟨hyN, hlt⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyC, hd⟩ := Finset.mem_filter.mp hyN
    exact ⟨hyC, hd, hlt⟩

variable [NeZero b]

def hit (s : Draw V b) (x : V) : Prop := ∃ y ∈ G.C, G.D x y ∧ s y = 0

def covered (s : Draw V b) (w : V → ℕ) (x : V) : Prop :=
  (∃ y, G.D x y ∧ G.e ≤ w y) ∨ G.hit s x

def safe (s : Draw V b) (w : V → ℕ) : Prop :=
  ∀ x, 0 < w x → x ∉ G.F → x ∉ G.Y → G.covered s w x

lemma covered_mono {s : Draw V b} {x : V} {w u : V → ℕ}
    (h : G.covered s w x) (hle : ∀ v, w v ≤ u v) : G.covered s u x := by
  rcases h with ⟨y, hd, hy⟩ | h
  · exact Or.inl ⟨y, hd, hy.trans (hle y)⟩
  · exact Or.inr h

lemma safe_zero (s : Draw V b) : G.safe s 0 := by
  intro x hx
  exact (lt_irrefl (0 : ℕ) hx).elim

lemma safe_add {s : Draw V b} {w u : V → ℕ} (hw : G.safe s w) (hu : G.safe s u) :
    G.safe s (w + u) := by
  intro x hx hxF hxY
  change 0 < w x + u x at hx
  by_cases h : 0 < w x
  · exact G.covered_mono (hw x h hxF hxY) (fun v => Nat.le_add_right _ _)
  · exact G.covered_mono (hu x (by omega) hxF hxY) (fun v => Nat.le_add_left _ _)

lemma safe_sum {s : Draw V b} {ι : Type} (A : Finset ι) (p : ι → V → ℕ)
    (hu : ∀ i ∈ A, G.safe s (p i)) : G.safe s (∑ i ∈ A, p i) := by
  induction A using Finset.induction_on with
  | empty => simpa using G.safe_zero s
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact G.safe_add (hu i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

lemma safe_end (s : Draw V b) (x : V) (n : ℕ) (h : x ∈ G.F ∨ x ∈ G.Y) :
    G.safe s (bump x n) := by
  intro z hz hzF hzY
  have hne : z ≠ x := by
    intro he
    subst z
    exact h.elim hzF hzY
  simp [bump, hne] at hz

lemma safe_prepend {s : Draw V b} {w : V → ℕ} (x : V)
    (hw : G.safe s w) (hx : G.covered s w x) : G.safe s (bump x G.e + w) := by
  intro z hz hzF hzY
  refine G.covered_mono (w := w) ?_ (fun v => Nat.le_add_left _ _)
  by_cases he : z = x
  · subst z
    exact hx
  · refine hw z ?_ hzF hzY
    simpa [bump, he] using hz

variable [Fintype V]

structure Ready (x : V) (p : Draw V b → V → ℕ) : Prop where
  safe_all : ∀ s, G.safe s (p s)
  grant : ∀ s, G.e ≤ p s x
  cheap : cost p ≤ 2 * (G.e : ℝ)
  earlier : ∀ z, G.rank x ≤ G.rank z → ∀ s t,
    mass (p (Function.update s z t)) = mass (p s)

lemma ready_end (x : V) (hx : x ∈ G.F ∨ x ∈ G.Y) :
    ∃ p : Draw V b → V → ℕ, G.Ready x p := by
  refine ⟨fun _ => bump x G.e, fun s => G.safe_end s x G.e hx, ?_, ?_, ?_⟩
  · intro s
    exact (bump_self _ _).symm.le
  · rw [cost_fixed, mass_bump]
    linarith [Nat.cast_nonneg (α := ℝ) G.e]
  · intros
    rfl

lemma ready_exit (x y : V) (hd : G.D x y) (hy : y ∈ G.F ∨ y ∈ G.Y) :
    ∃ p : Draw V b → V → ℕ, G.Ready x p := by
  refine ⟨fun _ => bump x G.e + bump y G.e, ?_, ?_, ?_, ?_⟩
  · intro s
    exact G.safe_prepend x (G.safe_end s y G.e hy)
      (Or.inl ⟨y, hd, (bump_self _ _).symm.le⟩)
  · intro s
    rw [Pi.add_apply, bump_self]
    exact Nat.le_add_right _ _
  · rw [cost_fixed, mass_add, mass_bump, mass_bump, Nat.cast_add, two_mul]
  · intros
    rfl

lemma ready_rec (hb : 2 ≤ b) (x y : V) (A : Finset V)
    (hA : b ≤ A.card) (ha : ∀ z ∈ A, z ∈ G.C ∧ G.D x z ∧ G.rank z < G.rank x)
    (hy : y ∈ A) (hmin : ∀ z ∈ A, G.rank y ≤ G.rank z)
    (p : Draw V b → V → ℕ) (hp : G.Ready y p) :
    ∃ w : Draw V b → V → ℕ, G.Ready x w := by
  let v := fun s => if miss A s then p s else 0
  refine ⟨fun s => bump x G.e + v s, ?_, ?_, ?_, ?_⟩
  · intro s
    by_cases h : miss A s
    · change G.safe s (bump x G.e + (if miss A s then p s else 0))
      rw [if_pos h]
      exact G.safe_prepend x (hp.safe_all s) (Or.inl ⟨y, (ha y hy).2.1, hp.grant s⟩)
    · have hs : ∃ z ∈ A, s z = 0 := by
        by_contra hf
        exact h (fun z hz he => hf ⟨z, hz, he⟩)
      obtain ⟨z, hz, hs⟩ := hs
      change G.safe s (bump x G.e + (if miss A s then p s else 0))
      rw [if_neg h]
      exact G.safe_prepend x (G.safe_zero s) (Or.inr ⟨z, (ha z hz).1, (ha z hz).2.1, hs⟩)
  · intro s
    rw [Pi.add_apply, bump_self]
    exact Nat.le_add_right _ _
  · have hc : cost v = rho b ^ A.card * cost p :=
      cost_miss A p (fun z hz => hp.earlier z (hmin z hz))
    rw [cost_add (fun _ : Draw V b => bump x G.e) v, cost_fixed, mass_bump, hc]
    have hle : rho b ^ A.card * cost p ≤ (G.e : ℝ) := by
      calc
        _ ≤ rho b ^ A.card * (2 * (G.e : ℝ)) :=
          mul_le_mul_of_nonneg_left hp.cheap (pow_nonneg (rho_nonneg hb) _)
        _ = rho b ^ A.card * 2 * (G.e : ℝ) := (mul_assoc _ _ _).symm
        _ ≤ 1 * (G.e : ℝ) := mul_le_mul_of_nonneg_right (rho_half hb hA) (Nat.cast_nonneg _)
        _ = _ := one_mul _
    linarith only [hle]
  · intro z hz s t
    have hn : z ∉ A := fun hm => (not_lt_of_ge hz) (ha z hm).2.2
    have hl : G.rank y ≤ G.rank z := (ha y hy).2.2.le.trans hz
    rw [mass_add, mass_add]
    unfold v
    rw [miss_update hn]
    by_cases h : miss A s
    · simp only [if_pos h, hp.earlier z hl s t]
    · simp only [if_neg h]

lemma ready_all (hb : 2 ≤ b)
    (ho : ∀ x ∈ G.C, (G.C.filter (fun y => G.D x y ∧ G.rank x ≤ G.rank y)).card ≤ 2)
    (hc : ∀ x ∈ G.C, b + 2 ≤ (G.zone.filter (G.D x)).card) :
    ∃ p : V → Draw V b → V → ℕ, ∀ x ∈ G.zone, G.Ready x (p x) := by
  have aux (n : ℕ) : ∀ x ∈ G.zone, G.rank x < n →
      ∃ p : Draw V b → V → ℕ, G.Ready x p := by
    induction n with
    | zero => intro x _ h; exact (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro x hx hn
      by_cases he : x ∈ G.F ∨ x ∈ G.Y
      · exact G.ready_end x he
      have hxC : x ∈ G.C := by
        rcases Finset.mem_union.mp hx with h | h
        · exact (Finset.mem_union.mp h).resolve_left (fun hf => he (Or.inl hf))
        · exact (he (Or.inr h)).elim
      by_cases h : ∃ y ∈ G.F ∪ G.Y, G.D x y
      · obtain ⟨y, hy, hd⟩ := h
        exact G.ready_exit x y hd (Finset.mem_union.mp hy)
      obtain ⟨A, hA, ha⟩ := G.early x (ho x hxC) (hc x hxC) h
      obtain ⟨y, hy, hm⟩ := Finset.exists_min_image A G.rank (Finset.card_pos.mp (by omega))
      have hyZ : y ∈ G.zone := Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inr (ha y hy).1)))
      have hylt : G.rank y < n := lt_of_lt_of_le (ha y hy).2.2 (Nat.le_of_lt_succ hn)
      obtain ⟨p, hp⟩ := ih y hyZ hylt
      exact G.ready_rec hb x y A hA ha hy hm p hp
  have ex (x : V) (hx : x ∈ G.zone) := aux (G.rank x + 1) x hx (Nat.lt_succ_self _)
  let p := fun x => if h : x ∈ G.zone then (ex x h).choose else 0
  refine ⟨p, ?_⟩
  intro x hx
  unfold p
  rw [dif_pos hx]
  exact (ex x hx).choose_spec

end Board
end
end LW


namespace LW

open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {b : ℕ} [NeZero b]

def unitsOn (F : Finset V) (x : V) : ℕ := if x ∈ F then 1 else 0

lemma mass_unitsOn (F : Finset V) : mass (unitsOn F) = F.card := by
  unfold mass unitsOn
  rw [← Finset.sum_filter]
  simp

namespace Board
variable (G : Board V)

def rowMass (x : V) (w : V → ℕ) : ℕ := ∑ y ∈ Finset.univ.filter (G.D x), w y

lemma rowMass_base (x : V) (w : V → ℕ) :
    G.rowMass x (unitsOn G.F + w) = (G.F.filter (G.D x)).card + G.rowMass x w := by
  unfold rowMass unitsOn
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  have h : ((Finset.univ.filter (G.D x)).filter (fun y => y ∈ G.F)) = G.F.filter (G.D x) := by
    ext y
    simp [and_comm]
  rw [← Finset.sum_filter, h]
  simp

lemma rowMass_le (x y : V) (w : V → ℕ) (hd : G.D x y) : w y ≤ G.rowMass x w :=
  Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)

lemma hit_of_not_miss (x : V) (s : Draw V b) (h : ¬ miss (G.C.filter (G.D x)) s) :
    G.hit s x := by
  by_contra he
  apply h
  intro y hy hzero
  obtain ⟨hyC, hd⟩ := Finset.mem_filter.mp hy
  exact he ⟨y, hyC, hd, hzero⟩

lemma collect (A : Finset V) (P : V → Draw V b → (V → ℕ) → Prop) (c : ℝ)
    (h : ∀ x ∈ A, ∃ p : Draw V b → V → ℕ,
      (∀ s, G.safe s (p s)) ∧ (∀ s, P x s (p s)) ∧ cost p ≤ c) :
    ∃ u : Draw V b → V → ℕ, (∀ s, G.safe s (u s)) ∧
      (∀ s x, x ∈ A → ∃ w : V → ℕ, (∀ y, w y ≤ u s y) ∧ P x s w) ∧
      cost u ≤ A.card * c := by
  let p := fun x => if hx : x ∈ A then (h x hx).choose else 0
  have hp (x) (hx : x ∈ A) : (∀ s, G.safe s (p x s)) ∧
      (∀ s, P x s (p x s)) ∧ cost (p x) ≤ c := by
    unfold p
    rw [dif_pos hx]
    exact (h x hx).choose_spec
  refine ⟨fun s => ∑ x ∈ A, p x s, ?_, ?_, ?_⟩
  · intro s
    exact G.safe_sum A (fun x => p x s) (fun x hx => (hp x hx).1 s)
  · intro s x hx
    refine ⟨p x s, ?_, (hp x hx).2.1 s⟩
    intro y
    change p x s y ≤ (∑ i ∈ A, p i s) y
    rw [Finset.sum_apply]
    exact Finset.single_le_sum (f := fun i => p i s y) (fun _ _ => Nat.zero_le _) hx
  · rw [cost_sum A p]
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul A (fun x => cost (p x)) c
      (fun x hx => (hp x hx).2.2)

lemma from_sample (p : V → Draw V b → V → ℕ)
    (hp : ∀ x ∈ G.zone, G.Ready x (p x)) (x : V) (hx : x ∈ G.C) :
    ∃ u : Draw V b → V → ℕ,
      (∀ s, G.safe s (u s)) ∧ (∀ s, s x = 0 → G.e ≤ u s x) ∧
      cost u ≤ (b : ℝ)⁻¹ * (2 * (G.e : ℝ)) := by
  have hxZ : x ∈ G.zone := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  have hr := hp x hxZ
  refine ⟨fun s => if s x = 0 then p x s else 0, ?_, ?_, ?_⟩
  · intro s
    change G.safe s (if s x = 0 then p x s else 0)
    by_cases h : s x = 0
    · rw [if_pos h]
      exact hr.safe_all s
    · rw [if_neg h]
      exact G.safe_zero s
  · intro s h
    change G.e ≤ (if s x = 0 then p x s else 0) x
    rw [if_pos h]
    exact hr.grant s
  · rw [cost_pick x (p x) (hr.earlier x le_rfl)]
    exact mul_le_mul_of_nonneg_left hr.cheap (by positivity)

lemma from_return (p : V → Draw V b → V → ℕ)
    (hp : ∀ x ∈ G.zone, G.Ready x (p x)) (x : V) (hx : x ∈ G.Y)
    (hy : ∃ y ∈ G.zone, G.D x y) :
    ∃ u : Draw V b → V → ℕ,
      (∀ s, G.safe s (u s)) ∧ (∀ s, ∃ y, G.D x y ∧ G.e ≤ u s y) ∧
      cost u ≤ 3 * (G.e : ℝ) := by
  obtain ⟨y, hy, hd⟩ := hy
  have hr := hp y hy
  refine ⟨fun s => bump x G.e + p y s, ?_, ?_, ?_⟩
  · exact fun s => G.safe_add (G.safe_end s x G.e (Or.inr hx)) (hr.safe_all s)
  · exact fun s => ⟨y, hd, (hr.grant s).trans (Nat.le_add_left _ _)⟩
  · rw [cost_add (fun _ : Draw V b => bump x G.e) (p y), cost_fixed, mass_bump]
    linarith only [hr.cheap]

def serviced (x : V) (s : Draw V b) (w : V → ℕ) : Prop :=
  (∃ y, G.D x y ∧ G.e ≤ (G.F.filter (G.D x)).card + w y) ∨ G.hit s x

lemma from_inner (he : 0 < G.e) (hb : 2 ≤ b) (p : V → Draw V b → V → ℕ)
    (hp : ∀ x ∈ G.zone, G.Ready x (p x)) (x : V)
    (hf : G.e ≤ ((G.F ∪ G.C).filter (G.D x)).card) :
    ∃ u : Draw V b → V → ℕ,
      (∀ s, G.safe s (u s)) ∧ (∀ s, G.serviced x s (u s)) ∧
      cost u ≤ 2 * (b : ℝ) := by
  let A := G.C.filter (G.D x)
  have hn : G.e ≤ (G.F.filter (G.D x)).card + A.card := by
    rw [Finset.filter_union] at hf
    exact hf.trans (Finset.card_union_le _ _)
  by_cases hF : (G.F.filter (G.D x)).Nonempty
  · obtain ⟨y, hy⟩ := hF
    obtain ⟨hyF, hd⟩ := Finset.mem_filter.mp hy
    refine ⟨fun s => if miss A s then bump y A.card else 0, ?_, ?_, ?_⟩
    · intro s
      change G.safe s (if miss A s then bump y A.card else 0)
      by_cases h : miss A s
      · rw [if_pos h]
        exact G.safe_end s y A.card (Or.inl hyF)
      · rw [if_neg h]
        exact G.safe_zero s
    · intro s
      change G.serviced x s (if miss A s then bump y A.card else 0)
      by_cases h : miss A s
      · rw [if_pos h]
        exact Or.inl ⟨y, hd, by rw [bump_self]; exact hn⟩
      · exact Or.inr (G.hit_of_not_miss x s h)
    · rw [cost_miss A (fun _ : Draw V b => bump y A.card) (by intros; rfl),
        cost_fixed, mass_bump]
      linarith only [rho_card hb A.card, Nat.cast_nonneg (α := ℝ) b]
  · have ht : (G.F.filter (G.D x)).card = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hF (Finset.card_pos.mp h))
    have hA : G.e ≤ A.card := by omega
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image A G.rank (Finset.card_pos.mp (he.trans_le hA))
    obtain ⟨hyC, hd⟩ := Finset.mem_filter.mp hy
    have hr := hp y (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hyC))))
    refine ⟨fun s => if miss A s then p y s else 0, ?_, ?_, ?_⟩
    · intro s
      change G.safe s (if miss A s then p y s else 0)
      by_cases h : miss A s
      · rw [if_pos h]
        exact hr.safe_all s
      · rw [if_neg h]
        exact G.safe_zero s
    · intro s
      change G.serviced x s (if miss A s then p y s else 0)
      by_cases h : miss A s
      · rw [if_pos h]
        exact Or.inl ⟨y, hd, (hr.grant s).trans (Nat.le_add_left _ _)⟩
      · exact Or.inr (G.hit_of_not_miss x s h)
    · rw [cost_miss A (p y) (fun z hz => hr.earlier z (hmin z hz))]
      have hAe : (G.e : ℝ) ≤ A.card := by exact_mod_cast hA
      calc
        _ ≤ rho b ^ A.card * (2 * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hr.cheap.trans (by linarith only [hAe]))
            (pow_nonneg (rho_nonneg hb) _)
        _ = 2 * (rho b ^ A.card * (A.card : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (rho_card hb A.card) (by norm_num)

lemma finish_rows (Z : Finset V) (s : Draw V b) (w : V → ℕ)
    (hz : ∀ x ∈ G.F, x ∉ Z → G.e ≤ (G.F.filter (G.D x)).card)
    (hsafe : G.safe s w)
    (hc : ∀ y ∈ G.C, s y = 0 → G.e ≤ w y)
    (hy : ∀ x ∈ G.Y, ∃ y, G.D x y ∧ G.e ≤ w y)
    (hf : ∀ x ∈ G.F ∩ Z, G.serviced x s w) :
    ∀ x, 0 < (unitsOn G.F + w) x → G.e ≤ G.rowMass x (unitsOn G.F + w) := by
  intro x hx
  rw [G.rowMass_base]
  have hh : G.hit s x → G.e ≤ G.rowMass x w := by
    rintro ⟨y, hyC, hd, hy0⟩
    exact (hc y hyC hy0).trans (G.rowMass_le x y w hd)
  by_cases hxF : x ∈ G.F
  · by_cases hxZ : x ∈ Z
    · rcases hf x (Finset.mem_inter.mpr ⟨hxF, hxZ⟩) with ⟨y, hd, he⟩ | hit
      · exact he.trans (Nat.add_le_add le_rfl (G.rowMass_le x y w hd))
      · exact (hh hit).trans (Nat.le_add_left _ _)
    · exact (hz x hxF hxZ).trans (Nat.le_add_right _ _)
  · refine le_trans ?_ (Nat.le_add_left _ _)
    by_cases hxY : x ∈ G.Y
    · obtain ⟨y, hd, he⟩ := hy x hxY
      exact he.trans (G.rowMass_le x y w hd)
    · have hw : 0 < w x := by simpa [unitsOn, hxF] using hx
      rcases hsafe x hw hxF hxY with ⟨y, hd, he⟩ | hit
      · exact he.trans (G.rowMass_le x y w hd)
      · exact hh hit


private lemma num_bound {z e f c y m : ℕ}
    (hm : (m : ℝ) ≤ (f : ℝ) + ((c : ℝ) * ((b : ℝ)⁻¹ * (2 * (e : ℝ))) +
      (y : ℝ) * (3 * (e : ℝ)) + (z : ℝ) * (2 * (b : ℝ)) + 2 * (e : ℝ))) :
    b * m ≤ b * f + 2 * e * c + 3 * e * b * y + 2 * b * b * z + 2 * e * b := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have hh : (b : ℝ) * (m : ℝ) ≤ (b : ℝ) * (f : ℝ) + 2 * (e : ℝ) * (c : ℝ) +
      3 * (e : ℝ) * (b : ℝ) * (y : ℝ) + 2 * (b : ℝ) * (b : ℝ) * (z : ℝ) +
      2 * (e : ℝ) * (b : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg b)).trans_eq ?_
    field_simp
    <;> ring
  exact_mod_cast hh

theorem build (Z : Finset V) (he : 0 < G.e) (hb : 2 ≤ b)
    (hn : (G.F ∪ G.C).Nonempty)
    (ho : ∀ x ∈ G.C, (G.C.filter (fun y => G.D x y ∧ G.rank x ≤ G.rank y)).card ≤ 2)
    (hf : ∀ x ∈ G.F, G.e ≤ ((G.F ∪ G.C).filter (G.D x)).card)
    (hz : ∀ x ∈ G.F, x ∉ Z → G.e ≤ (G.F.filter (G.D x)).card)
    (hc : ∀ x ∈ G.C, b + 2 ≤ (G.zone.filter (G.D x)).card)
    (hy : ∀ x ∈ G.Y, ∃ y ∈ G.zone, G.D x y) :
    ∃ w : V → ℕ, (∃ x, 0 < w x) ∧
      (∀ x, 0 < w x → G.e ≤ G.rowMass x w) ∧
      b * mass w ≤ b * G.F.card + 2 * G.e * G.C.card + 3 * G.e * b * G.Y.card +
        2 * b * b * Z.card + 2 * G.e * b := by
  obtain ⟨p, hp⟩ := G.ready_all hb ho hc
  obtain ⟨x₀, hx₀⟩ := hn
  have h₀ := hp x₀ (Finset.mem_union.mpr (Or.inl hx₀))
  obtain ⟨u, hu, U, hu'⟩ := G.collect (b := b) G.C
    (fun x s w => s x = 0 → G.e ≤ w x)
    ((b : ℝ)⁻¹ * (2 * (G.e : ℝ))) (G.from_sample p hp)
  obtain ⟨v, hv, V', hv'⟩ := G.collect (b := b) G.Y
    (fun x _ w => ∃ y, G.D x y ∧ G.e ≤ w y)
    (3 * (G.e : ℝ)) (fun x hx => G.from_return p hp x hx (hy x hx))
  obtain ⟨z, hzs, Z', hzc⟩ := G.collect (b := b) (G.F ∩ Z) G.serviced
    (2 * (b : ℝ)) (fun x hx => G.from_inner he hb p hp x (hf x (Finset.mem_inter.mp hx).1))
  let extra (s : Draw V b) := u s + v s + z s + p x₀ s
  let full (s : Draw V b) := unitsOn G.F + extra s
  have hz' : cost z ≤ (Z.card : ℝ) * (2 * (b : ℝ)) := by
    refine hzc.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := G.F) (s₂ := Z))
  have hsum : cost full ≤ (G.F.card : ℝ) + ((G.C.card : ℝ) * ((b : ℝ)⁻¹ * (2 * (G.e : ℝ))) +
      (G.Y.card : ℝ) * (3 * (G.e : ℝ)) + (Z.card : ℝ) * (2 * (b : ℝ)) + 2 * (G.e : ℝ)) := by
    unfold full extra
    rw [cost_add (fun _ : Draw V b => unitsOn G.F)
      (fun s => u s + v s + z s + p x₀ s), cost_fixed, mass_unitsOn,
      cost_add (fun s => u s + v s + z s) (p x₀), cost_add (fun s => u s + v s) z,
      cost_add u v]
    exact add_le_add le_rfl (add_le_add (add_le_add (add_le_add hu' hv') hz') h₀.cheap)
  obtain ⟨s, hs⟩ := avg_exists (fun s => (mass (full s) : ℝ))
  have hm : (mass (full s) : ℝ) ≤ cost full := hs
  refine ⟨full s, ⟨x₀, ?_⟩, ?_, num_bound (hm.trans hsum)⟩
  · have hgrant := h₀.grant s
    simp only [full, extra, Pi.add_apply]
    omega
  · apply G.finish_rows Z s (extra s) hz
    · exact G.safe_add (G.safe_add (G.safe_add (hu s) (hv s)) (hzs s)) (h₀.safe_all s)
    · intro y hyC hys
      obtain ⟨w, hw, hg⟩ := U s y hyC
      have hle := (hg hys).trans (hw y)
      simp only [extra, Pi.add_apply]
      omega
    · intro x hx
      obtain ⟨w, hw, y, hd, hg⟩ := V' s x hx
      refine ⟨y, hd, ?_⟩
      have hle := hg.trans (hw y)
      simp only [extra, Pi.add_apply]
      omega
    · intro x hx
      obtain ⟨w, hw, hg⟩ := Z' s x hx
      rcases hg with ⟨y, hd, hy⟩ | hit
      · refine Or.inl ⟨y, hd, ?_⟩
        have hle := hw y
        simp only [extra, Pi.add_apply]
        omega
      · exact Or.inr hit

end Board

theorem sample {V : Type} [Fintype V] (D : V → V → Prop) (e b : ℕ)
    (F C Y Z : Finset V) (he : 0 < e) (hb : 2 ≤ b) (hn : (F ∪ C).Nonempty)
    (hp : ∀ A : Finset V, A ⊆ C → A.Nonempty → ∃ x ∈ A, (A.filter (D x)).card ≤ 2)
    (hf : ∀ x ∈ F, e ≤ ((F ∪ C).filter (D x)).card)
    (hz : ∀ x ∈ F, x ∉ Z → e ≤ (F.filter (D x)).card)
    (hc : ∀ x ∈ C, b+2 ≤ ((F ∪ C ∪ Y).filter (D x)).card)
    (hy : ∀ x ∈ Y, ∃ y ∈ F ∪ C ∪ Y, D x y) :
    ∃ w : V → ℕ, (∃ x, 0 < w x) ∧
      (∀ x, 0 < w x → e ≤ ∑ y ∈ Finset.univ.filter (D x), w y) ∧
      b * (∑ y, w y) ≤ b * F.card + 2 * e * C.card + 3 * e * b * Y.card +
        2 * b * b * Z.card + 2 * e * b := by
  letI : NeZero b := ⟨by omega⟩
  obtain ⟨r, hr⟩ := peel_order D C hp
  let G : Board V := ⟨D, e, F, C, Y, r⟩
  exact G.build Z he hb hn hr hf hz hc hy

end
end LW


namespace LW
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (D : V → V → Prop)

def row (x : V) := Finset.univ.filter (D x)

def walk (t : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧ ∀ i < t, D (f i) (f (i + 1))

def J (i : ℕ) (Z : Finset V) :=
  Finset.univ.filter (fun v => ∃ t < i, ∃ z ∈ Z, walk D t z v)

def L (i : ℕ) (Z : Finset V) := J D i Z \ J D (i - 1) Z

def extOut (S : Finset V) :=
  Finset.univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, D x y)

def strong (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x = y ∨ ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧
    (∀ i ≤ t, f i ∈ S) ∧ ∀ i < t, D (f i) (f (i + 1))

def Family (q r H : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun F : Finset V =>
    strong D F ∧ q + 1 ≤ F.card ∧ F.card ≤ r + H ∧ (extOut D F).card = r - 1)

def Valid (q r H : ℕ) (wit : Finset V → ℕ → Option (Finset V)) : Prop :=
    (∀ (Z : Finset V) (j : ℕ) (F : Finset V), 2 ≤ j → wit Z j = some F →
      F ∈ Family D q r H ∧ F ⊆ L D (j - 1) Z ∧ extOut D F = L D j Z) ∧
    (∀ (Z : Finset V) (j : ℕ), 2 ≤ j →
      (∃ F ∈ Family D q r H, F ⊆ L D (j - 1) Z ∧ extOut D F = L D j Z) → (wit Z j).isSome = true)

def A (wit : Finset V → ℕ → Option (Finset V)) (i : ℕ) (Z : Finset V) :=
    ((Finset.Icc 2 i).filter (fun j => (wit Z j).isSome = true)).card

def u (r : ℕ) (wit : Finset V → ℕ → Option (Finset V)) (i : ℕ) (Z : Finset V) : ℤ :=
    ((J D i Z).card : ℤ) + (A wit i Z : ℤ) - (((i - 1) * r + Z.card : ℕ) : ℤ)

def X (j : ℕ) (Z : Finset V) :=
        (L D j Z).filter (fun v => ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V,
          f 0 = v ∧ f t ∈ J D (j - 1) Z ∧
          (∀ idx ≤ t, f idx ∈ J D j Z) ∧ ∀ idx < t, D (f idx) (f (idx + 1)))

def G (j : ℕ) (Z : Finset V) := L D j Z \ X D j Z

variable {D} {x y : V} {Z : Finset V} {i j : ℕ}

lemma memJ : x ∈ J D i Z ↔ ∃ t < i, ∃ z ∈ Z, walk D t z x := by simp [J]

@[simp] lemma J_zero (D : V → V → Prop) (Z : Finset V) : J D 0 Z = ∅ := by
  ext x; simp [memJ]

@[simp] lemma J_one (D : V → V → Prop) (Z : Finset V) : J D 1 Z = Z := by
  ext x
  rw [memJ]
  constructor
  · rintro ⟨t,ht,z,hz,f,hf,he,_⟩
    have : t = 0 := by omega
    subst t
    rw [← he,hf]
    exact hz
  · exact fun h => ⟨0,by decide,x,h,fun _ => x,rfl,rfl,fun _ hi => by omega⟩

@[simp] lemma L_zero (D : V → V → Prop) (Z : Finset V) : L D 0 Z = ∅ := by simp [L]
@[simp] lemma L_one (D : V → V → Prop) (Z : Finset V) : L D 1 Z = Z := by simp [L]
@[simp] lemma X_one (D : V → V → Prop) (Z : Finset V) : X D 1 Z = ∅ := by simp [X]

lemma monoJ (hij : i ≤ j) : J D i Z ⊆ J D j Z := by
  intro x hx
  obtain ⟨t,ht,h⟩ := memJ.mp hx
  exact memJ.mpr ⟨t,ht.trans_le hij,h⟩

lemma memJL (hx : x ∈ L D i Z) : x ∈ J D i Z := (Finset.mem_sdiff.mp hx).1
lemma subX : X D i Z ⊆ L D i Z := Finset.filter_subset _ _
lemma subG : G D i Z ⊆ L D i Z := Finset.sdiff_subset

lemma unionJL (D : V → V → Prop) (Z : Finset V) (i : ℕ) :
    J D i Z ∪ L D (i + 1) Z = J D (i + 1) Z := by
  ext x
  simp only [Finset.mem_union,L,Nat.add_sub_cancel,Finset.mem_sdiff]
  exact ⟨fun h => h.elim (fun p => monoJ (Nat.le_succ i) p) And.left,
    fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩⟩

lemma cardJL (D : V → V → Prop) (Z : Finset V) (i : ℕ) :
    (J D (i + 1) Z).card = (J D i Z).card + (L D (i + 1) Z).card := by
  rw [← unionJL D Z i,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hx hy =>
    (Finset.mem_sdiff.mp hy).2 (by simpa using hx)

lemma nextJ (hx : x ∈ J D i Z) (h : D x y) : y ∈ J D (i + 1) Z := by
  obtain ⟨t,ht,z,hz,f,hf,he,hs⟩ := memJ.mp hx
  let g (n : ℕ) := if n ≤ t then f n else y
  refine memJ.mpr ⟨t+1,by omega,z,hz,g,by simp [g,hf],by simp [g],?_⟩
  intro n hn
  by_cases heq : n = t
  · subst n; simpa [g,he] using h
  · simpa only [g,if_pos (show n ≤ t by omega),if_pos (show n + 1 ≤ t by omega)]
      using hs n (by omega)
end
end LW


namespace LW

theorem sqrt_bounds (q : ℕ) (hq : 10 ^ 9 ≤ q) :
    2 ≤ Nat.sqrt (q - 1) + 1 ∧ q ≤ (Nat.sqrt (q - 1) + 1)^2 ∧
    20000 * (Nat.sqrt (q - 1) + 1) ≤ q := by
  have hpos : 0 < Nat.sqrt (q - 1) := Nat.sqrt_pos.mpr (by omega)
  have hsq := Nat.succ_le_succ_sqrt' (q - 1)
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : Nat.sqrt (q - 1) ≤ 40000
  · omega
  · have ht := Nat.mul_le_mul_right (Nat.sqrt (q - 1))
      (show 40000 ≤ Nat.sqrt (q - 1) by omega)
    have hlu := Nat.sqrt_le (q - 1)
    omega

theorem surplus_budget (q s b f c y z : ℕ)
    (hs : 2 ≤ s) (hsq : 20000 * s ≤ q)
    (hqb : q ≤ b^2) (hbq : 20000 * b ≤ q)
    (hf : f ≤ (q - 50 * (b + s) + 1) * (q + s) + 8 * s)
    (hc : c ≤ 3 * q) (hy : y ≤ 8 * (b + s)) (hz : z ≤ 4 * q) :
    b * f + 2 * (q + 1) * c + 3 * (q + 1) * b * y + 2 * b * b * z +
      2 * (q + 1) * b ≤ b * (q * (q + 1)) := by
  let m := b + s
  let r := q + s
  have he : q + 1 ≤ r := by unfold r; omega
  have hbm : b ≤ m := by unfold m; omega
  have hsm : s ≤ m := by unfold m; omega
  have hm : 1 ≤ m := by omega
  have hcut : (q - 50 * (b + s)) + 50 * (b + s) = q := by omega
  have hfr : f + 40 * m * r ≤ q * (q + 1) := by
    have hs' : (q + 1) * s + 8 * s ≤ 10 * m * r := by
      calc
        _ = (q + 9) * s := by ring
        _ ≤ (10 * r) * m := Nat.mul_le_mul (by omega) hsm
        _ = _ := by ring
    have ht := congrArg (fun t : ℕ => (t + 1) * (q + s)) hcut
    change (q - 50 * (b + s) + 50 * (b + s) + 1) * (q + s) = (q + 1) * (q + s) at ht
    unfold m r at hs' ⊢
    ring_nf at ht hf hs' ⊢
    linarith only [ht, hf, hs']
  have h1 : 2 * (q + 1) * c ≤ b * (6 * m * r) := by
    calc
      _ ≤ 2 * r * (3 * q) := Nat.mul_le_mul (Nat.mul_le_mul_left _ he) hc
      _ = (6 * r) * q := by ring
      _ ≤ (6 * r) * b^2 := Nat.mul_le_mul_left _ hqb
      _ = b * (6 * b * r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left b (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 6 hbm))
  have h2 : 3 * (q + 1) * b * y ≤ b * (24 * m * r) := by
    calc
      _ ≤ 3 * r * b * (8 * m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 he)) hy
      _ = _ := by ring
  have h3 : 2 * b * b * z ≤ b * (8 * m * r) := by
    calc
      _ ≤ 2 * b * m * (4 * r) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hbm)
          (hz.trans (Nat.mul_le_mul_left 4 (by omega)))
      _ = _ := by ring
  have h4 : 2 * (q + 1) * b ≤ b * (2 * m * r) := by
    have hr : q + 1 ≤ m * r := he.trans (by simpa using Nat.mul_le_mul_right r hm)
    calc
      _ ≤ 2 * (m * r) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hr)
      _ = _ := by ring
  calc
    _ ≤ b * f + b * (6 * m * r) + b * (24 * m * r) + b * (8 * m * r) + b * (2 * m * r) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3) h4
    _ = b * (f + 40 * m * r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left b hfr

theorem prefix_budget_fine (q s f c y z : ℕ)
    (hq : 10^9 ≤ q) (hsq : 20000 * s ≤ q)
    (hf : f ≤ (q / 20 + 1) * (q + s + 8 * s))
    (hc : c ≤ q + s + 8 * s) (hy : y ≤ 8 * s + 10) (hz : z ≤ q + s + 8 * s) :
    100 * (8 * f + 2 * (q + 1) * c + 3 * (q + 1) * 8 * y + 2 * 8 * 8 * z +
      2 * (q + 1) * 8) < 8 * 31 * q^2 := by
  have he : 1000 * (q + 1) ≤ 1001 * q := by omega
  have h1 := Nat.mul_le_mul (show 1000 * (q / 20 + 1) ≤ 51 * q by omega)
    (show 1000 * (q + s + 8 * s) ≤ 1001 * q by omega)
  have h2 := Nat.mul_le_mul he (show 1000 * c ≤ 1001 * q by omega)
  have h3 := Nat.mul_le_mul he (show 1000 * y ≤ q by omega)
  have h4 : 1000 * z ≤ 1001 * q := by omega
  have h5 := Nat.mul_le_mul_right q (show 10000 ≤ q by omega)
  have h6 : 0 < q := by omega
  ring_nf at hf h1 h2 h3 h4 he h5 ⊢
  linarith only [hf, h1, h2, h3, h4, he, h5, h6]

theorem prefix_budget (q s f c y z : ℕ)
    (hq : 10^9 ≤ q) (hsq : 20000 * s ≤ q)
    (hf : f ≤ (q / 20 + 1) * (q + s + 8 * s))
    (hc : c ≤ q + s + 8 * s) (hy : y ≤ 8 * s + 10) (hz : z ≤ q + s + 8 * s) :
    8 * f + 2 * (q + 1) * c + 3 * (q + 1) * 8 * y + 2 * 8 * 8 * z +
      2 * (q + 1) * 8 ≤ 8 * (q * (q + 1)) := by
  have h := prefix_budget_fine q s f c y z hq hsq hf hc hy hz
  ring_nf at h ⊢
  linarith only [h, Nat.zero_le q, Nat.zero_le (q^2)]

end LW


namespace LW
open scoped Classical

lemma sink {V : Type} [Fintype V] {D : V → V → Prop} {S T : Finset V}
    (hne : S.Nonempty) (hcl : ∀ x ∈ S, row D x ⊆ S ∪ T) :
    ∃ F ⊆ S, F.Nonempty ∧ strong D F ∧ extOut D F ⊆ T := by
  let P (n : ℕ) := ∃ F : Finset V, F ⊆ S ∧ F.Nonempty ∧
    (∀ x ∈ F, row D x ⊆ F ∪ T) ∧ F.card = n
  have hex : ∃ n, P n := ⟨S.card, S, Finset.Subset.refl _, hne, hcl, rfl⟩
  obtain ⟨F, hFS, hF, hclosed, hcard⟩ := Nat.find_spec hex
  refine ⟨F, hFS, hF, ?_, ?_⟩
  · intro x hx
    let reach (y : V) := ∃ t : ℕ, ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧
      (∀ i ≤ t, f i ∈ F) ∧ ∀ i < t, D (f i) (f (i + 1))
    let R := F.filter reach
    have hRF : R ⊆ F := Finset.filter_subset _ _
    have hR : R.Nonempty := by
      refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
      exact ⟨0, fun _ => x, rfl, rfl, fun _ _ => hx, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    have hRC : ∀ a ∈ R, row D a ⊆ R ∪ T := by
      intro a ha b hb
      obtain ⟨haF, t, f, h0, ht, hf, hd⟩ := Finset.mem_filter.mp ha
      rcases Finset.mem_union.mp (hclosed a haF hb) with hbF | hbT
      · apply Finset.mem_union.mpr
        left
        refine Finset.mem_filter.mpr ⟨hbF, ?_⟩
        let g := fun i : ℕ => if i ≤ t then f i else b
        have heq (i : ℕ) (hi : i ≤ t) : g i = f i := if_pos hi
        have hend : g (t + 1) = b := if_neg (by omega)
        refine ⟨t + 1, g, (heq 0 (Nat.zero_le _)).trans h0, hend, ?_, ?_⟩
        · intro i hi
          rcases Nat.eq_or_lt_of_le hi with h | h
          · rw [h, hend]
            exact hbF
          · have hle : i ≤ t := by omega
            rw [heq i hle]
            exact hf i hle
        · intro i hi
          by_cases h : i = t
          · subst i
            rw [heq t le_rfl, ht, hend]
            exact (Finset.mem_filter.mp hb).2
          · have hlt : i < t := by omega
            rw [heq i hlt.le, heq (i + 1) hlt]
            exact hd i hlt
      · exact Finset.mem_union.mpr (Or.inr hbT)
    have hmin : Nat.find hex ≤ R.card :=
      Nat.find_min' hex ⟨R, hRF.trans hFS, hR, hRC, rfl⟩
    have he : R = F := Finset.eq_of_subset_of_card_le hRF (hcard.le.trans hmin)
    intro y hy
    have hyR : y ∈ R := he.symm ▸ hy
    obtain ⟨t, f, h0, ht, hf, hd⟩ := (Finset.mem_filter.mp hyR).2
    rcases Nat.eq_zero_or_pos t with h | h
    · subst t
      exact Or.inl (h0.symm.trans ht)
    · exact Or.inr ⟨t, h, f, h0, ht, hf, hd⟩
  · intro y hy
    obtain ⟨hn, x, hx, hxy⟩ := (Finset.mem_filter.mp hy).2
    have hrow : y ∈ row D x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    exact (Finset.mem_union.mp (hclosed x hx hrow)).resolve_left hn

end LW


namespace LW
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : V → V → Prop} {i : ℕ} {Z : Finset V}

private lemma return_step {x y : V} (hx : x ∈ L D i Z) (hd : D x y)
    (hy : y ∈ J D i Z) (h : y ∈ J D (i-1) Z ∨ y ∈ X D i Z) : x ∈ X D i Z := by
  have hex : ∃ t : ℕ, ∃ f : ℕ → V, f 0 = y ∧ f t ∈ J D (i-1) Z ∧
      (∀ n ≤ t, f n ∈ J D i Z) ∧ ∀ n < t, D (f n) (f (n+1)) := by
    rcases h with h | h
    · exact ⟨0, fun _ => y, rfl, h, fun _ _ => hy, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    · obtain ⟨_, t, _, f, hf⟩ := Finset.mem_filter.mp h
      exact ⟨t, f, hf⟩
  obtain ⟨t, f, hf, hend, hmem, hwalk⟩ := hex
  let g : ℕ → V := fun
    | 0 => x
    | n+1 => f n
  apply Finset.mem_filter.mpr
  refine ⟨hx, t+1, Nat.succ_pos _, g, rfl, ?_, ?_, ?_⟩
  · exact hend
  · intro n hn
    cases n with
    | zero => exact memJL hx
    | succ n => exact hmem n (by omega)
  · intro n hn
    cases n with
    | zero =>
      change D x (f 0)
      rw [hf]
      exact hd
    | succ n => exact hwalk n (by omega)

theorem closedG : ∀ x ∈ G D i Z, row D x ⊆ G D i Z ∪ L D (i+1) Z := by
  intro x hx y hy
  have hd : D x y := (Finset.mem_filter.mp hy).2
  have hxL := subG hx
  have hnext := nextJ (memJL hxL) hd
  rw [← unionJL D Z i] at hnext
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp hnext with hyJ | hyL
  · have hn : ¬ (y ∈ J D (i-1) Z ∨ y ∈ X D i Z) :=
      fun h => (Finset.mem_sdiff.mp hx).2 (return_step hxL hd hyJ h)
    exact Or.inl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hyJ, fun hm => hn (Or.inl hm)⟩, fun hm => hn (Or.inr hm)⟩)
  · exact Or.inr hyL

private lemma first_entry (f : ℕ → V) (t : ℕ) (S : Finset V)
    (h0 : f 0 ∉ S) (ht : f t ∈ S) :
    ∃ n, n < t ∧ f n ∉ S ∧ f (n+1) ∈ S := by
  by_contra h
  have hn (n : ℕ) : n ≤ t → f n ∉ S := by
    induction n with
    | zero => exact fun _ => h0
    | succ n ih =>
      intro hle hmem
      exact h ⟨n, by omega, ih (by omega), hmem⟩
  exact hn t le_rfl ht

private lemma return_extend (Y : Finset V) (h : Y.card < (X D i Z).card) :
    ∃ x ∈ X D i Z, x ∉ Y ∧ ∃ y ∈ J D (i-1) Z ∪ Y, D x y := by
  obtain ⟨v, hv⟩ := Finset.sdiff_nonempty_of_card_lt_card h
  obtain ⟨hvX, hvY⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hvL, t, _, f, hf, hend, hmem, hwalk⟩ := Finset.mem_filter.mp hvX
  have hf0 : f 0 ∉ J D (i-1) Z ∪ Y := by
    rw [hf]
    exact fun hm => (Finset.mem_union.mp hm).elim (Finset.mem_sdiff.mp hvL).2 hvY
  obtain ⟨n, hn, hout, hin⟩ := first_entry f t (J D (i-1) Z ∪ Y) hf0
    (Finset.mem_union.mpr (Or.inl hend))
  have hnL : f n ∈ L D i Z := Finset.mem_sdiff.mpr
    ⟨hmem n hn.le, fun hprev => hout (Finset.mem_union.mpr (Or.inl hprev))⟩
  have hnY : f n ∉ Y := fun hy => hout (Finset.mem_union.mpr (Or.inr hy))
  refine ⟨f n, ?_, hnY, f (n+1), hin, hwalk n hn⟩
  apply Finset.mem_filter.mpr
  refine ⟨hnL, t-n, by omega, fun j => f (n+j), by simp, ?_, ?_, ?_⟩
  · change f (n+(t-n)) ∈ J D (i-1) Z
    rw [Nat.add_sub_of_le hn.le]
    exact hend
  · intro j hj
    exact hmem (n+j) (by omega)
  · intro j hj
    change D (f (n+j)) (f (n+(j+1)))
    rw [← Nat.add_assoc]
    exact hwalk (n+j) (by omega)

theorem selectY {k : ℕ} (hk : k ≤ (X D i Z).card) :
    ∃ Y ⊆ X D i Z, Y.card = k ∧ ∀ x ∈ Y, ∃ y ∈ J D (i-1) Z ∪ Y, D x y := by
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, fun x hx => (Finset.notMem_empty x hx).elim⟩
  | succ k ih =>
    obtain ⟨Y, hY, hcard, hnext⟩ := ih (by omega)
    obtain ⟨x, hx, hn, hy⟩ := return_extend (D := D) (i := i) (Z := Z) Y (by omega)
    refine ⟨insert x Y, Finset.insert_subset hx hY, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hn, hcard]
    · intro z hz
      have hz' : ∃ y ∈ J D (i-1) Z ∪ Y, D z y := by
        rcases Finset.mem_insert.mp hz with he | hm
        · subst z
          exact hy
        · exact hnext z hm
      obtain ⟨y, hym, hd⟩ := hz'
      refine ⟨y, Finset.mem_union.mpr ?_, hd⟩
      exact (Finset.mem_union.mp hym).imp_right (fun h => Finset.mem_insert_of_mem h)

end
end LW


namespace LW
open scoped Classical

private lemma surplus_Icc {i : ℕ} (hi : 1 ≤ i) :
    Finset.Icc 2 (i + 1) = insert (i + 1) (Finset.Icc 2 i) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

lemma u_one {V : Type} [Fintype V] (D : V → V → Prop) (r : ℕ)
    (wit : Finset V → ℕ → Option (Finset V)) (Z : Finset V) :
    u D r wit 1 Z = 0 := by
  have hi : Finset.Icc (2 : ℕ) 1 = ∅ := by
    ext k
    simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
    omega
  simp [u, A, hi]

lemma stepU {V : Type} [Fintype V] (D : V → V → Prop) (r : ℕ)
    (wit : Finset V → ℕ → Option (Finset V)) (Z : Finset V) (i : ℕ) (hi : 1 ≤ i) :
    u D r wit (i + 1) Z = u D r wit i Z + ((L D (i + 1) Z).card : ℤ) - (r : ℤ) +
      (if (wit Z (i + 1)).isSome = true then 1 else 0) := by
  have hA : A wit (i + 1) Z = A wit i Z +
      (if (wit Z (i + 1)).isSome = true then 1 else 0) := by
    unfold A
    rw [surplus_Icc hi, Finset.filter_insert]
    have hn : i + 1 ∉ (Finset.Icc 2 i).filter (fun j => (wit Z j).isSome = true) := by
      intro hh
      exact (Nat.not_succ_le_self i) (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2
    by_cases h : (wit Z (i + 1)).isSome = true
    · simp only [if_pos h, Finset.card_insert_of_notMem hn]
    · simp only [if_neg h, Nat.add_zero]
  have hm : i * r = (i - 1) * r + r := by
    have hh := Nat.succ_mul (i - 1) r
    rw [show (i - 1).succ = i from by omega] at hh
    exact hh
  unfold u
  rw [cardJL D Z i, hA, Nat.add_sub_cancel, hm]
  by_cases h : (wit Z (i + 1)).isSome = true
  · simp only [if_pos h]
    omega
  · simp only [if_neg h]
    omega

lemma surplus_induct (u : ℕ → ℤ) (H T : ℕ) (h1 : u 1 = 0)
    (step : ∀ j, 2 ≤ j → j ≤ T + 1 → (∀ i, 1 ≤ i → i < j → 0 ≤ u i) →
      min (H : ℤ) (u (j - 1)) ≤ u j) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ T + 1 → 0 ≤ u i ∧ min (H : ℤ) (u i) ≤ u j := by
  have hp : ∀ j, 1 ≤ j → j ≤ T + 1 → 0 ≤ u j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj hjT
      by_cases h : j = 1
      · simpa only [h, h1] using (le_refl (0 : ℤ))
      · have hj2 : 2 ≤ j := by omega
        have hprev : ∀ i, 1 ≤ i → i < j → 0 ≤ u i :=
          fun i hi hij => ih i hij hi (hij.le.trans hjT)
        have hH : (0 : ℤ) ≤ (H : ℤ) := by positivity
        exact le_trans (le_min hH (hprev (j - 1) (by omega) (by omega)))
          (step j hj2 hjT hprev)
  intro i j hi hij hj
  refine ⟨hp i hi (hij.trans hj), ?_⟩
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j + 1
    · rw [he]
      exact min_le_right _ _
    · have hle : i ≤ j := by omega
      have hprev := ih hle (by omega)
      have hnext := step (j + 1) (by omega) hj
        (fun k hk hkj => hp k hk (hkj.le.trans hj))
      rw [Nat.add_sub_cancel] at hnext
      exact le_trans (le_min (min_le_left _ _) hprev) hnext

lemma surplus_sum (u f : ℕ → ℤ) (t : ℕ) (h1 : u 1 = 0)
    (step : ∀ i, 1 ≤ i → i ≤ t → u (i + 1) = u i + f (i + 1)) :
    ∀ j ∈ Finset.Icc 1 (t + 1), u j = ∑ k ∈ Finset.Icc 2 j, f k := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  induction j with
  | zero => omega
  | succ i ih =>
    by_cases hi : i = 0
    · subst i
      have he : Finset.Icc (2 : ℕ) 1 = ∅ := Finset.Icc_eq_empty_of_lt (by decide)
      simpa only [Nat.zero_add, he, Finset.sum_empty] using h1
    · have hpos : 1 ≤ i := by omega
      have hn : i + 1 ∉ Finset.Icc 2 i := by simp
      rw [step i hpos (by omega), ih ⟨hpos, by omega⟩, surplus_Icc hpos, Finset.sum_insert hn]
      exact add_comm _ _

end LW



namespace LW
open scoped Classical

theorem fall_sizes {V : Type} [Fintype V] {D : V → V → Prop}
    {wit : Finset V → ℕ → Option (Finset V)} {Z : Finset V} {T r H j : ℕ}
    (hz : Z.card ≤ r) (hj : 2 ≤ j) (hjt : j ≤ T+1)
    (hp : ∀ i, 1 ≤ i → i < j → 0 ≤ u D r wit i Z)
    (hbad : u D r wit j Z < min (H : ℤ) (u D r wit (j-1) Z)) :
    let h := r - (L D j Z).card
    (L D j Z).card < r ∧ (h = 1 → (wit Z j).isSome ≠ true) ∧
    (J D j Z).card ≤ (T+1)*r+H ∧
    (L D (j-1) Z).card + 1 ≤ r + H + h ∧
    (L D (j-2) Z).card ≤ 2*r+H+h ∧
    (L D (j-3) Z).card ≤ 3*r+H+h := by
  dsimp only
  have hH : u D r wit j Z < (H : ℤ) := hbad.trans_le (min_le_left _ _)
  have hdrop : u D r wit j Z < u D r wit (j-1) Z := hbad.trans_le (min_le_right _ _)
  have step (i : ℕ) (hi : 2 ≤ i) :
      u D r wit i Z = u D r wit (i-1) Z + ((L D i Z).card : ℤ) - (r : ℤ) +
        (if (wit Z i).isSome = true then 1 else 0) := by
    have h := stepU D r wit Z (i-1) (by omega)
    rw [show i-1+1 = i by omega] at h
    exact h
  have prev (i : ℕ) (hi : 2 ≤ i) :
      u D r wit (i-1) Z + ((L D i Z).card : ℤ) ≤ u D r wit i Z + (r : ℤ) := by
    have h := step i hi
    split at h <;> omega
  have hprev := prev j hj
  have hw : (L D j Z).card < r := by omega
  refine ⟨hw, ?_, ?_, ?_⟩
  · intro h₁ hwit
    have h := step j hj
    rw [if_pos hwit] at h
    omega
  · have hbase : (j-1)*r + Z.card ≤ (T+1)*r := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right r (show j-1 ≤ T by omega)) hz
    unfold u at hH
    omega
  · have hback (i : ℕ) (hij : i < j) :
        ((L D i Z).card : ℤ) ≤ u D r wit i Z + (r : ℤ) ∧
        u D r wit (i-1) Z ≤ u D r wit i Z + (r : ℤ) := by
      have hu₀ : u D r wit 0 Z = -(Z.card : ℤ) := by
        have hI₀ : Finset.Icc (2 : ℕ) 0 = ∅ := Finset.Icc_eq_empty_of_lt (by decide)
        simp [u, A, hI₀]
      by_cases hi₀ : i = 0
      · subst i
        simp only [L_zero, Finset.card_empty, Nat.zero_sub, hu₀]
        omega
      by_cases hi₁ : i = 1
      · subst i
        simp only [L_one, u_one, Nat.sub_self, hu₀]
        omega
      have hstep := prev i (by omega)
      have hnn := hp (i-1) (by omega) (by omega)
      omega
    have h₁ := hback (j-1) (by omega)
    have h₂ := hback (j-2) (by omega)
    have h₃ := hback (j-3) (by omega)
    rw [show j-1-1 = j-2 by omega] at h₁
    rw [show j-2-1 = j-3 by omega] at h₂
    exact ⟨by omega, by omega, by omega⟩

end LW


namespace LW
open scoped Classical

lemma witness {V : Type} [Fintype V] {D : V → V → Prop}
    {wit : Finset V → ℕ → Option (Finset V)} {Z : Finset V} {q r H i : ℕ}
    (hi : 1 ≤ i) (hv : Valid D q r H wit) (hd : ∀ x, r ≤ (row D x).card)
    (hp : ∀ d, 1 ≤ d → d ≤ 3 → ∀ S : Finset V, S.card ≤ q*d → S.Nonempty →
      ∃ x ∈ S, (S.filter (D x)).card < d)
    (hn : (G D i Z).Nonempty) (hg : (G D i Z).card ≤ r+H)
    (h2 : r+H ≤ 2*q) (hr : 1 ≤ r) :
    r-1 ≤ (L D (i+1) Z).card ∧
      ((L D (i+1) Z).card = r-1 ↔ (wit Z (i+1)).isSome = true) := by
  obtain ⟨S, hSG, hSn, hstrong, hext⟩ := sink hn (closedG (D := D) (i := i) (Z := Z))
  have hsize : S.card ≤ r + H := (Finset.card_le_card hSG).trans hg
  have hbound (x : V) (hx : x ∈ S) :
      r ≤ (S.filter (D x)).card + (extOut D S).card := by
    have hsub : row D x ⊆ S.filter (D x) ∪ extOut D S := by
      intro y hy
      have hxy : D x y := (Finset.mem_filter.mp hy).2
      apply Finset.mem_union.mpr
      by_cases h : y ∈ S
      · exact Or.inl (Finset.mem_filter.mpr ⟨h, hxy⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, x, hx, hxy⟩)
    exact (hd x).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  have hlow : r - 1 ≤ (extOut D S).card := by
    obtain ⟨x, hx, hx2⟩ := hp 2 (by decide) (by decide) S (by omega) hSn
    have := hbound x hx
    omega
  have hupper := Finset.card_le_card hext
  have hj : 2 ≤ i + 1 := by omega
  refine ⟨hlow.trans hupper, ?_⟩
  constructor
  · intro he
    have heq : (extOut D S).card = r - 1 := by omega
    have hlarge : q + 1 ≤ S.card := by
      by_contra h
      obtain ⟨x, hx, hx1⟩ := hp 1 (by decide) (by decide) S (by omega) hSn
      have := hbound x hx
      omega
    have hf : S ∈ Family D q r H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrong, hlarge, hsize, heq⟩
    apply hv.2 Z (i+1) hj
    refine ⟨S, hf, ?_, Finset.eq_of_subset_of_card_le hext (he.trans heq.symm).le⟩
    rw [Nat.add_sub_cancel]
    exact hSG.trans subG
  · intro hw
    cases hc : wit Z (i+1) with
    | none => simp [hc] at hw
    | some F =>
      obtain ⟨hf, _, he⟩ := hv.1 Z (i+1) F hj hc
      rw [← he]
      exact (Finset.mem_filter.mp hf).2.2.2.2

end LW


namespace LW
open scoped Classical

lemma no_core {V : Type} [Fintype V] {D : V → V → Prop}
    {wit : Finset V → ℕ → Option (Finset V)} {q s : ℕ} {Z : Finset V} {i : ℕ}
    (hs : 2 ≤ s) (hsq : 20000*s ≤ q) (hi : 1 ≤ i)
    (hv : Valid D q (q+s) (8*s) wit) (hd : ∀ x, q+s ≤ (row D x).card)
    (hp : ∀ d, 1 ≤ d → d ≤ 3 → ∀ S : Finset V, S.card ≤ q*d → S.Nonempty →
      ∃ x ∈ S, (S.filter (D x)).card < d)
    (hlt : (L D (i+1) Z).card < q+s)
    (hn : q+s-(L D (i+1) Z).card = 1 → (wit Z (i+1)).isSome ≠ true)
    (hsize : (L D i Z).card + 1 ≤ q+s+8*s+(q+s-(L D (i+1) Z).card)) :
    (X D i Z).card = (L D i Z).card := by
  by_contra hne
  have hxl : (X D i Z).card ≤ (L D i Z).card := Finset.card_le_card subX
  have hG : (G D i Z).Nonempty := Finset.sdiff_nonempty_of_card_lt_card
    (show (X D i Z).card < (L D i Z).card by omega)
  have hgl : (G D i Z).card ≤ (L D i Z).card := Finset.card_le_card subG
  have hbad (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
      (hgap : d ≤ q+s-(L D (i+1) Z).card) (hcard : (G D i Z).card ≤ q*d) :
      False := by
    obtain ⟨x, hx, hxd⟩ := hp d hd1 hd3 (G D i Z) hcard hG
    have hsub : row D x ⊆ (G D i Z).filter (D x) ∪ L D (i+1) Z := by
      intro y hy
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp (closedG x hx hy) with hyG | hyL
      · exact Or.inl (Finset.mem_filter.mpr ⟨hyG, (Finset.mem_filter.mp hy).2⟩)
      · exact Or.inr hyL
    have hb := (hd x).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    omega
  by_cases h1 : q+s-(L D (i+1) Z).card = 1
  · have hw := witness hi hv hd hp hG (by omega) (by omega) (by omega)
    exact hn h1 (hw.2.mp (by omega))
  by_cases h2 : q+s-(L D (i+1) Z).card = 2
  · exact hbad 2 (by decide) (by decide) (by omega) (by omega)
  · exact hbad 3 (by decide) (by decide) (by omega) (by omega)

end LW


namespace LW
open scoped Classical

lemma early_prefix {V : Type} [Fintype V] {D : V → V → Prop}
    {wit : Finset V → ℕ → Option (Finset V)} {q s : ℕ} {Z : Finset V}
    (hv : Valid D q (q + s) (8 * s) wit)
    (hd : ∀ x, q + s ≤ (row D x).card)
    (hp : ∀ d, 1 ≤ d → d ≤ 3 → ∀ S : Finset V, S.card ≤ q * d → S.Nonempty →
      ∃ x ∈ S, (S.filter (D x)).card < d)
    (hq : 10 ^ 9 ≤ q) (hs : 2 ≤ s) (hsq : 20000 * s ≤ q)
    (hz : Z.card = q + s - 1)
    (hsize : ∀ j ∈ Finset.Icc 1 (q / 20 + 1), (L D j Z).card ≤ q + s + 8 * s)
    (hsamp : ∀ i k : ℕ, k ≤ (X D (i + 2) Z).card →
      (L D (i + 2) Z).card + 10 ≤ q + s + k →
      (J D i Z).card ≤ (q / 20 + 1) * (q + s + 8 * s) →
      (L D (i + 1) Z).card ≤ q + s + 8 * s → k ≤ 8 * s + 10 →
      (L D i Z).card ≤ q + s + 8 * s → False) :
    (∀ j ∈ Finset.Icc 1 (q / 20),
      (X D j Z).card + (q + s) ≤ (L D j Z).card + 9 ∧
      q + s ≤ (G D j Z).card + 9 ∧
      (∀ x ∈ G D j Z, row D x ⊆ G D j Z ∪ L D (j + 1) Z) ∧
      q + s - 1 ≤ (L D (j + 1) Z).card) ∧
    (∀ j ∈ Finset.Icc 1 (q / 20 + 1),
      u D (q + s) wit j Z =
        ∑ k ∈ Finset.Icc 2 j, max (0 : ℤ) (((L D k Z).card : ℤ) - ((q + s : ℕ) : ℤ))) := by
  have hw (i : ℕ) (hi : i ≤ q / 20 + 1) : (L D i Z).card ≤ q + s + 8 * s := by
    cases i with
    | zero => simp
    | succ i => exact hsize _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩)
  have hj (i : ℕ) (hi : i ≤ q / 20 + 1) : (J D i Z).card ≤ i * (q + s + 8 * s) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [cardJL, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (hw _ hi)
  have hx (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ q / 20) :
      (X D j Z).card + (q + s) ≤ (L D j Z).card + 9 := by
    match j, hj1, hjt with
    | 0, hzero, _ => omega
    | 1, _, _ =>
      rw [X_one, L_one, Finset.card_empty, hz]
      omega
    | i + 2, _, hit =>
      by_contra h
      have hbound := hw (i + 2) (by omega)
      let k := (L D (i + 2) Z).card + 10 - (q + s)
      have hi : i ≤ q / 20 + 1 := by omega
      apply hsamp i k
      · dsimp [k]
        omega
      · dsimp [k]
        omega
      · exact (hj i hi).trans (Nat.mul_le_mul_right _ hi)
      · exact hw _ (by omega)
      · dsimp [k]
        omega
      · exact hw _ hi
  have hg (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ q / 20) :
      q + s ≤ (G D j Z).card + 9 := by
    have h := hx j hj1 hjt
    rw [G, Finset.card_sdiff_of_subset subX]
    omega
  have hnext (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ q / 20) :
      q + s - 1 ≤ (L D (j + 1) Z).card ∧
      ((L D (j + 1) Z).card = q + s - 1 ↔ (wit Z (j + 1)).isSome = true) := by
    have hlow := hg j hj1 hjt
    have hn : (G D j Z).Nonempty := Finset.card_pos.mp (by omega)
    have hhigh : (G D j Z).card ≤ q + s + 8 * s :=
      (Finset.card_le_card subG).trans (hw j (by omega))
    exact witness hj1 hv hd hp hn hhigh (by omega) (by omega)
  constructor
  · intro j hjm
    obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hjm
    exact ⟨hx j hj1 hjt, hg j hj1 hjt, closedG, (hnext j hj1 hjt).1⟩
  · refine surplus_sum (fun j => u D (q + s) wit j Z)
      (fun k => max (0 : ℤ) (((L D k Z).card : ℤ) - ((q + s : ℕ) : ℤ)))
      (q / 20) (u_one D (q + s) wit Z) ?_
    intro i hi hit
    obtain ⟨hlo, hiff⟩ := hnext i hi hit
    change u D (q + s) wit (i + 1) Z = u D (q + s) wit i Z +
      max (0 : ℤ) (((L D (i + 1) Z).card : ℤ) - ((q + s : ℕ) : ℤ))
    rw [stepU D (q + s) wit Z i hi]
    by_cases h : (wit Z (i + 1)).isSome = true
    · have he := hiff.mpr h
      have hle : ((L D (i + 1) Z).card : ℤ) - ((q + s : ℕ) : ℤ) ≤ 0 := by omega
      rw [if_pos h, max_eq_left hle]
      omega
    · have he := mt hiff.mp h
      have hge : (0 : ℤ) ≤ ((L D (i + 1) Z).card : ℤ) - ((q + s : ℕ) : ℤ) := by omega
      rw [if_neg h, max_eq_right hge]
      omega

end LW

namespace LW
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {Z : Finset V}
  {q s : ℕ}

theorem sample_barrier (hd : ∀ x, q + s ≤ (row D x).card)
    (hp : ∀ d, 1 ≤ d → d ≤ 3 → ∀ S : Finset V, S.card ≤ q*d → S.Nonempty →
      ∃ x ∈ S, (S.filter (D x)).card < d)
    (hw : ∀ w : V → ℕ, (∃ x, 0 < w x) →
      (∀ x, 0 < w x → q+1 ≤ ∑ y ∈ Finset.univ.filter (D x), w y) →
      q * (q+1) + 1 ≤ ∑ y, w y)
    (hs : 2 ≤ s) (hz : 1 ≤ Z.card)
    (i b k : ℕ) (hb : 2 ≤ b) (hk : k ≤ (X D (i+2) Z).card)
    (hl : (L D (i+2) Z).card + (b+2) ≤ q+s+k)
    (hc : (L D (i+1) Z).card ≤ 3*q)
    (hcost : b * (J D i Z).card + 2 * (q+1) * (L D (i+1) Z).card +
      3 * (q+1) * b * k + 2 * b * b * (L D i Z).card +
      2 * (q+1) * b ≤ b * (q * (q+1))) : False := by
  obtain ⟨Y,hY,hkY,hy⟩ := selectY hk
  have hYL : Y ⊆ L D (i+2) Z := hY.trans subX
  let F := J D i Z
  let C := L D (i+1) Z
  have hFC : F ∪ C = J D (i+1) Z := unionJL _ _ _
  have hne : (F ∪ C).Nonempty := by
    rw [hFC]
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hz
    exact ⟨x,monoJ (D := D) (Z := Z) (show 1 ≤ i+1 by omega) (by simpa using hx)⟩
  have hp' (S : Finset V) (hS : S ⊆ C) (hn : S.Nonempty) :
      ∃ x ∈ S, (S.filter (D x)).card ≤ 2 := by
    have hle := (Finset.card_le_card hS).trans hc
    obtain ⟨x,hx,hh⟩ := hp 3 (by decide) (by decide) S (by omega) hn
    exact ⟨x,hx,by omega⟩
  have hf (x : V) (hx : x ∈ F) :
      q+1 ≤ ((F ∪ C).filter (D x)).card := by
    refine le_trans (show q+1 ≤ (row D x).card by have := hd x; omega)
      (Finset.card_le_card ?_)
    intro y hy'
    have hxy := (Finset.mem_filter.mp hy').2
    exact Finset.mem_filter.mpr ⟨by rw [hFC]; exact nextJ hx hxy,hxy⟩
  have hz' (x : V) (hx : x ∈ F) (ho : x ∉ L D i Z) :
      q+1 ≤ (F.filter (D x)).card := by
    have hi : 0 < i := by
      by_contra h
      have he : i = 0 := by omega
      simp [F,he] at hx
    have hprev : x ∈ J D (i-1) Z :=
      Classical.byContradiction fun h => ho (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    refine le_trans (show q+1 ≤ (row D x).card by have := hd x; omega)
      (Finset.card_le_card ?_)
    intro y hy'
    have hxy := (Finset.mem_filter.mp hy').2
    have hmem := nextJ hprev hxy
    rw [Nat.sub_add_cancel hi] at hmem
    exact Finset.mem_filter.mpr ⟨hmem,hxy⟩
  have hC (x : V) (hx : x ∈ C) :
      b+2 ≤ ((F ∪ C ∪ Y).filter (D x)).card := by
    let S := (F ∪ C ∪ Y).filter (D x)
    let R := L D (i+2) Z \ Y
    have hsR : row D x ⊆ S ∪ R := by
      intro y hy'
      have hxy := (Finset.mem_filter.mp hy').2
      by_cases hmem : y ∈ F ∪ C ∪ Y
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem,hxy⟩)
      · have hyL := nextJ (memJL hx) hxy
        rw [← unionJL D Z (i+1),← hFC] at hyL
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_union.mp hyL).resolve_left (fun h => hmem (Finset.mem_union_left _ h)),
            fun h => hmem (Finset.mem_union_right _ h)⟩)
    have hle := (hd x).trans ((Finset.card_le_card hsR).trans (Finset.card_union_le _ _))
    have hR : R.card = (L D (i+2) Z).card - k := by
      unfold R
      rw [Finset.card_sdiff_of_subset hYL,hkY]
    have hk' := Finset.card_le_card hYL
    change b + 2 ≤ S.card
    omega
  have hy' : ∀ x ∈ Y, ∃ y ∈ F ∪ C ∪ Y, D x y := by
    rw [hFC]
    rw [show i+2-1 = i+1 by omega] at hy
    exact hy
  obtain ⟨w,hp0,hdeg,ht⟩ := sample D (q+1) b F C Y (L D i Z) (by omega)
    hb hne hp' hf hz' hC hy'
  rw [hkY] at ht
  have hlu := ht.trans hcost
  exact (Nat.not_lt_of_ge hlu) (Nat.mul_lt_mul_of_pos_left (hw w hp0 hdeg) (by omega))

end LW



namespace LW
open scoped Classical

theorem seed_surplus {V : Type} [Fintype V] {D : V → V → Prop}
    {wit : Finset V → ℕ → Option (Finset V)} {q s : ℕ}
    (hv : Valid D q (q + s) (8 * s) wit)
    (hd : ∀ x, q + s ≤ (row D x).card)
    (hp : ∀ d, 1 ≤ d → d ≤ 3 → ∀ S : Finset V, S.card ≤ q * d → S.Nonempty →
      ∃ x ∈ S, (S.filter (D x)).card < d)
    (hw : ∀ w : V → ℕ, (∃ x, 0 < w x) →
      (∀ x, 0 < w x → q+1 ≤ ∑ y ∈ Finset.univ.filter (D x), w y) →
      q * (q+1) + 1 ≤ ∑ y, w y)
    (hq : 10 ^ 9 ≤ q) (hs : 2 ≤ s) (hsq : 20000 * s ≤ q) :
    ∀ Z : Finset V, 1 ≤ Z.card → Z.card ≤ q+s →
      ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ q - 50 * (Nat.sqrt (q-1) + 1 + s) + 1 →
        0 ≤ u D (q+s) wit i Z ∧
        min ((8*s : ℕ) : ℤ) (u D (q+s) wit i Z) ≤ u D (q+s) wit j Z := by
  let b := Nat.sqrt (q-1) + 1
  let T := q - 50 * (b+s)
  have hb' : 2 ≤ b ∧ q ≤ b^2 ∧ 20000 * b ≤ q := sqrt_bounds q hq
  obtain ⟨hb, hqb, hbq⟩ := hb'
  intro Z hz hZ
  refine surplus_induct (fun i => u D (q+s) wit i Z) (8*s) T
    (u_one D (q+s) wit Z) ?_
  intro j hj hjt hprev
  apply le_of_not_gt
  intro hbad
  obtain ⟨hlt, hn, hreach, ha, hc, hz'⟩ :=
    fall_sizes (D := D) (wit := wit) (Z := Z) (T := T) (r := q+s) (H := 8*s)
      hZ hj hjt hprev hbad
  have heq : j-1+1 = j := by omega
  have hall : (X D (j-1) Z).card = (L D (j-1) Z).card :=
    no_core (Z := Z) (i := j-1) hs hsq (by omega) hv hd hp
      (by rw [heq]; exact hlt) (by rw [heq]; exact hn) (by rw [heq]; exact ha)
  have hj3 : 3 ≤ j := by
    by_contra h
    have he : j - 1 = 1 := by omega
    rw [he, X_one, L_one, Finset.card_empty] at hall
    omega
  have barrier (i k : ℕ) (hi : i ≤ j)
      (hk : k ≤ (X D (i+2) Z).card)
      (hl : (L D (i+2) Z).card + (b+2) ≤ q+s+k)
      (hc' : (L D (i+1) Z).card ≤ 3*q)
      (hky : k ≤ 8*(b+s))
      (hz₀ : (L D i Z).card ≤ 4*q) : False := by
    have hF : (J D i Z).card ≤ (T+1)*(q+s)+8*s :=
      (Finset.card_le_card (monoJ (D := D) (Z := Z) hi)).trans hreach
    exact sample_barrier hd hp hw hs hz i b k hb hk hl hc'
      (surplus_budget q s b (J D i Z).card (L D (i+1) Z).card k (L D i Z).card
        hs hsq hqb hbq hF hc' hky hz₀)
  by_cases hgap : b+2 ≤ q+s-(L D j Z).card
  · refine barrier (j-2) 0 (by omega) (Nat.zero_le _) ?_ ?_ (Nat.zero_le _) ?_
    · rw [show j-2+2 = j by omega]
      omega
    · rw [show j-2+1 = j-1 by omega]
      omega
    · omega
  · let k := (L D (j-1) Z).card + (b+2) - (q+s)
    refine barrier (j-3) k (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [show j-3+2 = j-1 by omega, hall]
      unfold k
      omega
    · rw [show j-3+2 = j-1 by omega]
      unfold k
      omega
    · rw [show j-3+1 = j-2 by omega]
      omega
    · unfold k
      omega
    · omega

end LW

set_option maxHeartbeats 1400000 in

theorem Conjectures.CaccettaHaggkvist.LinearWedgeSeedExpansionAndReturns : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop) (q s : ℕ),
    10 ^ 9 ≤ q → 2 ≤ s → 20000 * s ≤ q →
    let r := q + s
    let b := Nat.sqrt (q - 1) + 1
    let m := b + s
    let H := 8 * s
    let K := 50 * m
    let T := q - K
    let row (x : V) := Finset.univ.filter (D x)
    let walk (t : ℕ) (x y : V) : Prop :=
      ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧ ∀ i < t, D (f i) (f (i + 1))
    let cycle (len : ℕ) : Prop :=
      ∃ f : Fin len → V, Function.Injective f ∧
        ∀ i, D (f i) (f ⟨(i.val + 1) % len, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let J (i : ℕ) (Z : Finset V) :=
      Finset.univ.filter (fun v => ∃ t < i, ∃ z ∈ Z, walk t z v)
    let L (i : ℕ) (Z : Finset V) := J i Z \ J (i - 1) Z
    let extOut (S : Finset V) :=
      Finset.univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, D x y)
    let strong (S : Finset V) : Prop :=
      ∀ x ∈ S, ∀ y ∈ S, x = y ∨ ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧
        (∀ i ≤ t, f i ∈ S) ∧ ∀ i < t, D (f i) (f (i + 1))
    let Family : Finset (Finset V) :=
      Finset.univ.filter (fun F : Finset V =>
        strong F ∧ q + 1 ≤ F.card ∧ F.card ≤ r + H ∧ (extOut F).card = r - 1)
    (∀ x, ¬ D x x) → (∀ x, r ≤ (row x).card) →
    (∀ len, 2 ≤ len → len ≤ q → ¬ cycle len) →
    ∀ wit : Finset V → ℕ → Option (Finset V),
      let validWit : Prop :=
        (∀ (Z : Finset V) (j : ℕ) (F : Finset V), 2 ≤ j → wit Z j = some F →
          F ∈ Family ∧ F ⊆ L (j - 1) Z ∧ extOut F = L j Z) ∧
        (∀ (Z : Finset V) (j : ℕ), 2 ≤ j →
          (∃ F ∈ Family, F ⊆ L (j - 1) Z ∧ extOut F = L j Z) → (wit Z j).isSome = true)
      let A (i : ℕ) (Z : Finset V) :=
        ((Finset.Icc 2 i).filter (fun j => (wit Z j).isSome = true)).card
      let u (i : ℕ) (Z : Finset V) : ℤ :=
        ((J i Z).card : ℤ) + (A i Z : ℤ) - (((i - 1) * r + Z.card : ℕ) : ℤ)
      let SeedSurplus : Prop :=
        ∀ (Z : Finset V), 1 ≤ Z.card → Z.card ≤ r →
          ∀ (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ T + 1 →
            0 ≤ u i Z ∧ min (H : ℤ) (u i Z) ≤ u j Z
      let EarlyPrefix : Prop :=
        ∀ (Z : Finset V), Z.card = r - 1 →
          (∀ j ∈ Finset.Icc 1 (q / 20 + 1), (L j Z).card ≤ r + H) →
          let X (j : ℕ) :=
            (L j Z).filter (fun v => ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V,
              f 0 = v ∧ f t ∈ J (j - 1) Z ∧
              (∀ idx ≤ t, f idx ∈ J j Z) ∧ ∀ idx < t, D (f idx) (f (idx + 1)))
          let G (j : ℕ) := L j Z \ X j
          (∀ j ∈ Finset.Icc 1 (q / 20),
            (X j).card + r ≤ (L j Z).card + 9 ∧
            r ≤ (G j).card + 9 ∧
            (∀ x ∈ G j, row x ⊆ G j ∪ L (j + 1) Z) ∧
            r - 1 ≤ (L (j + 1) Z).card) ∧
          (∀ j ∈ Finset.Icc 1 (q / 20 + 1),
            u j Z = (∑ k ∈ Finset.Icc 2 j, max (0 : ℤ) (((L k Z).card : ℤ) - (r : ℤ))))
      validWit → SeedSurplus ∧ EarlyPrefix) := by
  classical
  intro V _ _ D q s hq hs hsq r b m H K T row walk cycle J L extOut strong Family
    hl hd hn wit validWit A u SeedSurplus EarlyPrefix hv
  have hf := LW.free D hl (q := q) hn
  have hq1 : 1 ≤ q := by omega
  have hp (d : ℕ) (h1 : 1 ≤ d) (h3 : d ≤ 3) (S : Finset V)
      (hS : S.card ≤ q*d) (hnS : S.Nonempty) :
      ∃ x ∈ S, (S.filter (D x)).card < d :=
    LW.peel D hl hq1 h1 (by omega) hf S hS hnS
  have hw := LW.weight D hl (e := q+1) hq1 (by omega) le_rfl hf
  have hext : extOut = LW.extOut D := by
    funext S
    apply Finset.ext
    intro y
    simp only [extOut,LW.extOut,Finset.mem_filter] <;> rfl
  have hFam : Family = LW.Family D q (q+s) (8*s) := by
    apply Finset.ext
    intro S
    unfold Family LW.Family
    constructor
    · intro hs0
      obtain ⟨_,hconn,hlow,hhigh,hout⟩ := Finset.mem_filter.mp hs0
      rw [hext] at hout
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hconn,hlow,hhigh,hout⟩
    · intro hs0
      obtain ⟨_,hconn,hlow,hhigh,hout⟩ := Finset.mem_filter.mp hs0
      rw [← hext] at hout
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hconn,hlow,hhigh,hout⟩
  have hv' : LW.Valid D q (q+s) (8*s) wit := by
    unfold validWit at hv
    rw [hFam,hext] at hv
    exact hv
  have hd' : ∀ x, q+s ≤ (LW.row D x).card := hd
  refine ⟨LW.seed_surplus hv' hd' hp hw hq hs hsq, ?_⟩
  intro Z hz hsz
  refine LW.early_prefix (Z := Z) hv' hd' hp hq hs hsq hz hsz ?_
  intro i k hk hwid hF hC hk' hZ
  have hpos : 1 ≤ Z.card := by change Z.card = q+s-1 at hz; omega
  exact LW.sample_barrier hd' hp hw hs hpos i 8 k (by decide) hk hwid (by omega)
    (LW.prefix_budget q s _ _ _ _ hq hsq hF hC hk' hZ)
