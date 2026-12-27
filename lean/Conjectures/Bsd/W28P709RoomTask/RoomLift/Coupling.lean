import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_37_EnergyWave

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09, staircase inequality, coupling, capacity grid and cells. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

/- C09/Volume/Pair -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


namespace Coupling

open Finset Filter
open scoped Topology

/-- Pairing of prefixes along a reverse diagonal. -/
def pair (d : ℕ) (a b : ℕ → ℝ) := ∑ i ∈ range d, a i * b (d-1-i)

section

variable (d : ℕ) (a b c : ℕ → ℝ)

lemma pair_comm : pair d a b = pair d b a := by
  unfold pair
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show d-1-(d-1-i) = i by omega, mul_comm]

@[simp] lemma pair_zero_left : pair d 0 a = 0 := by simp [pair]

@[simp] lemma pair_zero_right : pair d a 0 = 0 := by rw [pair_comm, pair_zero_left]

@[simp] lemma pair_add_left : pair d (a+b) c = pair d a c + pair d b c := by
  simp [pair, add_mul, sum_add_distrib]

@[simp] lemma pair_sub_left : pair d (a-b) c = pair d a c - pair d b c := by
  simp [pair, sub_mul, sum_sub_distrib]

@[simp] lemma pair_sub_right : pair d a (b-c) = pair d a b - pair d a c := by
  simp [pair, mul_sub, sum_sub_distrib]

@[simp] lemma pair_smul_left (s : ℝ) : pair d (s • a) b = s * pair d a b := by
  simp [pair, mul_assoc, mul_sum]

@[simp] lemma pair_smul_right (s : ℝ) : pair d a (s • b) = s * pair d a b := by
  rw [pair_comm, pair_smul_left, pair_comm]

@[simp] lemma pair_zero : pair 0 a b = 0 := by simp [pair]

lemma pair_succ_left :
    pair (d+1) a b = pair d (fun i => a (i+1)) b + a 0 * b d := by
  unfold pair
  rw [sum_range_succ' _ d]
  rw [Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show d-(i+1) = d-1-i by omega]

lemma pair_const_left (s : ℝ) :
    pair d (fun _ => s) a = ∑ i ∈ range d, s * a i := by
  rw [pair_comm]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable {a b c d}

lemma pair_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ pair d a b :=
  sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

lemma pair_mono_left (h : a ≤ b) (hc : 0 ≤ c) : pair d a c ≤ pair d b c :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (h _) (hc _)

lemma pair_mono_right (ha : 0 ≤ a) (h : b ≤ c) : pair d a b ≤ pair d a c :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (ha _)

lemma pair_tendsto {α : Type*} {l : Filter α} {x y : α → ℕ → ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => pair d (x i) (y i)) l (𝓝 (pair d a b)) :=
  tendsto_finsetSum _ fun _ _ => (tendsto_pi_nhds.mp hx _).mul (tendsto_pi_nhds.mp hy _)

/-- Weighting the two directions of a coupling recursion.
`a,b` are ranks, `x,y` early losses. -/
lemma pair_bound {x y : ℕ → ℝ} {n m phi : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ n • x) (hy : b ≤ m • y) (h : pair d x y ≤ phi)
    (hl : ((n-1)+m-1) * pair d (a-x) b ≤
      (n-1)*m*(phi - pair d x y))
    (hr : ((m-1)+n-1) * pair d (b-y) a ≤
      (m-1)*n*(phi - pair d y x)) :
    (n+m-1) * pair d a b ≤ n*m*phi := by
  by_cases hpos : 0 < n+m-2
  · have hcross : 0 ≤ pair d (n • x - a) (m • y - b) :=
      pair_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    have hn' : 0 ≤ n := zero_le_one.trans hn
    have hm' : 0 ≤ m := zero_le_one.trans hm
    rw [pair_comm, pair_comm d y x] at hr
    simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right] at hcross hl hr
    apply le_of_mul_le_mul_left _ hpos
    linear_combination n * hl + m * hr + (n+m-2) * hcross
  · have hn' : n = 1 := by linarith
    have hm' : m = 1 := by linarith
    subst n; subst m
    rw [one_smul] at hx hy
    simpa using ((pair_mono_left (d := d) hx hb).trans (pair_mono_right (ha.trans hx) hy)).trans h

end

/-! ## Staircase rectangle inequality -/

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L : Type*} [ValLat L]

lemma gap_chain (x : L) {a b : L} (h : a ≤ b) :
    gap x a = gap x b + gap (x ⊓ b) a := by
  rw [gap_eq, gap_eq, gap_eq, inf_assoc, inf_eq_right.mpr h]; ring

lemma gap_chain_le (x : L) {a b : L} {y : L} (h : a ≤ b) (hy : y ≤ x) (hb : y ≤ b) :
    gap x b + gap y a ≤ gap x a := by
  rw [gap_chain x h]
  exact add_le_add le_rfl (gap_mono_left (le_inf hy hb) _)

/-- Projecting mod `b` (containing the part in `a`) and continuing on `y`. -/
lemma gap_project {x a b y : L} (h : x ⊓ a ≤ b) (hy : y ≤ x) (hb : y ≤ b) :
    gap x b + gap y a ≤ gap x a := by
  calc
    _ ≤ gap x b + gap y (x ⊓ a) :=
      (add_le_add le_rfl (gap_anti_right _ inf_le_right))
    _ ≤ gap x (x ⊓ a) := gap_chain_le x h hy hb
    _ = _ := gap_inf _ _

/-- Total joint image rank dominates the reverse pairing of image ranks.
No monotonicity required of input families.
-/
lemma staircase
    (A B : L) (l r : L → L)
    (hjoin : ∀ ⦃X S⦄, X ≤ A → S ≤ A → l (X ⊔ S) = l X ⊔ l S)
    (hrect : ∀ ⦃X Y S T⦄, X ≤ A → Y ≤ B → S ≤ A → T ≤ B →
      gap (l X ⊓ r Y) (l S ⊔ r T) = gap X S * gap Y T)
    (d : ℕ)
    (X Y W : ℕ → L)
    (hx : ∀ i, X i ≤ A) (hy : ∀ i, Y i ≤ B)
    (hw : ∀ i j, l (X i) ⊓ r (Y j) ≤ W (i+j))
    (S T : L) (hs : S ≤ A) (ht : T ≤ B) :
    pair d (fun i => gap (X i) S) (fun i => gap (Y i) T) ≤
      ∑ i ∈ range d, gap (W i) (l S ⊔ r T) := by
  induction d generalizing X W S with
  | zero => simp
  | succ d ih =>
    let S' := X 0 ⊔ S
    let b := fun i => gap (Y i) T
    let c := gap (X 0) S
    let Z := l S ⊔ r T
    let Z' := l S' ⊔ r T
    have hz : Z' = l (X 0) ⊔ Z := by unfold Z' Z S'; rw [hjoin (hx _) hs, sup_assoc]
    have point (i : ℕ) : gap (W i) Z' + c * b i ≤ gap (W i) Z := by
      unfold c b
      rw [← hrect (hx _) (hy _) hs ht]
      refine gap_chain_le _ (hz.symm ▸ le_sup_right) ?_ ?_
      · simpa using hw 0 i
      · rw [hz]; exact inf_le_left.trans le_sup_left
    let a := fun i => gap (X (i+1)) S'
    have low : pair d a b ≤ ∑ i ∈ range (d+1), gap (W i) Z' := by
      rw [sum_range_succ']
      refine le_trans ?_ (le_add_of_nonneg_right (gap_nonneg _ _))
      exact ih (fun i => X (i+1)) (fun i => W (i+1)) (fun i => hx _)
        (fun i j => by simpa [Nat.add_right_comm] using hw (i+1) j)
        S' (sup_le (hx _) hs)
    rw [pair_succ_left]
    calc
      _ ≤ pair d (a + fun _ => c) b + c * b d := by
        refine add_le_add (pair_mono_left (fun i => ?_) (fun _ => gap_nonneg _ _)) le_rfl
        have z := gap_triangle (X (i+1)) (X 0 ⊔ S) S
        rw [gap_sup] at z
        exact z
      _ = pair d a b + ∑ i ∈ range (d+1), c * b i := by
        rw [pair_add_left, pair_const_left, sum_range_succ, add_assoc]
      _ ≤ _ := by
        refine (add_le_add low le_rfl).trans ?_
        rw [← sum_add_distrib]
        exact sum_le_sum fun i _ => point i

end Coupling
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Couple -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


namespace Coupling

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Finset Filter
open scoped Topology

/-- A block with a slot, together with cylinder extension to a product. -/
structure Flank (L : Type*) [ValLat L] where
  host : L
  cyl : L → L
  join : ∀ ⦃X Y⦄, X ≤ host → Y ≤ host → cyl (X ⊔ Y) = cyl X ⊔ cyl Y
  good : L → Prop
  on : ∀ ⦃X⦄, good X → X ≤ host
  nonneg : ∀ X : L, 0 ≤ len X
  Index : Type
  early : Filter Index
  neBot : early.NeBot
  slot : Index → L
  slot_on : ∀ v, slot v ≤ host
  good_slot : ∀ ⦃X⦄, good X → ∀ v, good (X ⊓ slot v)
  loss : L → ℝ
  tends : ∀ ⦃X⦄, good X → Tendsto (fun v => gap X (slot v)) early (𝓝 (loss X))
  sup_loss : ∀ ⦃X⦄, good X → ∀ v, gap X (slot v) ≤ loss X

instance flankNeBot {L : Type*} [ValLat L] (A : Flank L) : A.early.NeBot := A.neBot

variable {L : Type*} [ValLat L]

namespace Flank

variable (A B : Flank L)

lemma mono {X Y : L} (h : X ≤ Y) (hy : Y ≤ A.host) : A.cyl X ≤ A.cyl Y :=
  (le_sup_left (b := A.cyl Y)).trans (by rw [← A.join (h.trans hy) hy, sup_eq_right.mpr h])

lemma loss_nonneg {X : L} (h : A.good X) : 0 ≤ A.loss X :=
  ge_of_tendsto' (A.tends h) (fun _ => gap_nonneg _ _)

lemma loss_mono {X Y : L} (hx : A.good X) (hy : A.good Y) (h : X ≤ Y) :
    A.loss X ≤ A.loss Y :=
  le_of_tendsto_of_tendsto' (A.tends hx) (A.tends hy) (fun _ => gap_mono_left h _)

/-- Recursive budget: slots, successively placed sufficiently early,
will exhaust the family. -/
def Budget : ℕ → (ℕ → L) → Prop
  | 0, X => ∀ i, len (X i) = 0
  | n+1, X => ∀ᶠ v in A.early, Budget n (fun i => X i ⊓ A.slot v)

lemma budget_loss (n : ℕ) (X : ℕ → L) (hx : ∀ i, A.good (X i)) (hb : A.Budget n X)
    (i : ℕ) : len (X i) ≤ n * A.loss (X i) := by
  induction n generalizing X with
  | zero =>
    rw [Budget] at hb
    simp [hb i]
  | succ n ih =>
    rw [Budget] at hb
    obtain ⟨v,hv⟩ := hb.exists
    have hg := A.good_slot (hx i) v
    have step := (ih _ (fun j => A.good_slot (hx j) v) hv).trans
      (mul_le_mul_of_nonneg_left (A.loss_mono hg (hx i) inf_le_left) (Nat.cast_nonneg n))
    have loss := A.sup_loss (hx i) v
    rw [gap_eq] at loss
    rw [Nat.cast_succ]
    linarith only [loss, step]

end Flank

/-- Descending refinements on one side, with incidence implications to
right slots that are nearly maximizing image for any prescribed test family. -/
def Refinable (A B : Flank L) (D : L) : Prop :=
  ∀ d : ℕ, ∀ Y : ℕ → L, (∀ i, B.good (Y i)) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ v in A.early, ∃ n, ∃ f : ℕ → L,
      f 0 = A.host ∧ f n = A.slot v ∧
      ∀ j < n, f (j+1) ≤ f j ∧
        ∃ T ≤ B.host, D ⊓ A.cyl (f j) ≤ A.cyl (f (j+1)) ⊔ B.cyl T ∧
          (∀ i < d, B.loss (Y i) - ε ≤ gap (Y i) T)

structure Coupled (A B : Flank L) (D : L) : Prop where
  rect : ∀ ⦃X Y S T⦄, X ≤ A.host → Y ≤ B.host → S ≤ A.host → T ≤ B.host →
      gap (A.cyl X ⊓ B.cyl Y) (A.cyl S ⊔ B.cyl T) = gap X S * gap Y T
  left : Refinable A B D
  right : Refinable B A D

namespace Coupled
variable {A B : Flank L} {D : L}

lemma flip (h : Coupled A B D) : Coupled B A D where
  rect := by
    intro X Y S T hx hy hs ht
    rw [inf_comm, sup_comm, h.rect hy hx ht hs, mul_comm]
  left := h.right
  right := h.left

/-- Total rank violating incidence. -/
def phi (d : ℕ) (D : L) (W : ℕ → L) := ∑ i ∈ range d, gap (W i) D

lemma phi_nonneg (d : ℕ) (D : L) (W : ℕ → L) : 0 ≤ phi d D W :=
  sum_nonneg fun _ _ => gap_nonneg _ _

private lemma contain_inf
    {X Y W : ℕ → L} (hx : ∀ i, X i ≤ A.host)
    (hw : ∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j))
    {T : L} (ht : T ≤ A.host) (i j : ℕ) :
    A.cyl (X i ⊓ T) ⊓ B.cyl (Y j) ≤ W (i+j) ⊓ A.cyl T :=
  le_inf ((inf_le_inf (A.mono inf_le_left (hx i)) le_rfl).trans (hw _ _))
    (inf_le_left.trans (A.mono inf_le_right ht))

private lemma chain (h : Coupled A B D)
    (d : ℕ) (X Y W : ℕ → L)
    (hx : ∀ i, X i ≤ A.host) (hy : ∀ i, Y i ≤ B.host)
    (hw : ∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j))
    (r : ℕ → ℝ) (n : ℕ) (f : ℕ → L) (h0 : f 0 = A.host)
    (hf : ∀ j < n, f (j+1) ≤ f j ∧
        ∃ T ≤ B.host, D ⊓ A.cyl (f j) ≤ A.cyl (f (j+1)) ⊔ B.cyl T ∧
          (∀ i < d, r i ≤ gap (Y i) T)) :
    f n ≤ A.host ∧
    pair d (fun i => gap (X i) (f n)) r +
      phi d D (fun i => W i ⊓ A.cyl (f n)) ≤ phi d D W := by
  induction n with
  | zero =>
    rw [h0]
    have z : (fun i => gap (X i) A.host) = 0 := funext fun i => gap_of_le (hx i)
    rw [z, pair_zero_left, zero_add]
    exact ⟨le_rfl, sum_le_sum (fun _ _ => gap_mono_left inf_le_left _)⟩
  | succ n ih =>
    obtain ⟨hon, prev⟩ := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    obtain ⟨hstep, T, ht, hrect, hr⟩ := hf n (Nat.lt_succ_self _)
    have hon' := hstep.trans hon
    refine ⟨hon', ?_⟩
    have decomp : (fun i => gap (X i) (f (n+1))) =
        (fun i => gap (X i) (f n)) + (fun i => gap (X i ⊓ f n) (f (n+1))) :=
      funext fun i => gap_chain (X i) hstep
    rw [decomp, pair_add_left, add_assoc]
    refine le_trans (add_le_add le_rfl ?_) prev
    let a := fun i => gap (X i ⊓ f n) (f (n+1))
    have bound : pair d a r ≤ pair d a (fun i => gap (Y i) T) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr _ ?_) (gap_nonneg _ _)
      rw [mem_range] at hi
      omega
    have stair := staircase _ _ _ _ A.join h.rect d
      (fun i => X i ⊓ f n) Y (fun i => W i ⊓ A.cyl (f n))
      (fun i => inf_le_left.trans (hx i)) hy (contain_inf hx hw hon) (f (n+1)) T hon' ht
    refine (add_le_add (bound.trans stair) le_rfl).trans ?_
    unfold phi
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => gap_project ?_ (inf_le_inf le_rfl (A.mono hstep hon))
      (inf_le_right.trans le_sup_left)
    exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans hrect

/-- Main recursion assertion. -/
private def Claim (L : Type*) [ValLat L] (d n m : ℕ) : Prop :=
  ∀ {A B : Flank L} {D : L}, Coupled A B D →
    ∀ X Y W : ℕ → L,
    (∀ i, A.good (X i)) → (∀ i, B.good (Y i)) →
    (∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j)) →
    A.Budget n X → B.Budget m Y →
    ((n:ℝ) + m - 1) * pair d (len ∘ X) (len ∘ Y) ≤ n*m*phi d D W

private lemma recurse (h : Coupled A B D) (d n m : ℕ) (ih : Claim L d n m)
    (X Y W : ℕ → L)
    (hx : ∀ i, A.good (X i)) (hy : ∀ i, B.good (Y i))
    (hw : ∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j))
    (ha : A.Budget (n+1) X) (hb : B.Budget m Y) :
    let z := pair d (A.loss ∘ X) (B.loss ∘ Y)
    z ≤ phi d D W ∧
    ((n:ℝ) + m - 1) * pair d (len ∘ X - A.loss ∘ X) (len ∘ Y) ≤
      n*m*(phi d D W - z) := by
  have ax i := A.on (hx i)
  have ay i := B.on (hy i)
  let P (g : ℕ → ℝ) := ((n:ℝ) + m - 1) * pair d (len ∘ X - g) (len ∘ Y)
  let R (z : ℝ) := (n:ℝ)*m*(phi d D W - z)
  let s : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | pair d p.1 p.2 ≤ phi d D W ∧ P p.1 ≤ R (pair d p.1 p.2)}
  have closed : IsClosed s := by
    have cp : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => pair d p.1 p.2) :=
      continuous_iff_continuousAt.mpr fun _ =>
        pair_tendsto continuous_fst.continuousAt continuous_snd.continuousAt
    have cP : Continuous P :=
      continuous_iff_continuousAt.mpr fun _ =>
        tendsto_const_nhds.mul (pair_tendsto (tendsto_const_nhds.sub tendsto_id)
          tendsto_const_nhds)
    have cR : Continuous R := continuous_const.mul (continuous_const.sub continuous_id)
    exact (isClosed_le cp continuous_const).inter
      (isClosed_le (cP.comp continuous_fst) (cR.comp cp))
  let r (ε : ℝ) i := B.loss (Y i) - ε
  have rt : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 (B.loss ∘ Y)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [r, Function.comp_apply, id_eq, sub_zero] using (tendsto_const_nhds (x := B.loss (Y i))).sub
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  change (A.loss ∘ X, B.loss ∘ Y) ∈ s
  refine closed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds rt) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let g v i := gap (X i) (A.slot v)
  have gt : Tendsto g A.early (𝓝 (A.loss ∘ X)) :=
    tendsto_pi_nhds.mpr fun i => A.tends (hx i)
  refine closed.mem_of_tendsto (gt.prodMk_nhds tendsto_const_nhds) ?_
  rw [Flank.Budget] at ha
  filter_upwards [ha, h.left d Y hy ε hε] with v ba hv
  obtain ⟨n',f,h0,hend,hf⟩ := hv
  have z := (h.chain d X Y W ax ay hw (r ε) n' f h0 hf).2
  rw [hend] at z
  let X' i := X i ⊓ A.slot v
  let W' i := W i ⊓ A.cyl (A.slot v)
  have k := ih h X' Y W' (fun i => A.good_slot (hx i) v) hy
    (contain_inf ax hw (A.slot_on v)) ba hb
  have eg : len ∘ X' = len ∘ X - g v := by
    funext i
    change len (X i ⊓ A.slot v) = len (X i) - gap (X i) (A.slot v)
    rw [gap_eq, sub_sub_cancel]
  rw [eg] at k
  exact ⟨(le_add_of_nonneg_right (phi_nonneg d D W')).trans z,
    k.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr z) (by positivity))⟩

private lemma claim (d n m : ℕ) : Claim L d n m := by
  induction z : n + m using Nat.strong_induction_on generalizing n m with
  | ind k ih =>
    intro A B D h X Y W hx hy hw ha hb
    cases n with
    | zero =>
      rw [Flank.Budget] at ha
      have : len ∘ X = 0 := funext ha
      simp [this]
    | succ n =>
    cases m with
    | zero =>
      rw [Flank.Budget] at hb
      have : len ∘ Y = 0 := funext hb
      simp [this]
    | succ m =>
    have ih₁ : Claim L d n (m+1) := ih (n+(m+1)) (by omega) n (m+1) rfl
    have ih₂ : Claim L d m (n+1) := ih (m+(n+1)) (by omega) m (n+1) rfl
    obtain ⟨gain,hl⟩ := h.recurse d n (m+1) ih₁ X Y W hx hy hw ha hb
    have hw' (i j) : B.cyl (Y i) ⊓ A.cyl (X j) ≤ W (i+j) := by
      rw [inf_comm, Nat.add_comm]; exact hw _ _
    obtain ⟨-,hr⟩ := h.flip.recurse d m (n+1) ih₂ Y X W hy hx hw' hb ha
    refine pair_bound (by exact_mod_cast Nat.succ_pos n) (by exact_mod_cast Nat.succ_pos m)
      (fun _ => A.nonneg _) (fun _ => B.nonneg _)
      (A.budget_loss _ _ hx ha) (B.budget_loss _ _ hy hb)
      gain ?_ ?_
    · rw [show (↑(n+1):ℝ)-1 = ↑n by simp]
      exact hl
    · rw [show (↑(m+1):ℝ)-1 = ↑m by simp]
      exact hr

/-- If testing cuts `W` against the diagonal, the total loss is bounded
from below by a fraction of the reverse-paired ranks of two families.
It suffices that family rectangles lie inside the testing cuts indexed
by the sum. The budgets are *numbers* of generic slots exhausting the
two families; the fraction for positive budgets is `(n+m-1)/(n*m)`.
-/
lemma loss_bound (h : Coupled A B D) (d n m : ℕ)
    (X Y W : ℕ → L)
    (hx : ∀ i, A.good (X i)) (hy : ∀ i, B.good (Y i))
    (hw : ∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j))
    (ha : A.Budget n X) (hb : B.Budget m Y) :
    ((n:ℝ) + m - 1) * pair d (len ∘ X) (len ∘ Y) ≤ n*m*phi d D W :=
  claim d n m h X Y W hx hy hw ha hb

end Coupled
end Coupling
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/CapGrid -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


namespace Coupling

open MeasureTheory Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR Finset
open scoped Topology

/-- Secant slopes sandwich. We parameterize capacity by width, i.e.
negative of strike (`H t` below would be `Deg.H (-t)`). -/
structure Tangents (H p : ℝ → ℝ) : Prop where
  continuous : Continuous H
  lower {s t : ℝ} : s ≤ t → (t-s) * p s ≤ H t - H s
  upper {s t : ℝ} : s ≤ t → H t - H s ≤ (t-s) * p t

def grid (a b : ℝ) (d : ℕ) (p : ℝ → ℝ) : ℝ :=
  (b/d) * ∑ j ∈ range d, p (a + j * (b/d))

lemma Tangents.tendsto {H p : ℝ → ℝ} (hp : Tangents H p)
    {a : ℕ → ℝ} {s b : ℝ} (ha : Tendsto a atTop (𝓝 s)) (hb : 0 ≤ b) :
    Tendsto (fun d => grid (a d) b d p) atTop (𝓝 (H (s+b) - H s)) := by
  let h (d : ℕ) := b/d
  have left : ∀ᶠ d in atTop,
      H (a d + b - h d) - H (a d - h d) ≤ grid (a d) b d p := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hh : 0 ≤ h d := div_nonneg hb (Nat.cast_nonneg d)
    let f (j : ℕ) := a d + j * h d - h d
    have f₀ : f 0 = a d - h d := by simp [f]
    have fd : f d = a d + b - h d := by
      have : (d:ℝ) * h d = b := mul_div_cancel₀ _ (by positivity)
      unfold f; rw [this]
    rw [← fd, ← f₀]
    calc
      _ = ∑ j ∈ range d, (H (f (j+1)) - H (f j)) := (sum_range_sub (H ∘ f) d).symm
      _ ≤ _ := by
        rw [grid, mul_sum]
        refine sum_le_sum fun j _ => ?_
        have step : f (j+1) - f j = h d := by unfold f; push_cast; ring
        have h' := hp.upper (sub_nonneg.mp (step.symm ▸ hh) : f j ≤ f (j+1))
        rw [step] at h'
        refine h'.trans (le_of_eq ?_)
        rw [show f (j+1) = a d + j * h d by unfold f; push_cast; ring]
  have right : ∀ᶠ d in atTop, grid (a d) b d p ≤ H (a d + b) - H (a d) := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hh : 0 ≤ h d := div_nonneg hb (Nat.cast_nonneg d)
    let f (j : ℕ) := a d + j * h d
    have f₀ : f 0 = a d := by simp [f]
    have fd : f d = a d + b := by
      have : (d:ℝ) * h d = b := mul_div_cancel₀ _ (by positivity)
      unfold f; rw [this]
    calc
      _ ≤ ∑ j ∈ range d, (H (f (j+1)) - H (f j)) := by
        rw [grid, mul_sum]
        refine sum_le_sum fun j _ => ?_
        have step : f (j+1) - f j = h d := by unfold f; push_cast; ring
        have h' := hp.lower (sub_nonneg.mp (step.symm ▸ hh) : f j ≤ f (j+1))
        rw [step] at h'
        exact h'
      _ = H (f d) - H (f 0) := sum_range_sub (H ∘ f) d
      _ = _ := by rw [fd, f₀]
  have th : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ left right
  · simpa only [sub_zero, Function.comp_def] using
      (hp.continuous.continuousAt.tendsto.comp ((ha.add_const b).sub th)).sub
        (hp.continuous.continuousAt.tendsto.comp (ha.sub th))
  · exact (hp.continuous.continuousAt.tendsto.comp (ha.add_const b)).sub
      (hp.continuous.continuousAt.tendsto.comp ha)

private lemma grid_upper {H p : ℝ → ℝ} (hm : Monotone H) (hz : H 0 = 0)
    (hp : Tangents H p)
    {h : ℝ} (hh : 0 ≤ h) {x : ℝ} (hx : x ≤ 0) (d : ℕ) :
    H (d*h+x) ≤ ∑ j ∈ range d,
      (Set.Ici (-(((↑(d-1-j):ℝ) + 1) * h))).indicator
        (fun _ => h * p ((j+1)*h)) x := by
  let f (j : ℕ) := min (j*h) (d*h+x)
  have fd : f d = d*h+x := min_eq_right (by linarith)
  have f0 : H (f 0) ≤ 0 := by
    rw [← hz]
    exact hm (le_trans (min_le_left _ _) (by simp))
  rw [← fd]
  calc
    _ ≤ H (f d) - H (f 0) := by linarith only [f0]
    _ = ∑ j ∈ range d, (H (f (j+1)) - H (f j)) := (sum_range_sub (H ∘ f) d).symm
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      rw [mem_range] at hj
      rw [show -(((↑(d-1-j):ℝ) + 1) * h) = j*h - d*h by
        rw [Nat.cast_sub (by omega : j ≤ d-1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        ring]
      have step : (j:ℝ)*h ≤ (j+1)*h := by linarith
      unfold f
      rw [Nat.cast_add, Nat.cast_one]
      by_cases ha : x ∈ Set.Ici (j*h - d*h)
      · rw [Set.indicator_of_mem ha, min_eq_left (by
          rw [Set.mem_Ici] at ha; linarith : (j:ℝ)*h ≤ d*h+x)]
        have u := hp.upper step
        rw [show ((j:ℝ)+1)*h-j*h = h by ring] at u
        exact (sub_le_sub_right (hm (min_le_left _ _)) _).trans u
      · rw [Set.indicator_of_notMem ha]
        have low : d*h+x ≤ (j:ℝ)*h := by rw [Set.mem_Ici] at ha; linarith
        rw [min_eq_right (low.trans step), min_eq_right low, sub_self]

lemma integral_le_pair
    {H p : ℝ → ℝ} (hm : Monotone H) (hz : H 0 = 0) (hn : ∀ s, 0 ≤ H s) (hp : Tangents H p)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ≤ 0)
    (q : ℝ → ℝ) (hq : ∀ s, q s = μ.real (Set.Ici (-s)))
    {h : ℝ} (hh : 0 ≤ h) (d : ℕ) :
    (∫ x, H (d*h+x) ∂μ) ≤
      h * pair d (fun j => q ((j+1)*h)) (fun j => p ((j+1)*h)) := by
  let f (j : ℕ) : ℝ → ℝ :=
    (Set.Ici (-(((↑(d-1-j):ℝ) + 1) * h))).indicator (fun _ => h * p ((j+1)*h))
  have hf : ∀ j ∈ range d, Integrable (f j) μ :=
    fun _ _ => (integrable_const _).indicator measurableSet_Ici
  calc
    _ ≤ ∫ x, ∑ j ∈ range d, f j x ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => hn _))
        (integrable_finsetSum _ hf) (hμ.mono (fun _ hx => grid_upper hm hz hp hh hx d))
    _ = _ := by
      rw [integral_finsetSum _ hf, pair_comm, pair, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [integral_indicator measurableSet_Ici, setIntegral_const, hq, smul_eq_mul]
      ring

variable {L : Type*} [ValLat L]
variable {A B : Flank L} {D : L}

/-- Integrated coupling loss. A and B carry the left and right cuts.
`X,Y` are slope prefixes (parameterized by minus slope), `μ` the
left slope measure. `H,U,V` are capacities: respectively on the
right, on the product, on the product intersected with D. `W,W'`
are prefixes for the last two. -/
lemma Coupled.capacity (hc : Coupled A B D)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (X Y W W' : ℝ → L) (H U V : ℝ → ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ≤ 0)
    (hx : ∀ t, A.good (X t)) (hy : ∀ t, B.good (Y t))
    (ba : ∀ f : ℕ → ℝ, A.Budget n (X ∘ f))
    (bb : ∀ f : ℕ → ℝ, B.Budget m (Y ∘ f))
    (hw : ∀ s t, A.cyl (X s) ⊓ B.cyl (Y t) ≤ W (s+t))
    (hw' : ∀ t, W' t ≤ W t ⊓ D)
    (tail : ∀ s, len (X s) = μ.real (Set.Ici (-s)))
    (conv : ∀ s, U s = ∫ x, H (s+x) ∂μ)
    (mon : Monotone H) (nonneg : ∀ s, 0 ≤ H s)
    (zh : H 0 = 0) (zu : U 0 = 0) (zv : V 0 = 0)
    (th : Tangents H (len ∘ Y))
    (tu : Tangents U (len ∘ W))
    (tv : Tangents V (len ∘ W'))
    {t : ℝ} (ht : 0 ≤ t) :
    (((n:ℝ)+m-1)/(n*m)) * U t ≤ U t - V t := by
  have hstart : Tendsto (fun d : ℕ => 2*(t/d)) atTop (𝓝 0) := by
    have h : Tendsto (fun d : ℕ => t/d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h.const_mul 2
  have lim := (tu.tendsto hstart ht).sub (tv.tendsto hstart ht)
  rw [zero_add, zu, zv, sub_zero, sub_zero] at lim
  have den : 0 < (n:ℝ)*m := by positivity
  have num : 0 ≤ (n:ℝ)+m-1 := by
    rw [sub_nonneg]
    exact_mod_cast show 1 ≤ n+m by omega
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  let h : ℝ := t/d
  have hh : 0 ≤ h := by dsimp [h]; positivity
  let f (j : ℕ) := ((j:ℝ)+1)*h
  let g (j : ℕ) := 2*h + j*h
  let z := pair d (len ∘ X ∘ f) (len ∘ Y ∘ f)
  have low : U t ≤ h * z := by
    have eqn : (d:ℝ)*h = t := mul_div_cancel₀ _ (by positivity)
    rw [← eqn, conv]
    exact integral_le_pair mon zh nonneg th μ hμ (len ∘ X) tail hh d
  have loss : (((n:ℝ)+m-1)/(n*m)) * z ≤ Coupled.phi d D (W ∘ g) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ den, mul_comm _ ((n:ℝ)*m)]
    refine hc.loss_bound d n m (X ∘ f) (Y ∘ f) (W ∘ g)
      (fun _ => hx _) (fun _ => hy _) (fun i j => ?_) (ba _) (bb _)
    simp only [Function.comp_apply]
    rw [show g (i+j) = f i + f j by unfold g f; push_cast; ring]
    exact hw _ _
  refine (mul_le_mul_of_nonneg_left low (div_nonneg num den.le)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left loss hh).trans ?_
  rw [grid, grid, ← mul_sub, ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) hh
  intro j _
  rw [gap_eq]
  exact sub_le_sub le_rfl (len_mono (hw' _))

end Coupling
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Cells -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open MeasureTheory Filter
open scoped Topology Classical

variable {G : QGroup}

namespace CellTools

def early (G : QGroup) : Filter (Z G) := comap Z.t atBot

instance : (early G).NeBot :=
  NeBot.comap_of_surj inferInstance (fun t => ⟨⟨t,1⟩,rfl⟩)

lemma tendsto_early_const_mul (x : Z G) :
    Tendsto (fun y => x*y) (early G) (early G) := by
  refine tendsto_comap_iff.mpr (tendsto_atBot.mpr fun b => ?_)
  filter_upwards [tendsto_comap (eventually_le_atBot (b-x.t))] with y hy
  change y.t ≤ _ at hy
  change x.t + y.t ≤ b
  linarith

lemma eventually_disjoint (P Q : Profile G) :
    ∀ᶠ z in early G, Disjoint P.support (Q.rt z).support := by
  obtain ⟨a,ha⟩ := (P.isCompact_closure_support.image Z.continuous_t).bddBelow
  obtain ⟨b,hb⟩ := (Q.isCompact_closure_support.image Z.continuous_t).bddAbove
  filter_upwards [tendsto_comap (eventually_lt_atBot (a-b))] with z hz
  change z.t < a - b at hz
  refine Set.disjoint_left.mpr fun y hp hq => ?_
  change y * z⁻¹ ∈ Q.support at hq
  have l : a ≤ y.t := ha ⟨_,subset_closure hp,rfl⟩
  have u : (y*z⁻¹).t ≤ b := hb ⟨_,subset_closure hq,rfl⟩
  rw [Z.t_mul, Z.t_inv] at u
  linarith

lemma sup_eq_add {P Q : Profile G} (h : Disjoint P.support Q.support) :
    P ⊔ Q = P + Q := by
  apply Profile.ext; intro x
  rw [Profile.sup_apply, Profile.add_apply]
  by_cases hx : x ∈ P.support
  · rw [Q.eq_zero_of_notMem_support (Set.disjoint_left.mp h hx),
      sup_eq_left.mpr (P.nonneg _), add_zero]
  · rw [P.eq_zero_of_notMem_support hx, sup_eq_right.mpr (Q.nonneg _), zero_add]

lemma eventually_mass_sup (P Q : Profile G) :
    ∀ᶠ z in early G, (P ⊔ Q.rt z).mass = P.mass + Q.mass := by
  filter_upwards [eventually_disjoint P Q] with z hz
  rw [sup_eq_add hz, Profile.mass_add, Profile.mass_rt]

lemma exists_cell (G : QGroup) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ m ∈ Set.Icc 0 b, ∃ F : Profile G,
      F.mass = m ∧ F.Lsc ∧ F.ThinAt 1 ε := by
  let P : Profile G := Profile.step (Metric.ball 1 ε) ε
  have thin : P.ThinAt 1 ε :=
    ⟨Profile.step_apply_le hε.le _, fun hx => le_of_lt
      (Metric.mem_ball.mp (Profile.support_step_subset ((P.mem_support).mpr hx)))⟩
  have hp : P.Lsc := Profile.lsc_step Metric.isOpen_ball _
  have ne : P ≠ 0 := by
    have he : P 1 = ε := Profile.step_apply_of_mem measurableSet_ball
      Metric.isBounded_ball hε.le (Metric.mem_ball_self hε)
    intro hz
    rw [hz, Profile.zero_apply] at he
    exact hε.ne he
  have pos := hp.mass_pos ne
  refine ⟨P.mass,pos, fun m hm => ⟨P.scale (m/P.mass), ?_, hp.scale _, thin.of_le ?_⟩⟩
  · rw [Profile.mass_scale_of_nonneg _ (div_nonneg hm.1 pos.le), div_mul_cancel₀ _ pos.ne']
  · exact (P.scale_mono_right ((div_le_one pos).mpr hm.2)).trans_eq P.scale_one

private lemma stack (F : Profile G) (n : ℕ) :
    ∃ z : ℕ → Z G, ((Finset.range n).sup (fun i => F.rt (z i))).mass = n * F.mass := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    rw [Finset.range_zero, Finset.sup_empty]
    change (0 : Profile G).mass = _
    simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    let P := (Finset.range n).sup (fun i => F.rt (z i))
    obtain ⟨x,hx⟩ := (eventually_mass_sup P F).exists
    let z' := Function.update z n x
    have same : (Finset.range n).sup (fun i => F.rt (z' i)) = P := by
      refine Finset.sup_congr rfl fun i hi => ?_
      unfold z'
      rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]
    refine ⟨z',?_⟩
    rw [Finset.range_add_one, Finset.sup_insert, same, sup_comm,
      show z' n = x by simp [z'], hx, Nat.cast_succ, add_mul, one_mul]
    exact congrArg (· + F.mass) hz

end CellTools

/-- Finite scheme of slots with additive colength budget.
Constructed below to satisfy specified rectangle tests. -/
structure Cells (G : QGroup) where
  s : Finset ℕ
  nonempty : s.Nonempty
  cell : ℕ → Profile G
  z : ℕ → Z G
  lsc : ∀ i, (cell i).Lsc
  sum_eq : ∑ i ∈ s, (cell i).mass = (s.sup cell).mass

namespace Cells

open CellTools Profile

def total (c : Cells G) : Profile G := c.s.sup c.cell

lemma exists_thin (G : QGroup) {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    ∃ c : Cells G, c.total.mass = m ∧ ∀ i, (c.cell i).ThinAt (c.z i) ε := by
  obtain ⟨b,hb,h⟩ := exists_cell G hε
  obtain ⟨n,hn⟩ := exists_nat_gt (m/b)
  have pos : 0 < (n:ℝ) := (div_nonneg hm hb.le).trans_lt hn
  have small : m / n ≤ b :=
    (div_le_iff₀ pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hb).mp hn.le)
  obtain ⟨F,hf,lsc,thin⟩ := h _ ⟨div_nonneg hm pos.le,small⟩
  obtain ⟨z,hz⟩ := stack F n
  have ne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by exact_mod_cast pos)⟩
  let c : Cells G := {
    s := Finset.range n
    nonempty := ne
    cell := fun i => F.rt (z i)
    z := z
    lsc := fun i => lsc.rt _
    sum_eq := by rw [hz]; simp
  }
  refine ⟨c, hz.trans ?_, fun i => ?_⟩
  · rw [hf, mul_div_cancel₀ _ pos.ne']
  · change (F.rt (z i)).ThinAt (z i) ε
    simpa using thin.rt (z i)

lemma exists_rect {ι : Type*} [Finite ι] (P Q : ι → Profile G)
    (hp : ∀ i, (P i).Lsc) (hq : ∀ i, (Q i).CompactlyBelow (P i))
    {m : ℝ} (hm : 0 ≤ m) :
    ∃ c : Cells G, c.total.mass = m ∧
      ∀ i j, (P i).Rect (c.cell j) ((Q i).rt (c.z j)) := by
  choose δ hδ good using fun i => (hq i).thin_rect (hp i)
  have event : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ε < δ i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hδ i))
  obtain ⟨ε,hε,small⟩ := ((eventually_mem_nhdsWithin).and event).exists
  obtain ⟨c,mass,thin⟩ := exists_thin G hm hε
  exact ⟨c,mass,fun i j => good i ((thin j).mono (small i).le)⟩

lemma exists_mass (G : QGroup) {m : ℝ} (hm : 0 ≤ m) : ∃ F : Profile G, F.mass = m := by
  obtain ⟨c,h,-⟩ := exists_thin G hm zero_lt_one
  exact ⟨_,h⟩

end Cells
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Side -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


namespace Coupling
open Conjectures.Bsd.SeedC03.HeckeWeil.AR CellTools Filter
open scoped Topology Classical

/-- A block with profile slots, embedded cylindrically in a product. -/
structure Side (L : Type*) [ValLat L] (G : QGroup) where
  host : L
  cyl : L → L
  join : ∀ ⦃X Y⦄, X ≤ host → Y ≤ host → cyl (X ⊔ Y) = cyl X ⊔ cyl Y
  good : L → Prop
  on : ∀ ⦃X⦄, good X → X ≤ host
  nonneg : ∀ X : L, 0 ≤ len X
  K : Profile G → L
  zero : K 0 = host
  inter : ∀ P Q, K (P ⊔ Q) = K P ⊓ K Q
  cost : ∃ c : ℝ, ∀ ⦃P Q : Profile G⦄, P ≤ Q → gap (K P) (K Q) ≤ c * dist P Q
  good_inf : ∀ ⦃X⦄, good X → ∀ P, good (X ⊓ K P)
  generic : ∀ ⦃X⦄, good X → ∀ P : Profile G,
    Tendsto (fun z => gap X (K (P.rt z))) (early G)
      (𝓝 (⨆ z, gap X (K (P.rt z))))

namespace Side

variable {L : Type*} [ValLat L] {G : QGroup}

variable (A B : Side L G)

lemma anti : Antitone A.K := by
  intro P Q h
  have t := A.inter P Q
  rw [sup_eq_right.mpr h] at t
  exact (le_of_eq t).trans inf_le_left

lemma k_on (P : Profile G) : A.K P ≤ A.host :=
  (A.anti (show 0 ≤ P from P.nonneg)).trans_eq A.zero

def flank (P : Profile G) : Flank L where
  host := A.host
  cyl := A.cyl
  join := A.join
  good := A.good
  on := A.on
  nonneg := A.nonneg
  Index := Z G
  early := CellTools.early G
  neBot := inferInstance
  slot z := A.K (P.rt z)
  slot_on _ := A.k_on _
  good_slot _ h _ := A.good_inf h _
  loss X := ⨆ z, gap X (A.K (P.rt z))
  tends _ h := A.generic h P
  sup_loss := by
    intro X _ z
    refine le_ciSup (f := fun z => gap X (A.K (P.rt z))) ⟨len X, ?_⟩ z
    rintro _ ⟨u,rfl⟩
    change gap X _ ≤ len X
    rw [gap_eq]
    exact sub_le_self _ (A.nonneg _)

/-- Construct a recursive budget using a mass exhaustion rule.
`F` is the slot already imposed. -/
lemma budget (P : Profile G) (U : L) (w : ℝ)
    (hex : ∀ Q : Profile G, w ≤ Q.mass → len (U ⊓ A.K Q) ≤ 0)
    (n : ℕ) (X : ℕ → L) (F : Profile G) (hx : ∀ i, X i ≤ U ⊓ A.K F)
    (hn : w ≤ F.mass + n * P.mass) :
    (A.flank P).Budget n X := by
  induction n generalizing X F with
  | zero =>
    rw [Flank.Budget]
    intro i
    simp only [Nat.cast_zero, zero_mul, add_zero] at hn
    exact le_antisymm ((len_mono (hx i)).trans (hex F hn)) (A.nonneg _)
  | succ n ih =>
    rw [Flank.Budget]
    change ∀ᶠ z in early G, (A.flank P).Budget n (fun i => X i ⊓ A.K (P.rt z))
    filter_upwards [eventually_mass_sup F P] with z hz
    refine ih _ (F ⊔ P.rt z) (fun i => ?_) ?_
    · rw [A.inter, ← inf_assoc]
      exact inf_le_inf (hx i) le_rfl
    · rw [hz]
      rw [Nat.cast_succ] at hn
      linarith only [hn]

private lemma choose_small {P : Profile G} (hl : P.Lsc) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Profile G, Q.CompactlyBelow P ∧
      ∀ z, gap (A.K (Q.rt z)) (A.K (P.rt z)) < ε := by
  obtain ⟨c,hc⟩ := A.cost
  obtain ⟨g,hg⟩ := hl.exhaust
  have t : Tendsto (fun n => c * dist (g n) P) atTop (𝓝 0) := by
    simpa using (hg.tendsto.dist (tendsto_const_nhds (x := P))).const_mul c
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds hε)).exists
  refine ⟨_,hg.below n,fun z => ?_⟩
  refine (hc (Profile.rt_mono (hg.below n).le z)).trans_lt ?_
  rw [Profile.dist_rt]
  exact hn

/-- Rectangle-with-increment rule, increment on the left. -/
def Rectangle (D : L) (P : Profile G) : Prop :=
  ∀ X X' Y : Profile G, X ≤ X' → P.Rect (X'-X) Y →
    D ⊓ A.cyl (A.K X) ≤ A.cyl (A.K X') ⊔ B.cyl (B.K Y)

lemma refinable (D : L) {P : Profile G} (hl : P.Lsc) (hr : A.Rectangle B D P) :
    Refinable (A.flank P.rev) (B.flank P) D := by
  intro d V hv ε hε
  obtain ⟨Q,hq,small⟩ := B.choose_small hl (half_pos hε)
  obtain ⟨δ,hδ,rect⟩ := hq.thin_rect hl
  obtain ⟨n,g,g0,gn,gm,_,_,thin⟩ :=
    Profile.layerable_lsc.chain Profile.lsc_zero hl.rev P.rev.nonneg hδ
  let k i := (B.flank P).loss (V i)
  have good : ∀ᶠ z in early G, ∀ i : Fin d, k i - ε ≤ gap (V i) (B.K (Q.rt z)) := by
    refine eventually_all.mpr fun i => ?_
    have t : Tendsto (fun z => gap (V i) (B.K (P.rt z))) (early G) (𝓝 (k i)) :=
      B.generic (hv i) P
    filter_upwards [t.eventually (lt_mem_nhds (sub_lt_self (k i) (half_pos hε)))] with z hz
    change k i - ε/2 < gap (V i) (B.K (P.rt z)) at hz
    linarith only [hz, small z, gap_triangle (V i) (B.K (Q.rt z)) (B.K (P.rt z))]
  let f (z : Z G) (j : ℕ) := A.K ((g j).rt z)
  have steps : ∀ᶠ z in early G, ∀ j : Fin n,
      f z (j+1 : ℕ) ≤ f z j ∧
        ∃ T ≤ B.host, D ⊓ A.cyl (f z j) ≤ A.cyl (f z (j+1 : ℕ)) ⊔ B.cyl T ∧
          (∀ i < d, k i - ε ≤ gap (V i) T) := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨x,-,hx,-⟩ := thin j j.2
    filter_upwards [(tendsto_early_const_mul x).eventually good] with z hz
    have le := Profile.rt_mono (gm (Nat.le_succ (j:ℕ))) z
    refine ⟨A.anti le, _, B.k_on (Q.rt (x*z)), hr _ _ _ le ?_, fun i hi => hz ⟨i,hi⟩⟩
    exact rect (hx.rt z)
  exact steps.mono fun z hz =>
    ⟨n, f z, by change f z 0 = A.host; simp [f,g0,A.zero],
      by unfold f; rw [gn]; rfl, fun j hj => hz ⟨j,hj⟩⟩

lemma coupled (D : L) {P : Profile G} (hl : P.Lsc)
    (hr : A.Rectangle B D P) (hr' : B.Rectangle A D P.rev)
    (hgap : ∀ ⦃X Y S T⦄, X ≤ A.host → Y ≤ B.host → S ≤ A.host → T ≤ B.host →
      gap (A.cyl X ⊓ B.cyl Y) (A.cyl S ⊔ B.cyl T) = gap X S * gap Y T) :
    Coupled (A.flank P.rev) (B.flank P) D where
  rect := hgap
  left := A.refinable B D hl hr
  right := by simpa using B.refinable A D hl.rev hr'

end Side
end Coupling
end Conjectures.Bsd.SpineP677.C09.Raw

end
