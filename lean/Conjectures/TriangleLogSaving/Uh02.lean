import Mathlib
import Conjectures.TriangleLogSaving.Uh03
import Conjectures.TriangleLogSaving.Wl02
import Conjectures.Cuts.Refute8d5065d45f90c74fe0b81865

/-!
Choose the heights from integral periods of the first phase. For each
polynomial in the second phase, average its root distances over a finite
grid at dyadic resolutions. A summable bound for the covering costs gives
one phase with polynomial loss simultaneously at all chosen heights.

At scale v, the interval exponents k lie between K and 2K, where K = 2^v.
Split each range of heights into short segments. Dirichlet approximation
places a starting phase within O(1/K^2) of 1, except for O(v) exponents.
For the exceptional segments an elementary logarithmic gap gives O(1/K).
A pigeonhole argument then supplies enough nearby phases in each segment.
Taking differences of exact endpoint quotas yields the desired counting law.

For the other set, insert a sparse dense orbit, changing at most one entry
per dyadic block. Compactness and the small packets of UH09 give the failure
of every uniform lower bound.
-/

noncomputable section
namespace Conjectures.TriangleLogSaving.DyadicHeights
open Finset Complex Filter Topology Metric Conjectures.Cuts.UH09
open scoped Classical ComplexConjugate

/- A dense orbit gives arbitrarily small readings -/

section
def Rich (F : Set ℕ) :=
  ∀ V : Set (ℂ × ℂ), IsOpen V → ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → (z,w) ∈ V →
    ∃ t : ℝ, 0 ≤ t ∧ idx t ∈ F ∧ (turn t,turn (t*Conjectures.Cuts.UH09.slope)) ∈ V

def Fragile (F : Set ℕ) :=
  ∀ A : ℝ, 0 < A → ∀ N₀ : ℕ, ∃ N : ℕ, 2 ≤ N ∧ N₀ ≤ N ∧ ∃ u, prob N u ∧
    ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      ∃ j ∈ F, j ≤ N^3 ∧ reading N u j z w < (N:ℝ)^(-A)

variable {F : Set ℕ}

lemma Rich.uniform (hr : Rich F) (B : ℝ) :
    ∃ (d J : ℕ) (f : Wave), 0 < d ∧ Packet d f ∧
      ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∃ j ∈ F, j ≤ J ∧ low f d B j z w := by
  obtain ⟨d,f,y,δ,hd,hf,hδ,hh⟩ := first_box B
  have hy := hh 0 0 (by simpa using hδ) (by simpa using hδ)
  rw [add_zero] at hy
  let C := sphere (0:ℂ) 1
  have hc : IsCompact C := isCompact_sphere _ _
  let T := {t : ℝ // 0 ≤ t ∧ idx t ∈ F}
  let U := fun t : T => (fun p : ℂ × ℂ =>
      (p.1 * turn t,p.2 * turn (t.val*Conjectures.Cuts.UH09.slope))) ⁻¹' quiet f d B
  have ho (t : T) : IsOpen (U t) := (hf.quiet_open B).preimage (by fun_prop)
  have hsub : C ×ˢ C ⊆ ⋃ t, U t := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hz' : ‖z‖ = 1 := by simpa [C] using hz
    have hw' : ‖w‖ = 1 := by simpa [C] using hw
    let V := (fun x : ℂ × ℂ => (z*x.1,w*x.2)) ⁻¹' quiet f d B
    have hv : IsOpen V := (hf.quiet_open B).preimage (by fun_prop)
    have he : (turn 0/z,turn y/w) ∈ V := by
      change (z*(turn 0/z),w*(turn y/w)) ∈ quiet f d B
      rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hz'];norm_num)),
          mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hw'];norm_num))]
      exact hy
    obtain ⟨u,hu,hu',hv'⟩ := hr V hv _ _ (by rw [norm_div,turn_norm,hz',div_one])
      (by rw [norm_div,turn_norm,hw',div_one]) he
    exact Set.mem_iUnion.mpr ⟨⟨u,hu,hu'⟩,hv'⟩
  obtain ⟨s,hs⟩ := (hc.prod hc).elim_finite_subcover U ho hsub
  refine ⟨d,s.sup (fun u => idx u.val),f,hd,hf,?_⟩
  intro z w hz hw
  have hv : (z,w) ∈ C ×ˢ C := by simp [C,hz,hw]
  obtain ⟨t,ht,ht'⟩ := Set.mem_iUnion₂.mp (hs hv)
  exact ⟨idx t.val,t.property.2,le_sup (f := fun t : T => idx t.val) ht,
    quiet_low hf t.property.1 ht'⟩

lemma Rich.fragile (hr : Rich F) : Fragile F := by
  intro A _ N₀
  obtain ⟨d,J,f,hd,hf,hu⟩ := hr.uniform (A*Real.log 4+1)
  let m := J+N₀+1
  let D := d*m
  have hm : J+N₀+1 ≤ D := Nat.le_mul_of_pos_left m hd
  have hd' : 0 < D := by omega
  have hn : D < 4^D := Nat.lt_pow_self (by decide)
  have hj : J ≤ (4^D)^3 := by
    exact (by omega : J ≤ 4^D).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  obtain ⟨u,hp,hs⟩ := (hf.pow m).table
  refine ⟨4^D,by omega,by omega,u,hp,?_⟩
  intro z w hz hw
  obtain ⟨j,hj',hl,hh⟩ := hu _ _ hz hw
  exact ⟨j,hj',hl.trans hj,below hd' hs (hh.pow m)⟩
end

section
def orbit (t : ℝ) : ℂ × ℂ := (turn t,turn (t*Conjectures.Cuts.UH09.slope))
def Meets (V : Set (ℂ × ℂ)) :=
  ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ (z,w) ∈ V

lemma late {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hm : Meets V) (n : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ n ≤ idx t ∧ orbit t ∈ V := by
  obtain ⟨z,w,hz,hw,hm⟩ := hm
  let a := (orbit n).1
  let b := (orbit n).2
  have ha : ‖a‖ = 1 := turn_norm _
  have hb : ‖b‖ = 1 := turn_norm _
  let U := (fun x : ℂ × ℂ => (a*x.1,b*x.2)) ⁻¹' V
  have ho : IsOpen U := hV.preimage (by fun_prop)
  have he : (z/a,w/b) ∈ U := by
    change (a*(z/a),b*(w/b)) ∈ V
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [ha];norm_num)),
      mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hb];norm_num))]
    exact hm
  obtain ⟨s,hs,hu⟩ := open_reach ho (by rw [norm_div,hz,ha,div_one])
    (by rw [norm_div,hw,hb,div_one]) he
  refine ⟨n+s,by positivity,?_,?_⟩
  · have hl : 0 < Real.log 2 := by linarith [log_two_lb]
    have h1 : Real.log 2 ≤ 2*Real.pi := by
      linarith [Real.pi_gt_three,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Nat.le_floor
    rw [time,le_div_iff₀ hl]
    exact mul_le_mul (by linarith) h1 hl.le (by positivity)
  · rw [orbit,turn_add,add_mul,turn_add]
    exact hu

open TopologicalSpace

lemma goal_seq :
    ∃ U : ℕ → Set (ℂ × ℂ), (∀ n, IsOpen (U n) ∧ Meets (U n)) ∧
      ∀ V : Set (ℂ × ℂ), IsOpen V → Meets V → ∃ n, U n ⊆ V := by
  let A := {s ∈ countableBasis (ℂ × ℂ) | Meets s}
  have hh (V : Set (ℂ × ℂ)) (ho : IsOpen V) (hv : Meets V) : ∃ W ∈ A, W ⊆ V := by
    obtain ⟨z,w,hz,hw,he⟩ := hv
    obtain ⟨W,hW,hm,hs⟩ := (isBasis_countableBasis (ℂ × ℂ)).exists_subset_of_mem_open he ho
    exact ⟨W,⟨hW,z,w,hz,hw,hm⟩,hs⟩
  have hc : A.Countable := (countable_countableBasis _).mono fun _ h => h.1
  obtain ⟨W,hW,_⟩ := hh _ isOpen_univ ⟨1,1,norm_one,norm_one,Set.mem_univ _⟩
  obtain ⟨U,hU⟩ := hc.exists_eq_range ⟨W,hW⟩
  refine ⟨U,?_,?_⟩
  · intro n
    have hu : U n ∈ A := hU.symm ▸ Set.mem_range_self n
    exact ⟨isOpen_of_mem_countableBasis hu.1,hu.2⟩
  · intro V ho hv
    obtain ⟨Y,hY,hs⟩ := hh V ho hv
    rw [hU] at hY
    obtain ⟨n,rfl⟩ := hY
    exact ⟨n,hs⟩
end

/- At most one insertion in each dyadic block -/

def block (k : ℕ) := Ico (2^k) (2^(k+1))

lemma sparse_rich (K : ℕ) :
    ∃ G : Set ℕ, Rich G ∧ (∀ j ∈ G, 2^K ≤ j) ∧
      ∀ k : ℕ, ∀ i ∈ block k, i ∈ G → ∀ j ∈ block k, j ∈ G → i = j := by
  obtain ⟨U,hu,hv⟩ := goal_seq
  choose t ht hl hm using fun i => late (hu i).1 (hu i).2
  let a : ℕ → ℝ := Nat.rec (t 0 (2^K)) (fun i u => t (i+1) (2*idx u))
  have ha (n : ℕ) : 0 ≤ a n ∧ orbit (a n) ∈ U n := by
    cases n with
    | zero => exact ⟨ht 0 _,hm 0 _⟩
    | succ i => exact ⟨ht (i+1) _,hm (i+1) _⟩
  let b := fun i => idx (a i)
  have hg (n : ℕ) : 2*b n ≤ b (n+1) := hl (n+1) _
  have hb (n : ℕ) : 2^K ≤ b n := by
    induction n with
    | zero => exact hl 0 _
    | succ n ih => have := hg n;omega
  have hmono : Monotone b := monotone_nat_of_le_succ (fun i => by have := hg i;omega)
  have hgap (k i j : ℕ) (hi : b i ∈ block k) (hj : b j ∈ block k) : ¬ i < j := by
    intro he
    have hh := (hg i).trans (hmono (show i+1 ≤ j from he))
    have ht' := (mem_Ico.mp hj).2
    rw [pow_succ] at ht'
    have hh' := (mem_Ico.mp hi).1
    omega
  refine ⟨Set.range b,?_,?_,?_⟩
  · intro V ho z w hz hw h
    obtain ⟨n,hn⟩ := hv V ho ⟨z,w,hz,hw,h⟩
    exact ⟨a n,(ha n).1,⟨n,rfl⟩,hn (ha n).2⟩
  · rintro _ ⟨n,rfl⟩
    exact hb n
  · rintro k _ hi ⟨i,rfl⟩ _ hj ⟨j,rfl⟩
    exact congrArg b (le_antisymm (not_lt.mp (hgap k j i hj hi)) (not_lt.mp (hgap k i j hi hj)))

lemma edit_block {s a b : Finset ℕ} (ha : a ⊆ s) (hb : b ⊆ s)
    (hs : b.card ≤ 1) (hm : b.card ≤ a.card) :
    ∃ c ⊆ s, b ⊆ c ∧ c.card = a.card ∧ (a \ c).card ≤ 1 ∧ (c \ a).card ≤ 1 := by
  by_cases hh : b ⊆ a
  · exact ⟨a,ha,hh,rfl,by simp,by simp⟩
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hh
  have he : b = {x} := by
    exact eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => card_le_one.mp hs y hy x hx⟩
  obtain ⟨y,hy⟩ := card_pos.mp ((card_pos.mpr ⟨x,hx⟩).trans_le hm)
  refine ⟨insert x (a.erase y),insert_subset (hb hx) ((erase_subset y a).trans ha),?_,?_,?_,?_⟩
  · rw [he];simp
  · rw [card_insert_of_notMem (fun h => hx' (mem_of_mem_erase h)),card_erase_add_one hy]
  · suffices a \ insert x (a.erase y) ⊆ {y} from (card_le_card this).trans (by simp)
    intro z hz
    simp only [Finset.mem_sdiff,mem_insert,mem_erase,mem_singleton] at hz ⊢
    tauto
  · suffices insert x (a.erase y) \ a ⊆ {x} from (card_le_card this).trans (by simp)
    intro z hz
    simp only [Finset.mem_sdiff,mem_insert,mem_erase,mem_singleton] at hz ⊢
    tauto

def part (E : Set ℕ) (k : ℕ) := (block k).filter (fun j => j ∈ E)

lemma mem_part {E : Set ℕ} {j k : ℕ} : j ∈ part E k ↔ j ∈ block k ∧ j ∈ E :=
  Finset.mem_filter

lemma mem_block {j : ℕ} (hj : 0 < j) : j ∈ block (Nat.log 2 j) :=
  mem_Ico.mpr ⟨Nat.pow_log_le_self _ hj.ne',Nat.lt_pow_succ_log_self (by decide) j⟩

lemma block_index {k j : ℕ} (hj : j ∈ block k) : Nat.log 2 j = k :=
  Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hj).1 (mem_Ico.mp hj).2

lemma block_pos {k j : ℕ} (hj : j ∈ block k) : 0 < j :=
  lt_of_lt_of_le (by positivity) (mem_Ico.mp hj).1

lemma replace_blocks (E : Set ℕ) {K : ℕ} (h : ∀ k ≥ K, (part E k).Nonempty) :
    ∃ F : Set ℕ, 0 ∉ F ∧ Fragile F ∧
      ∀ k, (part F k).card = (part E k).card ∧
        (part (E \ F) k).card ≤ 1 ∧ (part (F \ E) k).card ≤ 1 := by
  obtain ⟨G,hg,hg',hg''⟩ := sparse_rich K
  have ha (k : ℕ) : (part G k).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    exact hg'' k i (mem_filter.mp hi).1 (mem_filter.mp hi).2 j
      (mem_filter.mp hj).1 (mem_filter.mp hj).2
  have hb (k : ℕ) : (part G k).card ≤ (part E k).card := by
    rcases (part G k).eq_empty_or_nonempty with he|⟨j,hj⟩
    · simp [he]
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hu := (hg' _ hj').trans_lt (mem_Ico.mp hj).2
    have hu' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hu
    exact (ha k).trans (card_pos.mpr (h k (by omega)))
  choose c hs hsub hcard hd hd' using fun k => edit_block
    (filter_subset _ (block k)) (filter_subset _ (block k)) (ha k) (hb k)
  let F : Set ℕ := {j | j ∈ c (Nat.log 2 j)}
  have hp (k : ℕ) : part F k = c k := by
    ext j
    rw [mem_part]
    constructor
    · rintro ⟨hj,hj'⟩
      change j ∈ c (Nat.log 2 j) at hj'
      rwa [block_index hj] at hj'
    · intro hj
      exact ⟨hs k hj,show j ∈ c (Nat.log 2 j) by rwa [block_index (hs k hj)]⟩
  have he (A B : Set ℕ) (k : ℕ) : part (A \ B) k = part A k \ part B k := by
    ext j
    simp only [part,Finset.mem_sdiff,mem_filter,Set.mem_sdiff]
    tauto
  have hGF : G ⊆ F := by
    intro j hj
    have hj0 : 0 < j := lt_of_lt_of_le (by positivity) (hg' j hj)
    exact hsub _ (mem_filter.mpr ⟨mem_block hj0,hj⟩)
  have hr : Rich F := by
    intro V ho z w hz hw hm
    obtain ⟨t,ht,hu,hv⟩ := hg V ho z w hz hw hm
    exact ⟨t,ht,hGF hu,hv⟩
  refine ⟨F,fun h0 => (lt_irrefl 0) (block_pos (hs _ h0)),hr.fragile,?_⟩
  intro k
  rw [he,he,hp]
  exact ⟨hcard k,hd k,hd' k⟩

/- Stability of the counting law under sparse edits -/

def count (E : Set ℕ) (T : ℝ) :=
  ((Icc 1 ⌊T⌋₊).filter (fun n => n ∈ E)).card

def law (E : Set ℕ) :=
  Tendsto (fun T : ℝ => (count E T:ℝ)*(Real.log T)^2/T) atTop (𝓝 1)

def changeSet (E F : Set ℕ) := (E \ F) ∪ (F \ E)

lemma count_add (E F : Set ℕ) (T : ℝ) :
    count E T ≤ count F T + count (changeSet E F) T := by
  unfold count
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro j hj
  simp only [mem_filter,mem_union,changeSet,Set.mem_union,Set.mem_sdiff] at hj ⊢
  tauto

lemma law_near {E F : Set ℕ} (he : law E)
    (h : ∀ T : ℝ, 2 ≤ T → (count (changeSet E F) T:ℝ) ≤ 8*Real.log T) :
    law F := by
  have hh : Tendsto (fun T : ℝ => 8*((Real.log T)^3/T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).const_mul 8
  unfold law at he ⊢
  have hl := he.sub hh
  have hu := he.add hh
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have hb (T : ℝ) (ht : 2 ≤ T) :
      |(count F T:ℝ)*Real.log T^2/T - count E T*Real.log T^2/T| ≤ 8*(Real.log T^3/T) := by
    have hc : changeSet F E = changeSet E F := Set.union_comm _ _
    have h1 : (count E T:ℝ) ≤ count F T + (count (changeSet E F) T:ℝ) := by
      exact_mod_cast count_add E F T
    have h2 : (count F T:ℝ) ≤ count E T + (count (changeSet E F) T:ℝ) := by
      rw [← hc];exact_mod_cast count_add F E T
    have ha : |(count F T:ℝ)-count E T| ≤ 8*Real.log T := by
      rw [abs_le];constructor <;> linarith [h T ht]
    have ht' : 0 < T := by linarith
    rw [← sub_div,← sub_mul,abs_div,abs_of_pos ht',abs_mul,abs_of_nonneg (sq_nonneg (Real.log T))]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) ht'.le).trans_eq ?_
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
    linarith [(abs_le.mp (hb T ht)).1]
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
    linarith [(abs_le.mp (hb T ht)).2]

lemma dyadic_count {E : Set ℕ} (he : ∀ k, (part E k).card ≤ 2)
    (T : ℝ) (ht : 2 ≤ T) : (count E T:ℝ) ≤ 8*Real.log T := by
  let m := Nat.log 2 ⌊T⌋₊
  have hn : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using ht)
  have hsub : ((Icc 1 ⌊T⌋₊).filter (fun n => n ∈ E)) ⊆
      (range (m+1)).biUnion (part E) := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hl
    exact mem_biUnion.mpr ⟨Nat.log 2 i,mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h2)),
      mem_filter.mpr ⟨mem_block h1,hu⟩⟩
  have hcount : count E T ≤ (m+1)*2 := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    exact (sum_le_sum (fun i (_ : i ∈ range (m+1)) => he i)).trans_eq (by simp)
  have hl : (2:ℝ)^m ≤ T := by
    refine le_trans ?_ (Nat.floor_le (by linarith : 0 ≤ T))
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊T⌋₊ ≠ 0)
  have hu := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hu
  have hh := Real.log_le_log (by norm_num) ht
  have hv : (count E T:ℝ) ≤ ((m:ℝ)+1)*2 := by exact_mod_cast hcount
  linarith [log_two_lb,mul_le_mul_of_nonneg_left log_two_lb (Nat.cast_nonneg m)]

lemma paired {E : Set ℕ} {K : ℕ} (he : law E)
    (h : ∀ k ≥ K, (part E k).Nonempty) :
    ∃ F : Set ℕ, 0 ∉ F ∧ law F ∧ (∀ k, (part E k).card = (part F k).card) ∧
      (∀ T : ℝ, 2 ≤ T → (count (changeSet E F) T:ℝ) ≤ 8*Real.log T) ∧ Fragile F := by
  obtain ⟨F,h0,hf,hs⟩ := replace_blocks E h
  have hc : ∀ k, (part (changeSet E F) k).card ≤ 2 := by
    intro k
    have hh : part (changeSet E F) k = part (E \ F) k ∪ part (F \ E) k := by
      ext i
      simp only [part,changeSet,mem_filter,mem_union,Set.mem_union]
      tauto
    rw [hh]
    exact (card_union_le _ _).trans (Nat.add_le_add (hs k).2.1 (hs k).2.2)
  exact ⟨F,h0,law_near he (dyadic_count hc),fun k => (hs k).1.symm,dyadic_count hc,hf⟩

/- A finite grid and the number of near-collisions -/

section
def sample (m i : ℕ) := turn ((i:ℝ)/(4*2^m))

def hit (S : Set ℂ) (m i : ℕ) (r : ℂ) (l : ℕ) :=
  ∃ s ∈ S, ‖sample m i * s - r‖ < 1 / (2:ℝ)^l

def cost (S : Set ℂ) (m i : ℕ) (r : ℂ) :=
  ((range m).filter (hit S m i r)).card

def Budget (S : Set ℂ) (H : ℕ) :=
  ∀ (m : ℕ) (r : ℂ), ∑ i ∈ range (2^m), cost S m i r ≤ H*2^m

variable {S : Set ℂ} {m i H : ℕ} {r s : ℂ}

lemma cost_sep (hc : cost S m i r < m) (hs : s ∈ S) :
    1 ≤ ‖sample m i * s - r‖ * (2:ℝ)^cost S m i r := by
  rw [← div_le_iff₀ (by positivity)]
  by_contra! h
  have hh : range (cost S m i r+1) ⊆ (range m).filter (hit S m i r) := by
    intro l hl
    have hl' : l ≤ cost S m i r := Nat.le_of_lt_succ (mem_range.mp hl)
    exact mem_filter.mpr ⟨mem_range.mpr (hl'.trans_lt hc),s,hs,h.trans_le
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hl'))⟩
  have hu : cost S m i r + 1 ≤ cost S m i r := by
    have hh' := card_le_card hh
    rw [card_range] at hh'
    exact hh'
  omega

lemma cost_one (hc : cost S m i r < m) (hs : s ∈ S) (hu : ‖s‖ = 1) :
    ‖1-r‖ ≤ ‖sample m i * s - r‖ * (2:ℝ)^(cost S m i r+2) := by
  have hv : ‖1-sample m i*s‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_one,norm_mul,sample,turn_norm,hu];norm_num)
  have he := cost_sep hc hs
  have ha := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (n := cost S m i r) (by norm_num : (1:ℝ) ≤ 2)) (norm_nonneg (sample m i*s-r))
  rw [pow_add]
  linarith [norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (sample m i*s) r]
end

/- Averaging with multiplicity over all roots -/

section
variable {S : Set ℂ} {m i H : ℕ} {s : ℂ}

lemma sum_roots (hb : Budget S H) (m : ℕ) (R : Multiset ℂ) :
    ∑ i ∈ range (2^m), (R.map (cost S m i)).sum ≤ H*R.card*2^m := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,sum_add_distrib]
    refine (Nat.add_le_add (hb m r) ih).trans_eq ?_
    ring

lemma choose_grid (hb : Budget S H) (R : Multiset ℂ) :
    ∃ m i : ℕ, (R.map (cost S m i)).sum < m ∧
        (R.map (cost S m i)).sum ≤ H*R.card := by
  let m := H*R.card+1
  have ha : ∑ i ∈ range (2^m), (R.map (cost S m i)).sum ≤
      ∑ _i ∈ range (2^m), H*R.card := by
    refine (sum_roots hb m R).trans_eq ?_
    simp [mul_comm]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by positivity)) ha
  exact ⟨m,i,Nat.lt_succ_of_le hi,hi⟩

lemma product_estimate (hs : s ∈ S) (hu : ‖s‖ = 1) (R : Multiset ℂ)
    (hc : (R.map (cost S m i)).sum < m) :
    ‖(R.map (fun r => 1-r)).prod‖ ≤ ‖(R.map (fun r => sample m i*s-r)).prod‖ *
      (2:ℝ)^((R.map (cost S m i)).sum + 2*R.card) := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons] at hc
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,Multiset.card_cons,norm_mul]
    refine (mul_le_mul (cost_one (r := r) (m := m) (i := i) (by omega) hs hu)
      (ih (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show cost S m i r + (R.map (cost S m i)).sum + 2*(R.card+1) =
      (cost S m i r+2) + ((R.map (cost S m i)).sum + 2*R.card) by omega,pow_add]
    ring
end

/- The polynomial in the second phase -/

section
open Polynomial

def slicePoly (N : ℕ) (u : ℕ × ℕ → ℝ) : ℂ[X] :=
  ∑ t ∈ cells N, Polynomial.C (u t:ℂ)*X^t.2

variable {N : ℕ} {u : ℕ × ℕ → ℝ}

lemma slice_degree (hN : 2 ≤ N) (u : ℕ × ℕ → ℝ) :
    2^(slicePoly N u).natDegree ≤ N := by
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
    (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
  apply natDegree_sum_le_of_forall_le
  intro t ht
  refine (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_log_of_pow_le (by decide) ?_)
  apply le_trans _ (mem_filter.mp ht).2
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t.2).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

lemma slice_eval (w : ℂ) : (slicePoly N u).eval w = signal N u 1 w 0 := by
  simp only [slicePoly,Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    signal,one_pow,mul_one,zero_mul,Complex.exp_zero]

lemma slice_one (hu : prob N u) : (slicePoly N u).eval 1 = 1 := by
  rw [slice_eval]
  simp only [signal,one_pow,mul_one,zero_mul,Complex.exp_zero]
  rw [← ofReal_sum,hu.2,ofReal_one]
end

section
open Polynomial

lemma safe_poly {N H : ℕ} {S : Set ℂ} (hb : Budget S H) (hu : ∀ s ∈ S, ‖s‖ = 1)
    (P : ℂ[X]) (h : P.eval 1 = 1) (hd : 2^P.natDegree ≤ N) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ s ∈ S, 1 ≤ ‖P.eval (w*s)‖ * (N:ℝ)^(H+2) := by
  obtain ⟨m,i,hc,he⟩ := choose_grid hb P.roots
  refine ⟨sample m i,turn_norm _,fun s hs => ?_⟩
  have hh := product_estimate hs (hu s hs) P.roots hc
  have hx : (2:ℝ)^((P.roots.map (cost S m i)).sum + 2*P.roots.card) ≤
      (N:ℝ)^(H+2) := by
    refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show _ ≤ P.natDegree*(H+2) from ?_)) ?_
    · have h1 := Nat.mul_le_mul_left H P.card_roots'
      nlinarith [P.card_roots']
    · rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
  have hsplit := IsAlgClosed.splits P
  calc
    1 = ‖P.eval 1‖ := by rw [h,norm_one]
    _ ≤ _ := by
      rw [hsplit.eval_eq_prod_roots,hsplit.eval_eq_prod_roots,norm_mul,norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh.trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _)

lemma safe_signal {N H : ℕ} {S : Set ℂ} (hb : Budget S H) (hs : ∀ s ∈ S, ‖s‖ = 1)
    {u : ℕ × ℕ → ℝ} (hN : 2 ≤ N) (hu : prob N u) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ s ∈ S, 1 ≤ ‖signal N u 1 (w*s) 0‖ * (N:ℝ)^(H+2) := by
  simpa only [slice_eval] using safe_poly hb hs _ (slice_one hu) (slice_degree hN u)
end

/- Transfer back to real readings by UH03 -/

section
open Conjectures.TriangleLogSaving.Directions

def Robust (E : Set ℕ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ u, prob N u →
    ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ ∀ j ∈ E, (N:ℝ)^(-A) ≤ reading N u j z w

def spin (n : ℕ) := turn ((n:ℝ)*Conjectures.Cuts.UH09.slope)
def ticks (A : Set ℕ) := (fun n : ℕ => idx n) '' A

lemma robust_ticks {S : Set ℂ} {H : ℕ} (hb : Budget S H) (hs : ∀ s ∈ S, ‖s‖ = 1)
    {A : Set ℕ} (ha : ∀ n ∈ A, spin n ∈ S) : Robust (ticks A) := by
  let B := finalCost 0 (H+2)
  have hp : 0 < B := by unfold B finalCost price; omega
  refine ⟨(B:ℝ),by positivity,?_⟩
  intro N hN u hu
  obtain ⟨w,hw,hh⟩ := safe_signal hb hs hN hu
  refine ⟨1,w,norm_one,hw,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  let z := I * ((time n:ℂ) - idx n)
  have hz : ‖z‖ ≤ (2:ℝ)^0 := by
    have hl : (idx n:ℝ) ≤ time n := Nat.floor_le (time_nonneg (by positivity))
    have hr : time n < (idx n:ℝ)+1 := Nat.lt_floor_add_one _
    rw [pow_zero]
    unfold z
    rw [norm_mul,norm_I,one_mul,← ofReal_natCast,← ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← one_div,div_le_iff₀ (by positivity)]
  apply read_lower (l := H+2) hN hu (norm_one.le) hw.le hz
  have ht : turn n = 1 := by exact_mod_cast turn_int (n:ℤ)
  rw [show z+I*idx n = 0+I*(time n:ℂ) by unfold z;ring,
    (as_packet hu).move,(time_turn n).1,(time_turn n).2,ht,one_mul]
  exact hh _ (ha n hn)
end

/- Spacing on a quarter circle -/

lemma chord_eq (x y : ℝ) :
    ‖turn x - turn y‖ = |2*Real.sin (Real.pi*(x-y))| := by
  have he : turn x = turn (x-y) * turn y := by rw [← turn_add,sub_add_cancel]
  rw [he,← sub_one_mul,norm_mul,turn_norm,mul_one,turn,
    show ((x-y:ℝ):ℂ)*(2*Real.pi*I) = I*((2*Real.pi*(x-y):ℝ):ℂ) by push_cast;ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  ring_nf

lemma chord_up (x y : ℝ) : ‖turn x - turn y‖ ≤ 8*|x-y| := by
  rw [chord_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he : |Real.sin (Real.pi*(x-y))| ≤ |Real.pi*(x-y)| := Real.abs_sin_le_abs
  rw [abs_mul,abs_of_pos Real.pi_pos] at he
  nlinarith [Real.pi_lt_four,abs_nonneg (x-y)]

lemma chord_down {x y : ℝ} (h : |x-y| ≤ 1/2) :
    4*|x-y| ≤ ‖turn x - turn y‖ := by
  have hh : |Real.pi*(x-y)| ≤ Real.pi / 2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hu := Real.mul_abs_le_abs_sin hh
  rw [abs_mul,abs_of_pos Real.pi_pos,show 2/Real.pi * (Real.pi*|x-y|) = 2*|x-y| by
    have := Real.pi_pos;field_simp] at hu
  rw [chord_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

lemma mesh_gap {m i j : ℕ} (hi : i ∈ range (2^m)) (hj : j ∈ range (2^m)) :
    |(i:ℝ)-j| ≤ (2:ℝ)^m * ‖sample m i - sample m j‖ := by
  have h1 : (i:ℝ) < 2^m := by exact_mod_cast mem_range.mp hi
  have h2 : (j:ℝ) < 2^m := by exact_mod_cast mem_range.mp hj
  have h3 : |(i:ℝ)/(4*2^m)-j/(4*2^m)| ≤ 1/2 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)*2^m),
      div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) i),(Nat.cast_nonneg (α := ℝ) j)]
  have hh := chord_down h3
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)*2^m),← mul_div_assoc,
    div_le_iff₀ (by positivity)] at hh
  unfold sample
  linarith

def scaleInv (l : ℕ) : ℝ := 1/2^l

lemma scale_pos (l : ℕ) : 0 < scaleInv l := by unfold scaleInv;positivity

lemma scale_anti : Antitone scaleInv := by
  intro l m h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

def window (m : ℕ) (r c : ℂ) (D : ℝ) :=
  (range (2^m)).filter (fun i => ‖sample m i*c-r‖ ≤ D)

lemma span_card {A : Finset ℕ} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i ∈ A, ∀ j ∈ A, |(i:ℝ)-j| ≤ D) : (A.card:ℝ) ≤ D+1 := by
  rcases A.eq_empty_or_nonempty with he|ha
  · simp [he];linarith
  let i := A.min' ha
  let j := A.max' ha
  have hh : A ⊆ Icc i j := fun t ht => mem_Icc.mpr ⟨A.min'_le _ ht,A.le_max' _ ht⟩
  have hj : i ≤ j := A.min'_le _ (A.max'_mem ha)
  have hc := card_le_card hh
  rw [Nat.card_Icc] at hc
  have hu : (A.card:ℝ) ≤ (j:ℝ)+1-i := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show A.card+i ≤ j+1 by omega)
  linarith [(le_abs_self _).trans (h j (A.max'_mem ha) i (A.min'_mem ha))]

lemma window_card {m l : ℕ} (hl : l ≤ m) (r c : ℂ) (hc : ‖c‖ = 1)
    {D : ℝ} (hd : 0 ≤ D) :
    ((window m r c (D+scaleInv l)).card:ℝ) ≤ (2:ℝ)^m * (2*D + 3*scaleInv l) := by
  have h0 := scale_pos l
  have hn : 1 ≤ (2:ℝ)^m*scaleInv l := by
    rw [scaleInv,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) hl
  refine le_trans (span_card (D := (2:ℝ)^m*(2*(D+scaleInv l))) (by positivity) ?_) (by linarith)
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  refine (mesh_gap hi hj).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hh := norm_sub_le_norm_sub_add_norm_sub (sample m i*c) r (sample m j*c)
  rw [← sub_mul,norm_mul,hc,mul_one,norm_sub_rev r] at hh
  linarith

section
def marks (S : Set ℂ) (m : ℕ) (r : ℂ) (l : ℕ) :=
  (range (2^m)).filter (fun i => hit S m i r l)

def density (S : Set ℂ) (m : ℕ) (r : ℂ) (l : ℕ) : ℝ :=
  ((marks S m r l).card:ℝ) / 2^m

def Covers (S : Set ℂ) (C : Finset ℂ) (D : ℝ) :=
  (∀ c ∈ C, ‖c‖ = 1) ∧ ∀ s ∈ S, ∃ c ∈ C, ‖s-c‖ ≤ D

variable {S : Set ℂ} {m l : ℕ} {D : ℝ} {C : Finset ℂ}

lemma window_of_close {r c s : ℂ} {i : ℕ} (hi : i ∈ range (2^m))
    (h : ‖sample m i*s-r‖ < 1 / (2:ℝ)^l) (hs : ‖s-c‖ ≤ D) :
    i ∈ window m r c (D+scaleInv l) := by
  refine mem_filter.mpr ⟨hi,(norm_sub_le_norm_sub_add_norm_sub _ (sample m i*s) _).trans ?_⟩
  rw [← mul_sub,norm_mul,sample,turn_norm,one_mul,norm_sub_rev c]
  exact add_le_add hs h.le

lemma density_cover (hc : Covers S C D) (hd : 0 ≤ D) (r : ℂ) (hl : l ≤ m) :
    density S m r l ≤ (C.card:ℝ) * (2*D+3*scaleInv l) := by
  let f := fun c => window m r c (D+scaleInv l)
  have he : marks S m r l ⊆ C.biUnion f := by
    intro i hi
    obtain ⟨hi,s,hs,h⟩ := mem_filter.mp hi
    obtain ⟨c,hc',hs'⟩ := hc.2 _ hs
    exact mem_biUnion.mpr ⟨c,hc',window_of_close hi h hs'⟩
  rw [density,div_le_iff₀ (by positivity)]
  have he' : ((marks S m r l).card:ℝ) ≤ ∑ c ∈ C, ((f c).card:ℝ) := by
    exact_mod_cast (card_le_card he).trans card_biUnion_le
  refine he'.trans ((sum_le_sum (fun c h => window_card hl r c (hc.1 _ h) hd)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  ring

lemma density_nn (S : Set ℂ) (m : ℕ) (r : ℂ) (l : ℕ) : 0 ≤ density S m r l := by
  unfold density;positivity
end

def weight (v : ℕ) : ℝ := ((v:ℝ)^2+1)*scaleInv v

lemma series_bound (m : ℕ) : ∑ v ∈ range m, weight v ≤ 8 := by
  let f := fun v : ℕ => (2*(v:ℝ)^2+4*v+8)*scaleInv v
  have he (v : ℕ) : weight v = f v-f (v+1) := by
    unfold f weight scaleInv
    rw [pow_succ (2:ℝ)]
    push_cast
    ring
  have hh : ∑ v ∈ range m, weight v = f 0 - f m := by
    simp_rw [he]
    rw [sum_range_sub']
  rw [hh]
  have hp : 0 ≤ f m := by unfold f scaleInv;positivity
  have hf : f 0 = 8 := by norm_num [f,scaleInv]
  linarith

lemma scale_sum (a b : ℕ) : ∑ l ∈ Ico a b, scaleInv l ≤ 2*scaleInv a := by
  have h (n : ℕ) : ∑ l ∈ range n, scaleInv (a+l) = 2*scaleInv a-2*scaleInv (a+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,← Nat.add_assoc]
      unfold scaleInv
      rw [pow_succ (2:ℝ) (a+n)]
      ring
  rw [sum_Ico_eq_sum_range]
  rw [h]
  linarith [scale_pos (a+(b-a))]

lemma scale_range (m : ℕ) : ∑ l ∈ range m, scaleInv l ≤ 2 := by
  simpa [scaleInv,Nat.Ico_zero_eq_range] using scale_sum 0 m

lemma weighted_scale (v : ℕ) : scaleInv v ≤ weight v := by
  unfold weight
  nlinarith [scale_pos v,sq_nonneg (v:ℝ)]

lemma cutoff_eq (v : ℕ) : (2:ℝ)^(2*2^v)*scaleInv (3*2^v) = scaleInv (2^v) := by
  rw [show 3*2^v = 2*2^v + 2^v by omega]
  unfold scaleInv
  rw [pow_add]
  field_simp

/- Splitting the phase set into finite bands -/

section
structure Band (D : ℝ) (v : ℕ) (P : Finset ℂ) : Prop where
  unit : ∀ s ∈ P, ‖s‖ = 1
  size : P.card ≤ 2^(2*2^v)
  near : ∀ s ∈ P, ‖s-1‖ ≤ D*scaleInv v
  cover : ∃ C : Finset ℂ, (C.card:ℝ) ≤ D*((v:ℝ)^2+1) ∧ Covers P C (D*scaleInv v^2)

def family (P : ℕ → Finset ℂ) : Set ℂ := {s | ∃ v, s ∈ P v}

variable {D : ℝ} {P : ℕ → Finset ℂ} {m l : ℕ}

lemma band_split (hd : 0 ≤ D) (hp : ∀ v, Band D v (P v)) (r : ℂ) (hl : l < m) :
    density (family P) m r l ≤ (2*D+3)*scaleInv l +
      ∑ v ∈ range m, if v ≤ l then density (P v) m r l else 0 := by
  let W := window m r 1 (D*scaleInv l+scaleInv l)
  let A := (range m).filter (fun v => v ≤ l)
  let f := fun v => marks (P v) m r l
  have he : marks (family P) m r l ⊆ W ∪ A.biUnion f := by
    intro i hi
    obtain ⟨hi,s,⟨v,hv⟩,h⟩ := mem_filter.mp hi
    rcases le_total v l with hv'|hv'
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_filter.mpr
        ⟨mem_range.mpr (hv'.trans_lt hl),hv'⟩,mem_filter.mpr ⟨hi,s,hv,h⟩⟩)
    · exact mem_union_left _ (window_of_close hi h ((hp v).near _ hv |>.trans
        (mul_le_mul_of_nonneg_left (scale_anti hv') hd)))
  have hb : ((marks (family P) m r l).card:ℝ) ≤ (W.card:ℝ)+∑ v ∈ A, ((f v).card:ℝ) := by
    exact_mod_cast (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  rw [← sum_filter]
  unfold density
  rw [← sum_div,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  have hw : (W.card:ℝ) ≤ (2*D+3)*scaleInv l * 2^m := by
    refine (window_card hl.le r 1 norm_one (mul_nonneg hd (scale_pos l).le)).trans_eq ?_
    ring
  exact hb.trans (add_le_add hw le_rfl)

lemma sum_as_density (S : Set ℂ) (m : ℕ) (r : ℂ) :
    ∑ l ∈ range m, density S m r l =
        ((∑ i ∈ range (2^m), cost S m i r : ℕ):ℝ)/2^m := by
  unfold density marks cost
  rw [← sum_div]
  congr 1
  push_cast
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
end

/- Summing the costs for coarse and fine resolutions -/

section
variable {D : ℝ} {v m b : ℕ} {P : Finset ℂ}

lemma cover_sum {S : Set ℂ} {C : Finset ℂ}
    (hc : Covers S C D) (hd : 0 ≤ D) (r : ℂ) (hb : b ≤ m) :
    ∑ l ∈ Ico v b, density S m r l ≤ (C.card:ℝ) * ((b:ℝ)*(2*D)+6*scaleInv v) := by
  refine (sum_le_sum (fun l (hl : l ∈ Ico v b) =>
    density_cover hc hd r ((mem_Ico.mp hl).2.le.trans hb))).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : ((Ico v b).card:ℝ) ≤ b := by rw [Nat.card_Ico];exact_mod_cast Nat.sub_le b v
  exact add_le_add (mul_le_mul_of_nonneg_right he (by positivity)) (by linarith [scale_sum v b])

lemma Band.first (hp : Band D v P) (hd : 0 ≤ D) (r : ℂ) (hb : b ≤ m) (hk : b ≤ 3*2^v) :
    ∑ l ∈ Ico v b, density P m r l ≤ D*(6*D+6)*weight v := by
  obtain ⟨C,h1,h2⟩ := hp.cover
  have hs := scale_pos v
  refine (cover_sum (v := v) h2 (by positivity) r hb).trans ?_
  have h3 : (b:ℝ)*(2*(D*scaleInv v^2))+6*scaleInv v ≤ (6*D+6)*scaleInv v := by
    have hh : (b:ℝ) ≤ 3*2^v := by exact_mod_cast hk
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hh (by positivity)) le_rfl) ?_
    unfold scaleInv
    apply le_of_eq
    field_simp
    ring
  exact (mul_le_mul h1 h3 (by positivity) (by positivity)).trans_eq (by unfold weight;ring)

lemma Band.last (hp : Band D v P) (r : ℂ) (m : ℕ) :
    ∑ l ∈ Ico (3*2^v) m, density P m r l ≤ 6*weight v := by
  have hc : Covers P P 0 := ⟨hp.unit,fun s hs => ⟨s,hs,by simp⟩⟩
  refine (cover_sum (v := 3*2^v) hc le_rfl r (le_refl m)).trans ?_
  have h1 : (P.card:ℝ) ≤ 2^(2*2^v) := by exact_mod_cast hp.size
  have h2 := scale_anti (Nat.lt_two_pow_self (n := v)).le
  have h3 := scale_pos (3*2^v)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [mul_zero,mul_zero,zero_add,mul_left_comm,cutoff_eq]
  exact mul_le_mul_of_nonneg_left (h2.trans (weighted_scale v)) (by norm_num)

lemma Band.total (hp : Band D v P) (hd : 0 ≤ D) (r : ℂ) (m : ℕ) :
    ∑ l ∈ Ico v m, density P m r l ≤ (D*(6*D+6)+6)*weight v := by
  rw [add_mul]
  have hv := Nat.lt_two_pow_self (n := v)
  rcases le_total m (3*2^v) with hm|hm
  · have hh := scale_pos v
    exact (hp.first hd r le_rfl hm).trans (le_add_of_nonneg_right (by unfold weight;positivity))
  rw [← sum_Ico_consecutive _ (by omega : v ≤ 3*2^v) hm]
  exact add_le_add (hp.first hd r hm le_rfl) (hp.last r m)
end

lemma family_budget {P : ℕ → Finset ℂ} {D : ℝ} (hd : 0 ≤ D)
    (hp : ∀ v, Band D v (P v)) : ∃ H, Budget (family P) H := by
  let B := D*(6*D+6)+6
  obtain ⟨H,hH⟩ := exists_nat_ge ((2*D+3)*2+B*8)
  refine ⟨H,fun m r => ?_⟩
  have ha (v : ℕ) : ∑ l ∈ range m, (if v ≤ l then density (P v) m r l else 0) ≤
      B*weight v := by
    have hh : (range m).filter (fun l => v ≤ l) = Ico v m := by
      ext l
      simp only [mem_filter,mem_range,mem_Ico,and_comm]
    rw [← sum_filter,hh]
    exact (hp v).total hd r m
  have hb : ∑ l ∈ range m, density (family P) m r l ≤ (H:ℝ) := by
    refine le_trans (sum_le_sum (fun l hl => band_split hd hp r (mem_range.mp hl))) ?_
    rw [sum_add_distrib,← mul_sum,sum_comm (s := range m) (t := range m)]
    apply le_trans _ hH
    refine add_le_add (mul_le_mul_of_nonneg_left (scale_range m) (by positivity)) ?_
    refine (sum_le_sum (fun v _ => ha v)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (series_bound m) (by unfold B;positivity)
  rw [sum_as_density,div_le_iff₀ (by positivity)] at hb
  exact_mod_cast hb

lemma robust_of_bands {A : Set ℕ} {P : ℕ → Finset ℂ} {D : ℝ} (hd : 0 ≤ D)
    (hp : ∀ v, Band D v (P v)) (ha : ∀ n ∈ A, ∃ v, spin n ∈ P v) :
    Robust (ticks A) := by
  obtain ⟨_,hb⟩ := family_budget hd hp
  apply robust_ticks hb _ ha
  rintro s ⟨v,hv⟩
  exact (hp v).unit s hv

/- Sizes of the sampling intervals -/

section
structure Segment (v k a L : ℕ) : Prop where
  large : 10 ≤ v
  index : k ∈ block v
  start : a < 2^k
  twice : 2^k ≤ 2*a
  short : 2*L*(v+1) ≤ a
  long : a ≤ 4*(v+1)*L

variable {v k a L : ℕ}

lemma large_scale (h : 10 ≤ v) : 8*(v+1) ≤ 2^v := by
  induction v, h using Nat.le_induction with
  | base => decide
  | succ v h ih => rw [pow_succ];omega

lemma Segment.span (h : Segment v k a L) : 2^k ≤ 2^v*L := by
  have hh := Nat.mul_le_mul_right L (large_scale h.large)
  have he : 8*(v+1)*L = 2*(4*(v+1)*L) := by ring
  have := h.twice
  have := h.long
  omega

lemma Segment.reserve (h : Segment v k a L) : 2^(v+2*(2^v/4)) ≤ L := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^v)
  rw [← pow_add]
  have hs := large_scale h.large
  have hu := (mem_Ico.mp h.index).1
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : v+(v+2*(2^v/4)) ≤ k)).trans h.span

lemma Segment.room (h : Segment v k a L) : (2^v)^2 ≤ L := by
  rw [← pow_mul]
  have hs := large_scale h.large
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : v*2 ≤ v+2*(2^v/4))).trans h.reserve

lemma Segment.inside (h : Segment v k a L) {n : ℕ} (hn : n ∈ Ico a (a+2*L)) :
    n < 2^(2*2^v) := by
  have hh := (mem_Ico.mp h.index).2
  rw [pow_succ] at hh
  have hl := h.short
  have hs := h.start
  have hu := (mem_Ico.mp hn).2
  have he : 2*L ≤ 2*L*(v+1) := Nat.le_mul_of_pos_right _ (by omega)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ 2*2^v))
  rw [pow_succ];omega
end

/- Moving by a small signed return -/

section
open Conjectures.TriangleLogSaving.WindowProof (alpha23 rem23 rem23_low)

lemma spin_norm (n : ℕ) : ‖spin n‖ = 1 := turn_norm _

lemma spin_add (a b : ℕ) : spin (a+b) = spin a * spin b := by
  unfold spin
  rw [Nat.cast_add,add_mul,turn_add]

lemma spin_mul (h q : ℕ) : spin (h*q) = turn (h*rem23 q) := by
  have hh : spin q = turn (rem23 q) := by
    have hc : (q:ℝ)*alpha23 = rem23 q + (round (q*alpha23):ℝ) := by unfold rem23;ring
    change turn (q*alpha23) = _
    rw [hc,turn_add,turn_int,mul_one]
  rw [← turn_pow,← hh]
  unfold spin
  rw [turn_pow,Nat.cast_mul,mul_assoc]

lemma walk_pos {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ∃ h : ℕ, (h:ℝ)*d ≤ 1 ∧ ‖turn (h*d)-turn x‖ ≤ 8*d := by
  let v := Int.fract x
  let h := ⌊v/d⌋₊
  have hv : 0 ≤ v := Int.fract_nonneg _
  have hl : (h:ℝ)*d ≤ v := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hr : v < ((h:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (v/d))
  refine ⟨h,hl.trans (Int.fract_lt_one _).le,?_⟩
  rw [← turn_fract x]
  refine (chord_up _ _).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  change 8 * -(↑h*d-v) ≤ 8*d
  linarith

lemma flip_distance (x y : ℝ) : ‖turn x-turn y‖ = ‖turn (-x)-turn (-y)‖ := by
  rw [chord_eq,chord_eq,show -x - -y = -(x-y) by ring,mul_neg,Real.sin_neg,mul_neg,abs_neg]

lemma walk (q : ℕ) (hq : 0 < q) (x : ℝ) :
    ∃ h : ℕ, (h:ℝ)*|rem23 q| ≤ 1 ∧ ‖spin (h*q)-turn x‖ ≤ 8*|rem23 q| := by
  have hd := pos_of_mul_pos_right (zero_lt_one.trans_le (rem23_low hq)) (by positivity)
  rcases le_total 0 (rem23 q) with h|h
  · obtain ⟨n,hn,hh⟩ := walk_pos hd x
    exact ⟨n,hn,by rw [spin_mul,← abs_of_nonneg h,abs_abs];exact hh⟩
  obtain ⟨n,hn,hh⟩ := walk_pos hd (-x)
  refine ⟨n,hn,?_⟩
  rw [spin_mul,flip_distance,← mul_neg,← abs_of_nonpos h]
  exact hh

lemma walk_anchor {q L : ℕ} (a : ℕ) (hq : 0 < q) (hl : (q:ℝ) ≤ L*|rem23 q|) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ a+L ∧ ‖spin n-1‖ ≤ 8*|rem23 q| := by
  let x := -((a:ℝ)*alpha23)
  obtain ⟨h,hh,he⟩ := walk q hq x
  have hd := pos_of_mul_pos_right (zero_lt_one.trans_le (rem23_low hq)) (by positivity)
  have hc : h*q ≤ L := by
    have hu := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) q)
    have hv : (h:ℝ)*q ≤ L := (mul_le_mul_iff_left₀ hd).mp (by linarith)
    exact_mod_cast hv
  refine ⟨a+h*q,by omega,by omega,?_⟩
  have h1 : spin a * turn x = 1 := by
    change turn (a*alpha23) * turn (-((a:ℝ)*alpha23)) = 1
    rw [← turn_add,add_neg_cancel,turn_zero]
  rw [spin_add,← h1,← mul_sub,norm_mul,spin_norm,one_mul]
  exact he
end

/- Only a short range of exceptional exponents per band -/

section
open Conjectures.TriangleLogSaving.WindowProof (alpha23 rem23 rem23_low)

lemma approx_exists (v : ℕ) : ∃ q : ℕ, 0 < q ∧ q ≤ 2^v ∧ |rem23 q| ≤ scaleInv v := by
  obtain ⟨q,hq,hl,hr⟩ := Real.exists_nat_abs_mul_sub_round_le alpha23
    (by positivity : 0 < (2:ℕ)^v)
  refine ⟨q,hq,hl,hr.trans ?_⟩
  unfold scaleInv
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

def den (v : ℕ) := (approx_exists (2*v)).choose
def errorSize (v : ℕ) := |rem23 (den v)|

lemma den_spec (v : ℕ) : 0 < den v ∧ den v ≤ (2^v)^2 ∧ errorSize v ≤ scaleInv v^2 := by
  obtain ⟨h1,h2,h3⟩ := (approx_exists (2*v)).choose_spec
  change den v ≤ 2^(2*v) at h2
  change errorSize v ≤ scaleInv (2*v) at h3
  rw [Nat.mul_comm 2 v,pow_mul] at h2
  rw [scaleInv,Nat.mul_comm 2 v,pow_mul] at h3
  exact ⟨h1,h2,by rw [scaleInv,div_pow,one_pow];exact h3⟩

def rare (v k : ℕ) :=
  scaleInv v^2 < (2:ℝ)^k * errorSize v ∧ (2:ℝ)^k * errorSize v < (2^v)^3

lemma rare_span {v k l : ℕ} (hk : rare v k) (hl : rare v l) : l < k+5*v := by
  by_contra! h
  have he : (2:ℝ)^(k+5*v) * errorSize v ≤ 2^l * errorSize v :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (abs_nonneg _)
  have he' : (2:ℝ)^(k+5*v) * errorSize v = ((2:ℝ)^k * errorSize v)*(2^v)^5 := by
    rw [pow_add,Nat.mul_comm 5 v,pow_mul];ring
  have hh : scaleInv v^2*((2:ℝ)^v)^5 = (2^v)^3 := by
    unfold scaleInv;field_simp
  rw [he'] at he
  exact (not_lt.mpr hh.ge) ((mul_lt_mul_of_pos_right hk.1 (by positivity :
    (0:ℝ) < (2^v)^5)).trans_le (he.trans hl.2.le))

variable {v k a L : ℕ}

lemma Segment.coarse (h : Segment v k a L) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ a+L ∧ ‖spin n-1‖ ≤ 32*scaleInv v := by
  obtain ⟨q,hq,hl,hr⟩ := approx_exists (v-2)
  have hv := h.large
  have he : 2^v = 2^(v-2)*4 := by
    conv_lhs => rw [show v = v-2+2 by omega,pow_add]
    rfl
  have hh : q*4^q ≤ L := by
    refine le_trans ?_ h.reserve
    rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : (q:ℝ) ≤ L*|rem23 q| := by
    calc
      _ = (q:ℝ)*1 := (mul_one _).symm
      _ ≤ (q:ℝ)*(4^q*|rem23 q|) := mul_le_mul_of_nonneg_left (rem23_low hq) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (abs_nonneg _)
  obtain ⟨n,h1,h2,h3⟩ := walk_anchor a hq hs
  have hr' : scaleInv (v-2) = 4*scaleInv v := by
    have hh' : (2:ℝ)^v = 2^(v-2)*4 := by exact_mod_cast he
    unfold scaleInv
    rw [hh'];field_simp
  exact ⟨n,h1,h2,h3.trans (by linarith)⟩
end

section
open Conjectures.TriangleLogSaving.WindowProof (alpha23 rem23 rem23_low)
variable {v k a L : ℕ}

lemma Segment.slow (h : Segment v k a L) (hs : (2:ℝ)^k * errorSize v ≤ scaleInv v^2) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ a+L ∧ ‖spin n-1‖ ≤ 8*scaleInv v^2 := by
  let q := den v
  obtain ⟨hq,hl,_⟩ := den_spec v
  let b := a/q+1
  have hb : b ≤ 2^k := Nat.succ_le_of_lt ((Nat.div_le_self a q).trans_lt h.start)
  have he : b*q = a/q*q+q := by unfold b;ring
  have hl' : a < b*q := by rw [he];exact Nat.lt_div_mul_add hq
  have hu : b*q ≤ a+L := by rw [he];exact Nat.add_le_add (Nat.div_mul_le_self _ _) (hl.trans h.room)
  refine ⟨b*q,hl'.le,hu,?_⟩
  rw [spin_mul,← turn_zero]
  refine (chord_up _ _).trans ?_
  rw [sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast hb : (b:ℝ) ≤ 2^k) (abs_nonneg _)).trans hs) (by norm_num)

lemma Segment.fast (h : Segment v k a L) (hs : ((2:ℝ)^v)^3 ≤ 2^k * errorSize v) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ a+L ∧ ‖spin n-1‖ ≤ 8*scaleInv v^2 := by
  obtain ⟨hq,hl,hr⟩ := den_spec v
  have he : (den v:ℝ) ≤ L*errorSize v := by
    refine le_trans (by exact_mod_cast hl : (den v:ℝ) ≤ (2^v)^2) ?_
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^v)
    have hh : (2:ℝ)^k ≤ 2^v*L := by exact_mod_cast h.span
    rw [← pow_succ',← mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
  obtain ⟨n,h1,h2,h3⟩ := walk_anchor a hq he
  exact ⟨n,h1,h2,h3.trans (mul_le_mul_of_nonneg_left hr (by norm_num))⟩

lemma Segment.anchor (h : Segment v k a L) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ a+L ∧ ‖spin n-1‖ ≤ 32*scaleInv v ∧
        (¬ rare v k → ‖spin n-1‖ ≤ 8*scaleInv v^2) := by
  by_cases hr : rare v k
  · obtain ⟨n,h1,h2,h3⟩ := h.coarse
    exact ⟨n,h1,h2,h3,fun e => False.elim (e hr)⟩
  have hh : ∃ n : ℕ, a ≤ n ∧ n ≤ a+L ∧ ‖spin n-1‖ ≤ 8*scaleInv v^2 := by
    rcases le_or_gt ((2:ℝ)^k * errorSize v) (scaleInv v^2) with hs|hs
    · exact h.slow hs
    exact h.fast (le_of_not_gt (fun e => hr ⟨hs,e⟩))
  obtain ⟨n,h1,h2,h3⟩ := hh
  have h4 : scaleInv v ≤ 1 := (scale_anti (Nat.zero_le v)).trans_eq (by simp [scaleInv])
  exact ⟨n,h1,h2,h3.trans (by nlinarith [scale_pos v]),fun _ => h3⟩
end

/- Translating the most populated cell of a partition -/

def bucket (B n : ℕ) := ⌊(B:ℝ)*Int.fract (n*Conjectures.Cuts.UH09.slope)⌋₊

lemma bucket_mem {B : ℕ} (hb : 0 < B) (n : ℕ) : bucket B n ∈ range B := by
  apply mem_range.mpr
  rw [bucket,Nat.floor_lt (by exact mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
  exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)

lemma bucket_span {B n m : ℕ} (hb : 0 < B) (h : bucket B n = bucket B m) :
    ‖spin n-spin m‖ ≤ 8/(B:ℝ) := by
  let f := fun i : ℕ => Int.fract (i*Conjectures.Cuts.UH09.slope)
  have he (i : ℕ) : spin i = turn (f i) := (turn_fract _).symm
  have hl (i : ℕ) : (bucket B i:ℝ) ≤ B*f i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
  have hr (i : ℕ) : (B:ℝ)*f i < (bucket B i:ℝ)+1 := Nat.lt_floor_add_one _
  rw [he,he m]
  refine (chord_up _ _).trans ?_
  have h1 := hl n
  have h2 := hr n
  rw [h] at h1 h2
  rw [div_eq_mul_one_div, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<8),abs_le]
  constructor
  · rw [neg_le,le_div_iff₀ (by positivity)];linarith [hr m]
  · rw [le_div_iff₀ (by positivity)];linarith [hl m]

lemma bucket_set {B L n : ℕ} (hb : 0 < B) (h : B*n ≤ L) :
    ∃ T : Finset ℕ, T.card = n ∧ T ⊆ range L ∧
        ∀ x ∈ T, ∀ y ∈ T, ‖spin x-spin y‖ ≤ 8/(B:ℝ) := by
  obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := range L) (t := range B) (f := bucket B) (n := n)
    (fun x _ => bucket_mem hb x) (nonempty_range_iff.mpr hb.ne') (by simpa using h)
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hi
  refine ⟨T,he,ht.trans (filter_subset _ _),fun x hx y hy => bucket_span hb ?_⟩
  exact (mem_filter.mp (ht hx)).2.trans (mem_filter.mp (ht hy)).2.symm

lemma translate_set {B L n : ℕ} (a : ℕ) (hb : 0 < B) (h : B*n ≤ L) :
    ∃ T : Finset ℕ, T.card = n ∧ T ⊆ Ico a (a+L) ∧
        ∀ x ∈ T, ‖spin x-spin a‖ ≤ 8/(B:ℝ) := by
  obtain ⟨T,ht,hr,he⟩ := bucket_set hb h
  rcases T.eq_empty_or_nonempty with h0|hne
  · subst T;exact ⟨∅,ht,empty_subset _,by simp⟩
  let y := T.min' hne
  let f := fun x => a+(x-y)
  have hy : ∀ x ∈ T, y ≤ x := fun x hx => T.min'_le x hx
  have hf : Set.InjOn f T := by
    intro x hx z hz h'
    have h1 := hy x hx
    have h2 := hy z hz
    unfold f at h'
    omega
  refine ⟨T.image f,(card_image_of_injOn hf).trans ht,?_,?_⟩
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hu := mem_range.mp (hr hx)
    exact mem_Ico.mpr (by unfold f;omega)
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  have h1 := he x hx y (T.min'_mem hne)
  have h2 : spin (x-y)*spin y = spin x := by rw [← spin_add,Nat.sub_add_cancel (hy x hx)]
  have h3 : ‖spin (x-y)-1‖ = ‖spin x-spin y‖ := by
    rw [← h2,← sub_one_mul,norm_mul,spin_norm,mul_one]
  rw [show f x = a+(x-y) by rfl,spin_add,← mul_sub_one,norm_mul,spin_norm,one_mul,h3]
  exact h1

/- How many indices to take in each interval -/

def target (x : ℝ) := x/(Real.log x)^2
def quota (x : ℝ) := ⌊target x⌋₊

lemma target_step {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*x)
    (hl : 3 ≤ Real.log x) : target x ≤ target y ∧
        target y ≤ target x + (y-x)/(Real.log x)^2 := by
  have hp := hx.trans_le hxy
  have h1 := Real.log_le_log hx hxy
  have h2 := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at h2
  have h3 : Real.log y + Real.log x ≤ (Real.log x)^2 := by
    have hu : Real.log y ≤ Real.log x+1 := by
      apply le_of_mul_le_mul_right _ hx
      linarith
    nlinarith
  have h4 : 0 < Real.log x := by linarith
  have h5 := h4.trans_le h1
  unfold target
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.log y + Real.log x)
    have he := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hxy)
    linarith
  rw [← add_div,show x+(y-x) = y by ring]
  exact div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_left₀ h4.le h1 _)

lemma quota_step {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*x)
    (hl : 3 ≤ Real.log x) : quota x ≤ quota y ∧
        ((quota y-quota x:ℕ):ℝ) ≤ (y-x)/(Real.log x)^2+1 := by
  obtain ⟨hl',hu⟩ := target_step hx hxy hy hl
  have he : quota x ≤ quota y := Nat.floor_mono hl'
  refine ⟨he,?_⟩
  rw [Nat.cast_sub he]
  have h1 : (quota y:ℝ) ≤ target y :=
    Nat.floor_le (div_nonneg (hx.le.trans hxy) (sq_nonneg _))
  have h2 : target x < (quota x:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

def speed := 2*Real.pi/Real.log 2

lemma speed_limits : 2 ≤ speed ∧ speed ≤ 16 := by
  have hl := log_two_lb
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold speed
  rw [le_div_iff₀ (by linarith),div_le_iff₀ (by linarith)]
  constructor <;> linarith [Real.pi_gt_three,Real.pi_lt_four]

lemma time_eq (t : ℝ) : time t = t*speed := by unfold time speed;ring

section
def want (a : ℕ) := quota (time a)
def bins (v : ℕ) := 2^(2*v-10)

lemma bins_eq {v : ℕ} (h : 10 ≤ v) : 1024*bins v = (2^v)^2 := by
  unfold bins
  rw [show (1024:ℕ) = 2^10 by decide,← pow_add,← pow_mul]
  congr 1;omega

lemma bins_real {v : ℕ} (h : 10 ≤ v) : 1024*(bins v:ℝ) = (2^v)^2 := by
  exact_mod_cast bins_eq h

variable {v k a L : ℕ}

lemma Segment.lower (h : Segment v k a L) : (2:ℝ)^v/2 ≤ Real.log (time a) := by
  have hh : (2:ℝ)^k ≤ 2*a := by exact_mod_cast h.twice
  have ht : (2:ℝ)^k ≤ time a := by
    rw [time_eq,mul_comm (a:ℝ)]
    exact hh.trans (mul_le_mul_of_nonneg_right speed_limits.1 (by positivity))
  have hl := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at hl
  have hv : (2:ℝ)^v ≤ k := by exact_mod_cast (mem_Ico.mp h.index).1
  linarith [mul_le_mul_of_nonneg_left log_two_lb (Nat.cast_nonneg (α := ℝ) k)]

lemma Segment.demand (h : Segment v k a L) :
    want a ≤ want (a+2*L) ∧ bins v * (want (a+2*L)-want a) ≤ L := by
  have h1 : (2:ℝ)^v ≥ 8*((v:ℝ)+1) := by exact_mod_cast large_scale h.large
  have ht : 3 ≤ Real.log (time a) := by linarith [h.lower,Nat.cast_nonneg (α := ℝ) v]
  have ha : 0 < (a:ℝ) := by
    have hu := h.twice
    have hp : 0 < (2:ℕ)^k := by positivity
    exact_mod_cast (by omega : 0 < a)
  have hc : 2*L ≤ a := (Nat.le_mul_of_pos_right _ (by omega : 0 < v+1)).trans h.short
  have hc' : (2:ℝ)*L ≤ a := by exact_mod_cast hc
  have hs : 0 < speed := by linarith [speed_limits.1]
  have he : time ↑(a+2*L) = time a + 2*L*speed := by
    rw [time_eq,time_eq];push_cast;ring
  have hh : 0 < time a := by rw [time_eq];positivity
  have hu : time ↑(a+2*L) ≤ 2*time a := by
    rw [he,time_eq]
    linarith [mul_le_mul_of_nonneg_right hc' hs.le]
  obtain ⟨hl,hd⟩ := quota_step hh (by rw [he];exact le_add_of_nonneg_right (by positivity)
    : time a ≤ time ↑(a+2*L)) hu ht
  refine ⟨hl,?_⟩
  let d := want (a+2*L)-want a
  change (d:ℝ) ≤ _ at hd
  rw [he,add_sub_cancel_left] at hd
  have hg : (d:ℝ) ≤ 2*L*16/(((2:ℝ)^v)/2)^2+1 := by
    refine hd.trans (add_le_add (div_le_div₀ (by positivity) ?_ (by positivity)
      (pow_le_pow_left₀ (by positivity) h.lower 2)) le_rfl)
    exact mul_le_mul_of_nonneg_left speed_limits.2 (by positivity)
  have hm : ((2:ℝ)^v)^2 ≤ L := by exact_mod_cast h.room
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)] at hg
  have hb := congrArg (fun x : ℝ => x*d) (bins_real h.large)
  have hd' : (bins v:ℝ)*d ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) L]
  exact_mod_cast hd'
end

lemma bins_width {v : ℕ} (h : 10 ≤ v) : 8/(bins v:ℝ) = 8192*scaleInv v^2 := by
  have hb : (0:ℝ) < bins v := by unfold bins; positivity
  unfold scaleInv
  rw [div_pow,one_pow,← bins_real h]
  field_simp
  ring

structure Chosen (v k a L : ℕ) (T : Finset ℕ) (c : ℂ) : Prop where
  inside : T ⊆ Ico a (a+2*L)
  card : T.card + want a = want (a+2*L)
  unit : ‖c‖ = 1
  near : ∀ n ∈ T, ‖spin n-1‖ ≤ 10000*scaleInv v
  close : ∀ n ∈ T, ‖spin n-c‖ ≤ 10000*scaleInv v^2
  common : ¬ rare v k → c = 1

lemma Segment.choose_set {v k a L : ℕ} (h : Segment v k a L) :
    ∃ T : Finset ℕ, ∃ c : ℂ, Chosen v k a L T c := by
  obtain ⟨b,hb,hb',hs,ht⟩ := h.anchor
  obtain ⟨T,he,hu,hh⟩ := translate_set b (by unfold bins;positivity : 0 < bins v) h.demand.2
  have hp := scale_pos v
  have hp' : scaleInv v ≤ 1 := (scale_anti (Nat.zero_le v)).trans_eq (by simp [scaleInv])
  have hm (n : ℕ) (hn : n ∈ T) : ‖spin n-spin b‖ ≤ 8192*scaleInv v^2 :=
    (hh n hn).trans_eq (bins_width h.large)
  refine ⟨T,if rare v k then spin b else 1,?_,?_,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Ico.mp (hu hn)
    exact mem_Ico.mpr (by omega)
  · rw [he,Nat.sub_add_cancel h.demand.1]
  · split <;> simp [spin_norm]
  · intro n hn
    refine (norm_sub_le_norm_sub_add_norm_sub _ (spin b) _).trans ?_
    nlinarith [hm n hn]
  · intro n hn
    split
    · nlinarith [hm n hn]
    next e =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (spin b) _).trans ?_
      nlinarith [hm n hn,ht e]
  · exact fun e => ite_eq_right e

/- An increasing partition of the tail -/

def width (a : ℕ) := Nat.log 2 a + 1
def bandNo (a : ℕ) := Nat.log 2 (width a)
def halfLen (a : ℕ) := a / (2*(bandNo a+1))

lemma eventually_segment {a : ℕ} (ha : 2^(2^10) ≤ a) :
    Segment (bandNo a) (width a) a (halfLen a) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hw : 2^10 ≤ width a := Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide) ha)
  have hv : 10 ≤ bandNo a := Nat.le_log_of_pow_le (by decide) hw
  have hb : width a ∈ block (bandNo a) := mem_block (Nat.succ_pos _)
  have hs : 2^width a ≤ 2*a := by
    rw [width,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ ha0.ne')
  have hh : 2*(bandNo a+1) ≤ a := by
    have := large_scale hv
    have := (mem_Ico.mp hb).1
    have := Nat.lt_two_pow_self (n := width a)
    omega
  have hl : 1 ≤ halfLen a := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*(bandNo a+1))).mpr
    (by simpa using hh)
  refine ⟨hv,hb,Nat.lt_pow_succ_log_self (by decide) _,hs,?_,?_⟩
  · have he : 2*halfLen a*(bandNo a+1) = halfLen a*(2*(bandNo a+1)) := by ring
    rw [he];exact Nat.div_mul_le_self _ _
  · have he : a < halfLen a*(2*(bandNo a+1))+2*(bandNo a+1) := Nat.lt_div_mul_add (by positivity)
    have hu := Nat.mul_le_mul_right (2*(bandNo a+1)) hl
    nlinarith

def places : ℕ → ℕ := Nat.rec (2^(2^10)) (fun _ a => a+2*halfLen a)

lemma places_next (t : ℕ) : places (t+1) = places t+2*halfLen (places t) := rfl

lemma places_ge (t : ℕ) : 2^(2^10) ≤ places t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [places_next];exact ih.trans (Nat.le_add_right _ _)

lemma places_segment (t : ℕ) :
    Segment (bandNo (places t)) (width (places t)) (places t) (halfLen (places t)) :=
  eventually_segment (places_ge t)

lemma places_mono : StrictMono places := by
  apply strictMono_nat_of_lt_succ
  intro t
  have h : 0 < halfLen (places t) := lt_of_lt_of_le (by positivity) (places_segment t).room
  rw [places_next];omega

/- Counting the exceptional centers -/

def row (t : ℕ) := width (places t)
def groupNo (t : ℕ) := bandNo (places t)

lemma row_mono : Monotone row := fun _ _ h =>
  Nat.succ_le_succ (Nat.log_mono_right (places_mono.monotone h))

lemma place_growth {i j k v : ℕ} (h : i ≤ j) (hi : row i = k) (hj : row j = k)
    (hv : Nat.log 2 k = v) :
    (j-i)*2^k + 4*(v+1)*places i ≤ 4*(v+1)*places j := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have he : row j = k := le_antisymm ((row_mono (Nat.le_succ j)).trans_eq hj)
      (hi.symm.trans_le (row_mono hij))
    have hg : groupNo j = v := by
      change Nat.log 2 (row j) = _
      rw [he,hv]
    have hs : Segment v k (places j) (halfLen (places j)) := by
      rw [← hg,← he];exact places_segment j
    have hu := ih he
    have ht := hs.twice
    have hl := hs.long
    rw [places_next,show j+1-i = j-i+1 by omega,add_mul,one_mul]
    linarith

lemma place_span {i j v : ℕ} (h : row i = row j) (hv : groupNo i = v) :
    j < i + 4*(v+1) := by
  by_cases hij : i ≤ j
  · have hh := place_growth hij rfl h.symm (show Nat.log 2 (row i) = v from hv)
    have hu : places j < 2^row i := by rw [h];exact (places_segment j).start
    have ht : (j-i)*2^row i < 4*(v+1)*2^row i := by
      exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans hh) (Nat.mul_lt_mul_of_pos_left hu (by positivity))
    have he := Nat.lt_of_mul_lt_mul_right ht
    omega
  omega

lemma spread_count {s : Finset ℕ} {d : ℕ} (h : ∀ i ∈ s, ∀ j ∈ s, j < i+d) :
    s.card ≤ d := by
  rcases s.eq_empty_or_nonempty with h0|hs
  · simp [h0]
  have hh : s ⊆ Ico (s.min' hs) (s.min' hs+d) := fun j hj =>
    mem_Ico.mpr ⟨s.min'_le j hj,h _ (s.min'_mem hs) _ hj⟩
  exact (card_le_card hh).trans_eq (by rw [Nat.card_Ico];omega)

lemma rare_count {s : Finset ℕ} {v : ℕ}
    (h : ∀ t ∈ s, groupNo t = v ∧ rare v (row t)) :
    s.card ≤ 5*v*(4*(v+1)) := by
  let f := fun k => s.filter (fun t => row t = k)
  have he : s ⊆ (s.image row).biUnion f := fun t ht =>
    mem_biUnion.mpr ⟨row t,mem_image_of_mem _ ht,mem_filter.mpr ⟨ht,rfl⟩⟩
  have hh : (s.image row).card ≤ 5*v := by
    refine spread_count ?_
    rintro _ hx _ hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact rare_span (h _ hi).2 (h _ hj).2
  have hu (k : ℕ) : (f k).card ≤ 4*(v+1) := by
    refine spread_count ?_
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact place_span (hi'.trans (mem_filter.mp hj).2.symm) (h _ hi).1
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun k _ => hu k)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hh

/- The selected phases satisfy the covering bounds -/

section
def selected (T : ℕ → Finset ℕ) : Set ℕ := {n | ∃ t, n ∈ T t}

def layers (T : ℕ → Finset ℕ) (v : ℕ) :=
  ((range (2^(2*2^v))).filter (fun n => ∃ t, groupNo t = v ∧ n ∈ T t)).image spin

def chosenAll (T : ℕ → Finset ℕ) (c : ℕ → ℂ) :=
  ∀ t, Chosen (groupNo t) (row t) (places t) (halfLen (places t)) (T t) (c t)

lemma chosen_exists : ∃ T c, chosenAll T c := by
  choose T c h using fun t => (places_segment t).choose_set
  exact ⟨T,c,h⟩

variable {T : ℕ → Finset ℕ} {c : ℕ → ℂ}

lemma chosenAll.band (hc : chosenAll T c) (v : ℕ) : Band 10000 v (layers T v) := by
  let I := (range (2^(2*2^v))).filter (fun t => groupNo t = v ∧ rare v (row t))
  let C := insert (1:ℂ) (I.image c)
  have he : I.card ≤ 5*v*(4*(v+1)) := rare_count (fun _ ht => (mem_filter.mp ht).2)
  have hh : C.card ≤ 5*v*(4*(v+1))+1 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans he) _)
  have hu : (C.card:ℝ) ≤ 10000*((v:ℝ)^2+1) := by
    have hh' : (C.card:ℝ) ≤ 5*v*(4*(v+1))+1 := by exact_mod_cast hh
    nlinarith [sq_nonneg ((v:ℝ)-1)]
  refine ⟨?_,?_,?_,C,hu,?_,?_⟩
  · intro s hs
    obtain ⟨n,_,rfl⟩ := mem_image.mp hs
    exact spin_norm _
  · exact card_image_le.trans ((card_filter_le _ _).trans_eq (card_range _))
  · intro s hs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    obtain ⟨_,t,hv,ht⟩ := mem_filter.mp hn
    rw [← hv]
    exact (hc t).near n ht
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact norm_one
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact (hc t).unit
  · intro s hs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    obtain ⟨hl,t,hv,ht⟩ := mem_filter.mp hn
    refine ⟨c t,?_,by rw [← hv];exact (hc t).close n ht⟩
    by_cases hr : rare v (row t)
    · have h1 := (mem_Ico.mp ((hc t).inside ht)).1
      have h2 := places_mono.id_le t
      have h3 := mem_range.mp hl
      exact mem_insert_of_mem (mem_image_of_mem c (mem_filter.mpr ⟨mem_range.mpr (h2.trans_lt (h1.trans_lt h3)),hv,hr⟩))
    · rw [(hc t).common (by rw [hv];exact hr)]
      exact mem_insert_self _ _

lemma chosenAll.robust (hc : chosenAll T c) : Robust (ticks (selected T)) := by
  apply robust_of_bands (by norm_num : (0:ℝ) ≤ 10000) hc.band
  rintro n ⟨t,ht⟩
  have hh := (places_segment t).inside ((hc t).inside ht)
  exact ⟨groupNo t,mem_image_of_mem spin (mem_filter.mpr ⟨mem_range.mpr hh,t,rfl,ht⟩)⟩
end

def tick (n : ℕ) := idx n

lemma time_gap {n m : ℕ} (h : n < m) : time n+2 ≤ time m := by
  have hh : (n:ℝ)+1 ≤ m := by exact_mod_cast h
  have hs := speed_limits.1
  rw [time_eq,time_eq]
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ speed by linarith)]

lemma tick_mono : StrictMono tick := by
  intro i j hij
  have hu : (tick i:ℝ) ≤ time i := Nat.floor_le (time_nonneg (by positivity))
  have hl : time j < (tick j:ℝ)+1 := Nat.lt_floor_add_one _
  exact_mod_cast (show (tick i:ℝ) < tick j by linarith [time_gap hij])

def beforeSet (A : Set ℕ) (n : ℕ) := (range n).filter (fun j => j ∈ A)

lemma before_lower {A : Set ℕ} (ha : 0 ∉ A) {x : ℝ} {a : ℕ} (h : time a ≤ x) :
    (beforeSet A a).card ≤ count (ticks A) x := by
  rw [← card_image_of_injective _ tick_mono.injective]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have ht := time_gap (mem_range.mp hj)
  have he : 0 < j := Nat.pos_of_ne_zero (fun e => ha (e ▸ hj'))
  have hu : 1 ≤ tick j := (Nat.zero_le _).trans_lt (tick_mono he)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hu,Nat.floor_mono (by linarith : time j ≤ x)⟩,j,hj',rfl⟩

lemma before_upper {A : Set ℕ} {a : ℕ} {x : ℝ} (h : x < time a) :
    count (ticks A) x ≤ (beforeSet A a).card+1 := by
  have hh : (insert (tick a) ((beforeSet A a).image tick)).card ≤ (beforeSet A a).card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  refine (card_le_card ?_).trans hh
  intro j hj
  obtain ⟨hj,n,hn,rfl⟩ := mem_filter.mp hj
  have ht : tick n ≤ tick a := (mem_Icc.mp hj).2.trans (Nat.floor_mono h.le)
  rcases (tick_mono.le_iff_le.mp ht).eq_or_lt with he|he
  · subst n;exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_image_of_mem tick (mem_filter.mpr ⟨mem_range.mpr he,hn⟩))

/- Telescoping the endpoint counts -/

section
variable {T : ℕ → Finset ℕ} {c : ℕ → ℂ}

lemma chosenAll.bounds (hc : chosenAll T c) {n t : ℕ} (hn : n ∈ T t) :
    places t ≤ n ∧ n < places (t+1) := by
  rw [places_next]
  exact mem_Ico.mp ((hc t).inside hn)

lemma chosenAll.above (hc : chosenAll T c) {n : ℕ} (hn : n ∈ selected T) :
    places 0 ≤ n := by
  obtain ⟨t,ht⟩ := hn
  exact (places_mono.monotone (Nat.zero_le t)).trans (hc.bounds ht).1

lemma chosenAll.zero (hc : chosenAll T c) : 0 ∉ selected T := by
  have hp : 0 < places 0 := lt_of_lt_of_le (by positivity) (places_ge 0)
  exact fun h => hp.not_ge (hc.above h)

lemma chosenAll.no_tick_zero (hc : chosenAll T c) : 0 ∉ ticks (selected T) := by
  rintro ⟨n,hn,he⟩
  have hh : 0 < n := Nat.pos_of_ne_zero (fun e => hc.zero (e ▸ hn))
  have hl : 0 < tick n := (Nat.zero_le _).trans_lt (tick_mono hh)
  exact hl.ne' he

lemma chosenAll.exact_count (hc : chosenAll T c) (t : ℕ) :
    (beforeSet (selected T) (places t)).card + want (places 0) = want (places t) := by
  induction t with
  | zero =>
    have he : beforeSet (selected T) (places 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hl,hu⟩ := mem_filter.mp hn
      exact (mem_range.mp hl).not_ge (hc.above hu)
    rw [he,card_empty,zero_add]
  | succ t ih =>
    have hd : Disjoint (beforeSet (selected T) (places t)) (T t) := by
      exact disjoint_left.mpr fun _ hn ht => (mem_range.mp (mem_filter.mp hn).1).not_ge (hc.bounds ht).1
    have he : beforeSet (selected T) (places (t+1)) = beforeSet (selected T) (places t) ∪ T t := by
      ext n
      simp only [beforeSet,mem_filter,mem_range,mem_union]
      constructor
      · rintro ⟨hl,i,hi⟩
        rcases lt_trichotomy i t with hu|rfl|hu
        · exact Or.inl ⟨(hc.bounds hi).2.trans_le (places_mono.monotone hu),i,hi⟩
        · exact Or.inr hi
        · exact False.elim (hl.not_ge ((places_mono.monotone hu).trans (hc.bounds hi).1))
      · rintro (⟨hl,hr⟩|hn)
        · exact ⟨hl.trans (places_mono (Nat.lt_succ_self _)),hr⟩
        exact ⟨(hc.bounds hn).2,t,hn⟩
    rw [he,card_union_of_disjoint hd,places_next]
    have := (hc t).card
    omega
end

/- The relative width tends to zero -/

def endpoint (t : ℕ) := time (places t)

lemma endpoint_gt (t : ℕ) : 1 < endpoint t := by
  have hh : 1 ≤ places t := (show 1 ≤ (2:ℕ)^(2^10) from one_le_pow₀ (by decide)).trans (places_ge t)
  have he : (1:ℝ) ≤ places t := by exact_mod_cast hh
  rw [endpoint,time_eq]
  nlinarith [speed_limits.1]

lemma endpoint_top : Tendsto endpoint atTop atTop := by
  refine tendsto_atTop_mono (f := fun t : ℕ => (t:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro t
  have hh : (t:ℝ) ≤ places t := by exact_mod_cast places_mono.id_le t
  rw [endpoint,time_eq]
  exact hh.trans (le_mul_of_one_le_right (by positivity) (by linarith [speed_limits.1]))

lemma group_top : Tendsto groupNo atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (2^(2^n):ℕ)] with t ht
  exact Nat.le_log_of_pow_le (by decide)
    (Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide) (ht.trans (places_mono.id_le t))))

lemma endpoint_close {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in atTop, endpoint (t+1) ≤ (1+δ)*endpoint t := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/δ)
  filter_upwards [group_top.eventually (eventually_ge_atTop n)] with t ht
  have hh : (1:ℝ) ≤ δ*((groupNo t:ℝ)+1) := by
    have he := hn.trans (Nat.cast_le.mpr ht)
    rw [div_le_iff₀ hd] at he
    linarith
  have hs : (2:ℝ)*halfLen (places t)*(groupNo t+1:ℝ) ≤ places t := by
    exact_mod_cast (places_segment t).short
  have he : (2:ℝ)*halfLen (places t) ≤ δ*places t := by
    linarith [mul_le_mul_of_nonneg_left hs hd.le,mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (2:ℝ)*halfLen (places t))]
  rw [endpoint,endpoint,places_next,time_eq,time_eq,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [speed_limits.1])

lemma lower_log {x T C d : ℝ} (hx : 1 < x) (ht : x ≤ T)
    (hl : (quota x:ℝ) ≤ C+d) :
    x ≤ (C+d+1)*(Real.log T)^2 := by
  have hp := Real.log_pos hx
  have hu : target x < (quota x:ℝ)+1 := Nat.lt_floor_add_one _
  rw [target,div_lt_iff₀ (by positivity)] at hu
  exact hu.le.trans (mul_le_mul (by linarith)
    (pow_le_pow_left₀ hp.le (Real.log_le_log (by linarith) ht) 2)
    (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (quota x)]))

lemma upper_log {T y C : ℝ} (ht : 1 < T) (hy : T ≤ y) (hu : C ≤ (quota y:ℝ)+1) :
    (C-1)*(Real.log T)^2 ≤ y := by
  have hp := Real.log_pos (ht.trans_le hy)
  have he : (quota y:ℝ) ≤ y/(Real.log y)^2 := Nat.floor_le (div_nonneg (by linarith) (sq_nonneg _))
  rw [le_div_iff₀ (by positivity)] at he
  exact (mul_le_mul (by linarith : C-1 ≤ (quota y:ℝ))
    (pow_le_pow_left₀ (Real.log_pos ht).le (Real.log_le_log (by linarith) hy) 2)
    (sq_nonneg _) (Nat.cast_nonneg _)).trans he

lemma law_from_bounds {E : Set ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hl : ∀ t T, endpoint t ≤ T → (quota (endpoint t):ℝ) ≤ count E T+d)
    (hu : ∀ t T, T < endpoint t → (count E T:ℝ) ≤ quota (endpoint t)+1) : law E := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.1 (endpoint_close (by linarith : 0 < ε/2))
  have hz : Tendsto (fun T : ℝ => (d+1)*((Real.log T)^2/T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul (d+1)
  filter_upwards [eventually_ge_atTop (endpoint n),hz.eventually (gt_mem_nhds
    (by linarith : 0 < ε/2))] with T ht he
  obtain ⟨t,ht',hx,hy⟩ := endpoint_top.exists_le_lt_succ ht
  have h1 := (endpoint_gt t).trans_le hx
  have ht0 : 0 < T := by linarith
  have h2 := lower_log (endpoint_gt t) hx (hl _ _ hx)
  have h3 := upper_log h1 hy.le (hu _ _ hy)
  have h4 := hn t ht'
  change (d+1)*((Real.log T)^2/T) < ε/2 at he
  rw [← mul_div_assoc,div_lt_iff₀ ht0] at he
  have hh := mul_le_mul_of_nonneg_left hx hε.le
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ ht0,sub_lt_iff_lt_add,div_lt_iff₀ ht0]
  constructor <;> linarith [mul_nonneg hd (sq_nonneg (Real.log T))]

/- Finding a replaceable entry in every sufficiently large block -/

lemma growing {E : Set ℕ} (he : law E) :
    ∀ᶠ T : ℝ in atTop, count E T < count E (3/2*T) := by
  unfold law at he
  have hh : Tendsto (fun T : ℝ => 3/2*T) atTop atTop :=
    tendsto_atTop_mono' atTop (f₁ := fun x : ℝ => x) (f₂ := fun x : ℝ => 3/2*x)
      (by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx;change x ≤ 3/2*x;linarith) tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (10:ℝ)),he.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 11/10)),
      (he.comp hh).eventually (lt_mem_nhds (by norm_num : (9:ℝ)/10 < 1))] with T ht hl h1 h2
  have hp : 0 < T := by linarith
  change 10 ≤ Real.log T at hl
  change (count E T:ℝ)*(Real.log T)^2/T < 11/10 at h1
  change 9/10 < (count E (3/2*T):ℝ)*(Real.log (3/2*T))^2/(3/2*T) at h2
  rw [div_lt_iff₀ hp] at h1
  rw [lt_div_iff₀ (by positivity)] at h2
  have hg : (Real.log (3/2*T))^2 ≤ (121/100)*(Real.log T)^2 := by
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
    have hs := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)
    rw [Real.log_mul (by norm_num) hp.ne']
    refine (pow_le_pow_left₀ (by linarith)
      (by linarith : Real.log (3/2)+Real.log T ≤ 11/10*Real.log T) 2).trans_eq ?_
    ring
  by_contra! h
  have hc : (count E (3/2*T):ℝ) ≤ count E T := by exact_mod_cast h
  have hd := mul_le_mul hc hg (sq_nonneg _) (Nat.cast_nonneg _)
  linarith

lemma law_blocks {E : Set ℕ} (he : law E) : ∃ K : ℕ, ∀ k ≥ K, (part E k).Nonempty := by
  have hh : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply eventually_atTop.1
  filter_upwards [hh.eventually (growing he)] with k hk
  by_contra h
  refine hk.not_ge (card_le_card ?_)
  intro n hn
  obtain ⟨hl,hu⟩ := mem_filter.mp hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp hl
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,?_⟩,hu⟩
  have hs : n < 2^(k+1) := by
    have hd : (n:ℝ) ≤ 3/2*2^k :=
      (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
    have ht : (n:ℝ) < 2^(k+1) := by rw [pow_succ];linarith [(by positivity : 0 < (2:ℝ)^k)]
    exact_mod_cast ht
  apply Nat.le_floor
  by_contra! h3
  have hr : 2^k < n := by exact_mod_cast h3
  exact h ⟨n,mem_part.mpr ⟨mem_Ico.mpr ⟨hr.le,hs⟩,hu⟩⟩

lemma chosenAll.frequency {T : ℕ → Finset ℕ} {c : ℕ → ℂ} (hc : chosenAll T c) :
    law (ticks (selected T)) := by
  apply law_from_bounds (Nat.cast_nonneg (α := ℝ) (want (places 0)))
  · intro t x hx
    have hh := before_lower hc.zero hx
    have he := hc.exact_count t
    change (want (places t):ℝ) ≤ _
    rw [← he,Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr hh) le_rfl
  · intro t x hx
    have hh := before_upper (A := selected T) hx
    have he := hc.exact_count t
    have hu : count (ticks (selected T)) x ≤ want (places t)+1 := by omega
    exact_mod_cast hu

lemma both_sets : ∃ E F : Set ℕ, 0 ∉ E ∧ 0 ∉ F ∧ law E ∧ law F ∧
    (∀ k, (part E k).card = (part F k).card) ∧
    (∀ T : ℝ, 2 ≤ T → (count (changeSet E F) T:ℝ) ≤ 8*Real.log T) ∧ Robust E ∧ Fragile F := by
  obtain ⟨T,c,hc⟩ := chosen_exists
  obtain ⟨_,hk⟩ := law_blocks hc.frequency
  obtain ⟨F,h0,hf,hs,hh,hb⟩ := paired hc.frequency hk
  exact ⟨_,F,hc.no_tick_zero,h0,hc.frequency,hf,hs,hh,hc.robust,hb⟩

end Conjectures.TriangleLogSaving.DyadicHeights
end

theorem Conjectures.TriangleLogSaving.Uh02 : (open scoped Classical in
let S := fun N : ℕ => (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
 (fun t => 2^t.1 * 3^t.2 ≤ N)
let prob := fun (N : ℕ) (u : ℕ × ℕ → ℝ) => (∀ t ∈ S N, 0 ≤ u t) ∧
 (∑ t ∈ S N, u t) = 1
let R := fun (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) =>
 sSup ((fun x : ℝ => ‖∑ t ∈ S N, (u t : ℂ)*z^t.1*w^t.2 *
 Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2))‖) '' Set.Icc 0 1)
let count := fun (E : Set ℕ) (T : ℝ) => ((Finset.Icc 1 ⌊T⌋₊).filter (fun n => n ∈ E)).card
let law := fun E => Filter.Tendsto
 (fun T : ℝ => (count E T:ℝ)*(Real.log T)^2/T) Filter.atTop (nhds 1)
∃ E F : Set ℕ, 0 ∉ E ∧ 0 ∉ F ∧ law E ∧ law F ∧
 (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
   let J : Finset ℕ := Finset.Ico (2^k) (2^(k+1))
   (J.filter (fun j => j ∈ E)).card = (J.filter (fun j => j ∈ F)).card) ∧
 (∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
  (count ((E \ F) ∪ (F \ E)) T:ℝ) ≤ C*Real.log T) ∧
 (∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ u, prob N u → ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧
  ∀ j ∈ E, (N:ℝ)^(-A) ≤ R N u j z w) ∧
 (∀ A : ℝ, 0 < A → ∀ N₀ : ℕ, ∃ N : ℕ, 2 ≤ N ∧ N₀ ≤ N ∧ ∃ u, prob N u ∧ ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
  ∃ j ∈ F, j ≤ N^3 ∧ R N u j z w < (N:ℝ)^(-A))) := by
  intro S prob R count law
  obtain ⟨E,F,h1,h2,h3,h4,h5,h6,h7,h8⟩ :=
    Conjectures.TriangleLogSaving.DyadicHeights.both_sets
  exact ⟨E,F,h1,h2,h3,h4,⟨0,fun k _ => h5 k⟩,
    ⟨8,2,by norm_num,le_rfl,h6⟩,h7,h8⟩
