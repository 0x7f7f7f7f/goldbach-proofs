import Mathlib

noncomputable section
open scoped Classical
open Finset.HasAntidiagonal

namespace Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts

structure GenIdx (l : ℕ → ℕ) where
  deg : ℕ
  hdeg : 1 ≤ deg
  idx : Fin (l deg)
deriving DecidableEq

def genKey {l : ℕ → ℕ} (g : GenIdx l) : ℕ ×ₗ ℕ :=
  toLex (g.deg, g.idx.val)

theorem genKey_injective {l : ℕ → ℕ} : Function.Injective (genKey (l := l)) := by
  rintro ⟨d₁, h₁, i₁⟩ ⟨d₂, h₂, i₂⟩ h
  have hp : (d₁, i₁.val) = (d₂, i₂.val) := toLex.injective h
  rcases Prod.mk.inj hp with ⟨rfl, hval⟩
  congr
  exact Fin.ext hval

instance {l : ℕ → ℕ} : LinearOrder (GenIdx l) :=
  LinearOrder.lift' genKey genKey_injective

theorem genIdx_deg_mono {l : ℕ → ℕ} {a b : GenIdx l} (h : a ≤ b) : a.deg ≤ b.deg := by
  change toLex (a.deg, a.idx.val) ≤ toLex (b.deg, b.idx.val) at h
  rw [Prod.Lex.le_iff] at h
  have ha1 : (ofLex (toLex (a.deg, a.idx.val))).1 = a.deg := rfl
  have hb1 : (ofLex (toLex (b.deg, b.idx.val))).1 = b.deg := rfl
  rw [ha1, hb1] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

theorem genIdx_lt_of_deg_lt {l : ℕ → ℕ} {a b : GenIdx l} (h : a.deg < b.deg) : a < b :=
  Prod.Lex.left _ _ h

theorem genIdx_lt_of_idx_lt {l : ℕ → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : Fin (l d)} (h : i₁ < i₂) :
    (⟨d, hd, i₁⟩ : GenIdx l) < ⟨d, hd, i₂⟩ :=
  Prod.Lex.right _ h

def superChainRel {l : ℕ → ℕ} (a b : GenIdx l) : Prop :=
  if a.deg % 2 = 1 then a < b else a ≤ b

theorem superChainRel_le {l : ℕ → ℕ} {a b : GenIdx l} (h : superChainRel a b) : a ≤ b := by
  unfold superChainRel at h
  split_ifs at h
  · exact le_of_lt h
  · exact h

theorem superChainRel_of_lt {l : ℕ → ℕ} {a b : GenIdx l} (h : a < b) : superChainRel a b := by
  unfold superChainRel
  split_ifs
  · exact h
  · exact le_of_lt h

instance {l : ℕ → ℕ} : IsTrans (GenIdx l) superChainRel :=
  ⟨fun a b c hab hbc => by
    have hbc_le := superChainRel_le hbc
    unfold superChainRel at hab ⊢
    split_ifs at hab ⊢
    · exact lt_of_lt_of_le hab hbc_le
    · exact le_trans hab hbc_le⟩

def IsSuperPBW {l : ℕ → ℕ} (w : List (GenIdx l)) : Prop :=
  w.IsChain superChainRel

theorem isSuperPBW_iff_pairwise {l : ℕ → ℕ} (w : List (GenIdx l)) :
    IsSuperPBW w ↔ w.Pairwise superChainRel :=
  List.isChain_iff_pairwise

def wordDeg {l : ℕ → ℕ} (w : List (GenIdx l)) : ℕ :=
  (w.map GenIdx.deg).sum

theorem wordDeg_nil {l : ℕ → ℕ} : wordDeg ([] : List (GenIdx l)) = 0 := rfl

theorem wordDeg_cons {l : ℕ → ℕ} (g : GenIdx l) (w : List (GenIdx l)) :
    wordDeg (g :: w) = g.deg + wordDeg w := rfl

theorem wordDeg_append {l : ℕ → ℕ} (w₁ w₂ : List (GenIdx l)) :
    wordDeg (w₁ ++ w₂) = wordDeg w₁ + wordDeg w₂ := by
  simp [wordDeg]

theorem wordDeg_replicate {l : ℕ → ℕ} (j : ℕ) (g : GenIdx l) :
    wordDeg (List.replicate j g) = j * g.deg := by
  simp [wordDeg]

theorem length_le_wordDeg {l : ℕ → ℕ} (w : List (GenIdx l)) :
    w.length ≤ wordDeg w := by
  induction w with
  | nil => simp [wordDeg]
  | cons g tl ih =>
    have hg := g.hdeg
    rw [List.length_cons, wordDeg_cons]
    omega

theorem mem_deg_le_wordDeg {l : ℕ → ℕ} {w : List (GenIdx l)} {g : GenIdx l}
    (hg : g ∈ w) : g.deg ≤ wordDeg w := by
  induction w with
  | nil => simp at hg
  | cons a tl ih =>
    rw [wordDeg_cons]
    rcases List.mem_cons.mp hg with rfl | htl
    · omega
    · have := ih htl
      omega

def PBWOn {l : ℕ → ℕ} (gs : List (GenIdx l)) (k : ℕ) : Type :=
  {w : List (GenIdx l) // IsSuperPBW w ∧ (∀ x ∈ w, x ∈ gs) ∧ wordDeg w = k}

instance finite_PBWOn {l : ℕ → ℕ} (gs : List (GenIdx l)) (k : ℕ) :
    Finite (PBWOn gs k) := by
  let S := gs.toFinset
  let f : PBWOn gs k → Fin (k + 1) × (Fin k → Option ↥S) := fun w =>
    (⟨w.val.length, by
        have hdeg := w.2.2.2
        have hle := length_le_wordDeg w.val
        omega⟩,
      fun i =>
        if h : i.val < w.val.length then
          some ⟨w.val[i.val], List.mem_toFinset.mpr (w.2.2.1 _ (List.getElem_mem h))⟩
        else none)
  refine Finite.of_injective f ?_
  rintro ⟨lu, hu⟩ ⟨lv, hv⟩ h
  have hlen : lu.length = lv.length := congrArg (fun p => p.1.val) h
  apply Subtype.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  dsimp only at hi₁ hi₂
  have hik : i < k := by
    have hdeg := hu.2.2
    have hle := length_le_wordDeg lu
    omega
  have hi_eq := congrFun (congrArg Prod.snd h) ⟨i, hik⟩
  dsimp [f] at hi_eq
  simp only [hi₁, hi₂, ↓reduceDIte] at hi_eq
  exact congrArg Subtype.val (Option.some.inj hi_eq)

private def validMult {l : ℕ → ℕ} (n : ℕ) (g : GenIdx l) (j : ℕ) : Prop :=
  if g.deg % 2 = 1 then j ≤ 1 else j ≤ n

private def genFactor {l : ℕ → ℕ} (n : ℕ) (g : GenIdx l) : PowerSeries ℝ :=
  if g.deg % 2 = 1 then 1 + PowerSeries.X ^ g.deg
  else ∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ g.deg) ^ j

private theorem pbw_split_head {l : ℕ → ℕ} (g : GenIdx l) (gs : List (GenIdx l))
    (hgt : ∀ x ∈ gs, g < x) {w : List (GenIdx l)}
    (hpw : w.Pairwise superChainRel) (hmem : ∀ x ∈ w, x ∈ g :: gs) :
    w = List.replicate (w.count g) g ++ w.filter (fun x => decide (x ≠ g)) := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    have hpw_tl := List.Pairwise.of_cons hpw
    have hmem_tl : ∀ x ∈ tl, x ∈ g :: gs :=
      fun x hx => hmem x (List.mem_cons_of_mem a hx)
    by_cases hag : a = g
    · subst hag
      rw [List.count_cons_self, List.replicate_succ, List.cons_append]
      have hfilt : (a :: tl).filter (fun x => decide (x ≠ a)) =
          tl.filter (fun x => decide (x ≠ a)) := by
        simp
      rw [hfilt]
      exact congrArg (List.cons a) (ih hpw_tl hmem_tl)
    · have ha_gs : a ∈ gs := (List.mem_cons.mp (hmem a List.mem_cons_self)).resolve_left hag
      have hga : g < a := hgt a ha_gs
      have hno_g : ∀ y ∈ a :: tl, y ≠ g := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact hag
        · have hrel : superChainRel a y := (List.pairwise_cons.mp hpw).1 y hytl
          have hay : a ≤ y := superChainRel_le hrel
          exact ne_of_gt (lt_of_lt_of_le hga hay)
      have hcnt : (a :: tl).count g = 0 :=
        List.count_eq_zero.mpr fun hm => hno_g g hm rfl
      have hfilt : (a :: tl).filter (fun x => decide (x ≠ g)) = a :: tl := by
        rw [List.filter_eq_self]
        intro y hy
        exact decide_eq_true (hno_g y hy)
      rw [hcnt, hfilt, List.replicate_zero, List.nil_append]

private theorem sigma_pbwOn_ext {l : ℕ → ℕ} {P : ℕ → Prop} {gs : List (GenIdx l)}
    {F : ℕ → ℕ} {x y : Σ p : {j : ℕ // P j}, PBWOn gs (F p.val)}
    (h₁ : x.1.val = y.1.val) (h₂ : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨jx, hx⟩, wx⟩
  rcases y with ⟨⟨jy, hy⟩, wy⟩
  dsimp at h₁ h₂
  subst h₁
  congr
  exact Subtype.ext h₂

private def pbwConsEquiv {l : ℕ → ℕ} {n k : ℕ} (hkn : k ≤ n)
    {g : GenIdx l} {gs : List (GenIdx l)} (hgt : ∀ x ∈ gs, g < x) :
    (Σ p : {j : ℕ // validMult n g j ∧ j * g.deg ≤ k},
      PBWOn gs (k - p.val * g.deg)) ≃ PBWOn (g :: gs) k where
  toFun := fun ⟨⟨j, hj_vm, hj_le⟩, ⟨w', hw'_pbw, hw'_mem, hw'_deg⟩⟩ =>
    ⟨List.replicate j g ++ w', by
      refine ⟨?_, ?_, ?_⟩
      · rw [isSuperPBW_iff_pairwise, List.pairwise_append]
        refine ⟨?_, (isSuperPBW_iff_pairwise w').mp hw'_pbw, ?_⟩
        · unfold validMult at hj_vm
          split_ifs at hj_vm with hodd
          · interval_cases j <;> simp
          · refine List.pairwise_replicate.mpr (Or.inr ?_)
            unfold superChainRel
            rw [ite_eq_right hodd]
        · intro a ha b hb
          rw [List.eq_of_mem_replicate ha]
          exact superChainRel_of_lt (hgt b (hw'_mem b hb))
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rw [List.eq_of_mem_replicate hx1]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem g (hw'_mem x hx2)
      · rw [wordDeg_append, wordDeg_replicate, hw'_deg, Nat.add_sub_of_le hj_le]⟩
  invFun := fun ⟨w, hw_pbw, hw_mem, hw_deg⟩ =>
    let j := w.count g
    let w' := w.filter (fun x => decide (x ≠ g))
    have hpw : w.Pairwise superChainRel := (isSuperPBW_iff_pairwise w).mp hw_pbw
    have hsplit : w = List.replicate j g ++ w' := pbw_split_head g gs hgt hpw hw_mem
    have hj_le : j * g.deg ≤ k := by
      have hdeg := congrArg wordDeg hsplit
      rw [hw_deg, wordDeg_append, wordDeg_replicate] at hdeg
      omega
    have hj_vm : validMult n g j := by
      unfold validMult
      split_ifs with hodd
      · by_contra hj2
        have h2 : 2 ≤ j := by omega
        obtain ⟨m, hm⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        have hrep_pw : (List.replicate j g).Pairwise superChainRel :=
          (List.pairwise_append.mp (hsplit ▸ hpw)).1
        rw [hm, List.replicate_succ, List.replicate_succ, List.pairwise_cons] at hrep_pw
        have hgg : superChainRel g g := hrep_pw.1 g List.mem_cons_self
        unfold superChainRel at hgg
        rw [ite_eq_left hodd] at hgg
        exact lt_irrefl g hgg
      · have hg1 := g.hdeg
        have h1 : j * 1 ≤ j * g.deg := Nat.mul_le_mul_left j hg1
        omega
    have hw'_pbw : IsSuperPBW w' :=
      (isSuperPBW_iff_pairwise w').mpr (hpw.filter _)
    have hw'_mem : ∀ x ∈ w', x ∈ gs := by
      intro x hx
      obtain ⟨hxw, hne⟩ := List.mem_filter.mp hx
      have hne' : x ≠ g := of_decide_eq_true hne
      exact (List.mem_cons.mp (hw_mem x hxw)).resolve_left hne'
    have hw'_deg : wordDeg w' = k - j * g.deg := by
      have hdeg := congrArg wordDeg hsplit
      rw [hw_deg, wordDeg_append, wordDeg_replicate] at hdeg
      omega
    ⟨⟨j, hj_vm, hj_le⟩, ⟨w', hw'_pbw, hw'_mem, hw'_deg⟩⟩
  left_inv := by
    rintro ⟨⟨j, hj_vm, hj_le⟩, ⟨w', hw'_pbw, hw'_mem, hw'_deg⟩⟩
    have hno_g : ∀ x ∈ w', x ≠ g := fun x hx => ne_of_gt (hgt x (hw'_mem x hx))
    have hcnt : (List.replicate j g ++ w').count g = j := by
      rw [List.count_append, List.count_replicate_self,
        List.count_eq_zero.mpr (fun hm => hno_g g hm rfl), Nat.add_zero]
    have hfilt : (List.replicate j g ++ w').filter (fun x => decide (x ≠ g)) = w' := by
      rw [List.filter_append]
      have hf1 : (List.replicate j g).filter (fun x => decide (x ≠ g)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [List.eq_of_mem_replicate hx]
        simp
      have hf2 : w'.filter (fun x => decide (x ≠ g)) = w' := by
        rw [List.filter_eq_self]
        intro x hx
        exact decide_eq_true (hno_g x hx)
      rw [hf1, hf2, List.nil_append]
    exact sigma_pbwOn_ext
      (P := fun m => validMult n g m ∧ m * g.deg ≤ k)
      (F := fun m => k - m * g.deg) hcnt hfilt
  right_inv := by
    rintro ⟨w, hw_pbw, hw_mem, hw_deg⟩
    apply Subtype.ext
    exact (pbw_split_head g gs hgt ((isSuperPBW_iff_pairwise w).mp hw_pbw) hw_mem).symm

private theorem card_PBWOn_eq_coeff {l : ℕ → ℕ} (n : ℕ) (gs : List (GenIdx l))
    (hgs : gs.Pairwise (· < ·)) :
    ∀ k ≤ n, (Nat.card (PBWOn gs k) : ℝ) =
      PowerSeries.coeff k ((gs.map (genFactor n)).prod) := by
  induction gs with
  | nil =>
    intro k _
    simp only [List.map_nil, List.prod_nil, PowerSeries.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left rfl]
      have huniq : Nat.card (PBWOn ([] : List (GenIdx l)) 0) = 1 := by
        refine Nat.card_eq_one_iff_unique.mpr
          ⟨⟨fun u v => Subtype.ext ?_⟩,
            ⟨⟨[], List.isChain_nil, fun _ h => by simp at h, rfl⟩⟩⟩
        have hu : u.val = [] := by
          cases h : u.val with
          | nil => rfl
          | cons a tl => exfalso; exact List.not_mem_nil (u.2.2.1 a (h ▸ List.mem_cons_self))
        have hv : v.val = [] := by
          cases h : v.val with
          | nil => rfl
          | cons a tl => exfalso; exact List.not_mem_nil (v.2.2.1 a (h ▸ List.mem_cons_self))
        exact hu.trans hv.symm
      rw [huniq, Nat.cast_one]
    · rw [ite_eq_right hk0]
      have hempty : IsEmpty (PBWOn ([] : List (GenIdx l)) k) :=
        ⟨fun u => by
          cases h : u.val with
          | nil =>
            have hdeg := u.2.2.2
            rw [h, wordDeg_nil] at hdeg
            exact hk0 hdeg.symm
          | cons a tl =>
            exact List.not_mem_nil (u.2.2.1 a (h ▸ List.mem_cons_self))⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
  | cons g gs ih =>
    obtain ⟨hgt, hgs'⟩ := List.pairwise_cons.mp hgs
    intro k hkn
    have hfin_idx : Finite {j : ℕ // validMult n g j ∧ j * g.deg ≤ k} := by
      refine Finite.of_injective
        (fun p : {j : ℕ // validMult n g j ∧ j * g.deg ≤ k} =>
          (⟨p.val, by
            have := g.hdeg
            have h1 : p.val * 1 ≤ p.val * g.deg := Nat.mul_le_mul_left p.val this
            have h2 := p.2.2
            omega⟩ : Fin (k + 1)))
        (fun a b h => Subtype.ext (congrArg Fin.val h))
    let _ := Fintype.ofFinite {j : ℕ // validMult n g j ∧ j * g.deg ≤ k}
    rw [← Nat.card_congr (pbwConsEquiv hkn hgt), Nat.card_sigma, Nat.cast_sum]
    rw [List.map_cons, List.prod_cons]
    have hih : ∀ p : {j : ℕ // validMult n g j ∧ j * g.deg ≤ k},
        (Nat.card (PBWOn gs (k - p.val * g.deg)) : ℝ) =
        PowerSeries.coeff (k - p.val * g.deg) ((gs.map (genFactor n)).prod) :=
      fun p => ih hgs' (k - p.val * g.deg) (by omega)
    simp_rw [hih]
    generalize (gs.map (genFactor n)).prod = P
    unfold genFactor
    split_ifs with hodd
    · rw [add_mul, one_mul, map_add]
      by_cases hgk : g.deg ≤ k
      · have hXcoeff : PowerSeries.coeff k (PowerSeries.X ^ g.deg * P) =
            PowerSeries.coeff (k - g.deg) P := by
          rw [PowerSeries.coeff_mul]
          rw [Finset.sum_eq_single (g.deg, k - g.deg)]
          · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul]
          · intro q hq hne
            have hq_eq : q.1 + q.2 = k := mem_antidiagonal.mp hq
            have hq1 : q.1 ≠ g.deg := by
              intro heq; apply hne; ext <;> omega
            rw [PowerSeries.coeff_X_pow, ite_eq_right hq1, zero_mul]
          · intro hmem
            exact absurd (mem_antidiagonal.mpr (Nat.add_sub_of_le hgk)) hmem
        rw [hXcoeff]
        let p0 : {j : ℕ // validMult n g j ∧ j * g.deg ≤ k} :=
          ⟨0, by simp [validMult, hodd], by simp⟩
        let p1 : {j : ℕ // validMult n g j ∧ j * g.deg ≤ k} :=
          ⟨1, by simp [validMult, hodd], by simpa using hgk⟩
        have huniv : (Finset.univ : Finset {j : ℕ // validMult n g j ∧ j * g.deg ≤ k}) =
            {p0, p1} := by
          ext ⟨j, hvm, hjle⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            Subtype.ext_iff, true_iff]
          dsimp [p0, p1]
          unfold validMult at hvm
          rw [ite_eq_left hodd] at hvm
          omega
        have hne01 : p0 ≠ p1 := fun h => by
          have := congrArg Subtype.val h; simp [p0, p1] at this
        rw [huniv, Finset.sum_pair hne01]
        simp [p0, p1]
      · have hXcoeff : PowerSeries.coeff k (PowerSeries.X ^ g.deg * P) = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hq_eq : q.1 + q.2 = k := mem_antidiagonal.mp hq
          have hq1 : q.1 ≠ g.deg := by omega
          rw [PowerSeries.coeff_X_pow, ite_eq_right hq1, zero_mul]
        rw [hXcoeff, add_zero]
        let p0 : {j : ℕ // validMult n g j ∧ j * g.deg ≤ k} :=
          ⟨0, by simp [validMult, hodd], by simp⟩
        have huniv : (Finset.univ : Finset {j : ℕ // validMult n g j ∧ j * g.deg ≤ k}) =
            {p0} := by
          ext ⟨j, hvm, hjle⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]
          dsimp [p0]
          unfold validMult at hvm
          rw [ite_eq_left hodd] at hvm
          by_cases hj0 : j = 0
          · exact hj0
          · have hj1 : j = 1 := by omega
            subst hj1
            simp at hjle
            omega
        rw [huniv, Finset.sum_singleton]
        simp [p0]
    · rw [Finset.sum_mul, map_sum]
      let emb : {j : ℕ // validMult n g j ∧ j * g.deg ≤ k} ↪ ℕ :=
        ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : Finset.univ.map emb ⊆ Finset.range (n + 1) := by
        intro j hj
        rw [Finset.mem_map] at hj
        rcases hj with ⟨⟨m, hvm, _⟩, _, hjm⟩
        have hjm' : m = j := hjm
        subst hjm'
        unfold validMult at hvm
        rw [ite_eq_right hodd] at hvm
        exact Finset.mem_range.mpr (by omega)
      have hzero : ∀ j ∈ Finset.range (n + 1), j ∉ Finset.univ.map emb →
          PowerSeries.coeff k ((PowerSeries.X ^ g.deg) ^ j * P) = 0 := by
        intro j hj hnot
        have hj_gt : k < j * g.deg := by
          by_contra hle
          apply hnot
          rw [Finset.mem_map]
          have hvm : validMult n g j := by
            unfold validMult
            rw [ite_eq_right hodd]
            have := Finset.mem_range.mp hj
            omega
          exact ⟨⟨j, hvm, Nat.not_lt.mp hle⟩, Finset.mem_univ _, rfl⟩
        rw [← pow_mul, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq_eq : q.1 + q.2 = k := mem_antidiagonal.mp hq
        have hq1 : q.1 ≠ g.deg * j := by
          have : j * g.deg = g.deg * j := Nat.mul_comm j g.deg
          omega
        rw [PowerSeries.coeff_X_pow, ite_eq_right hq1, zero_mul]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hemb : emb p = p.val := rfl
      rw [hemb, ← pow_mul, PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (g.deg * p.val, k - p.val * g.deg)]
      · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul]
      · intro q hq hne
        have hq_eq : q.1 + q.2 = k := mem_antidiagonal.mp hq
        have hq1 : q.1 ≠ g.deg * p.val := by
          intro heq; apply hne
          have hmul : g.deg * p.val = p.val * g.deg := Nat.mul_comm _ _
          ext <;> omega
        rw [PowerSeries.coeff_X_pow, ite_eq_right hq1, zero_mul]
      · intro hmem
        have hle := p.2.2
        have hsum : g.deg * p.val + (k - p.val * g.deg) = k := by
          rw [Nat.mul_comm g.deg p.val]
          exact Nat.add_sub_of_le hle
        exact absurd (mem_antidiagonal.mpr hsum) hmem

def allGens (l : ℕ → ℕ) (n : ℕ) : List (GenIdx l) :=
  (List.range' 1 n).attach.flatMap fun ⟨d, hd⟩ =>
    (List.finRange (l d)).map fun i =>
      ⟨d, (List.mem_range'_1.mp hd).1, i⟩

private theorem mem_allGens {l : ℕ → ℕ} {n : ℕ} (g : GenIdx l) :
    g ∈ allGens l n ↔ g.deg ≤ n := by
  unfold allGens
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨d, hd⟩, _, hmap⟩
    rw [List.mem_map] at hmap
    rcases hmap with ⟨i, _, rfl⟩
    dsimp only
    have := (List.mem_range'_1.mp hd).2
    omega
  · intro hle
    have hd : g.deg ∈ List.range' 1 n :=
      List.mem_range'_1.mpr ⟨g.hdeg, by omega⟩
    refine ⟨⟨g.deg, hd⟩, List.mem_attach _ _, ?_⟩
    rw [List.mem_map]
    exact ⟨g.idx, List.mem_finRange g.idx, rfl⟩

private theorem pairwise_lt_flatMap {α β : Type*} (r : β → β → Prop)
    {xs : List α} (f : α → List β)
    (h_in : ∀ a ∈ xs, (f a).Pairwise r)
    (h_cross : xs.Pairwise (fun a₁ a₂ => ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, r b₁ b₂)) :
    (xs.flatMap f).Pairwise r := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨ha_tl, htl_pw⟩ := List.pairwise_cons.mp h_cross
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨h_in a List.mem_cons_self,
      ih (fun x hx => h_in x (List.mem_cons_of_mem a hx)) htl_pw, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rw [List.mem_flatMap] at hb₂
    rcases hb₂ with ⟨a₂, ha₂, hb₂'⟩
    exact ha_tl a₂ ha₂ b₁ hb₁ b₂ hb₂'

private theorem list_prod_flatMap {α M : Type*} [Monoid M] (xs : List α) (f : α → List M) :
    (xs.flatMap f).prod = (xs.map fun a => (f a).prod).prod := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons, ih]

private theorem allGens_pairwise (l : ℕ → ℕ) (n : ℕ) :
    (allGens l n).Pairwise (· < ·) := by
  unfold allGens
  apply pairwise_lt_flatMap
  · rintro ⟨d, hd⟩ _
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange (l d)).imp ?_
    intro i₁ i₂ hlt
    exact genIdx_lt_of_idx_lt (List.mem_range'_1.mp hd).1 hlt
  · have hrng : (List.range' 1 n).Pairwise (· < ·) := List.pairwise_lt_range'
    have hatt : ((List.range' 1 n).attach).Pairwise (fun x y => x.val < y.val) := by
      have hmap : ((List.range' 1 n).attach.map Subtype.val).Pairwise (· < ·) := by
        rwa [List.attach_map_subtype_val]
      exact List.pairwise_map.mp hmap
    refine hatt.imp ?_
    rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ hlt b₁ hb₁ b₂ hb₂
    rw [List.mem_map] at hb₁ hb₂
    rcases hb₁ with ⟨i₁, _, rfl⟩
    rcases hb₂ with ⟨i₂, _, rfl⟩
    exact genIdx_lt_of_deg_lt hlt

theorem card_superPBW_eq_coeff (l : ℕ → ℕ) (n : ℕ) :
    (Nat.card {w : List (GenIdx l) // IsSuperPBW w ∧ wordDeg w = n} : ℝ) =
      PowerSeries.coeff n
        (∏ d ∈ Finset.Icc 1 n,
          if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (l d)
          else (∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j) ^ (l d)) := by
  let eqv : {w : List (GenIdx l) // IsSuperPBW w ∧ wordDeg w = n} ≃
      PBWOn (allGens l n) n :=
    { toFun := fun w => ⟨w.val, w.2.1,
        fun x hx => (mem_allGens x).mpr (w.2.2 ▸ mem_deg_le_wordDeg hx), w.2.2⟩
      invFun := fun w => ⟨w.val, w.2.1, w.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv, card_PBWOn_eq_coeff n (allGens l n) (allGens_pairwise l n) n le_rfl]
  congr 1
  unfold allGens
  rw [List.map_flatMap, list_prod_flatMap]
  let G : ℕ → PowerSeries ℝ := fun d =>
    if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (l d)
    else (∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j) ^ (l d)
  have hblock : ∀ p : {d : ℕ // d ∈ List.range' 1 n},
      (List.map (genFactor n) ((List.finRange (l p.val)).map (fun i =>
          (⟨p.val, (List.mem_range'_1.mp p.2).1, i⟩ : GenIdx l)))).prod = G p.val := by
    intro ⟨d, hd⟩
    rw [List.map_map]
    let F : PowerSeries ℝ :=
      if d % 2 = 1 then 1 + PowerSeries.X ^ d
      else ∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j
    have hconst : List.map ((genFactor n) ∘ fun i : Fin (l d) =>
        (⟨d, (List.mem_range'_1.mp hd).1, i⟩ : GenIdx l)) (List.finRange (l d)) =
        List.replicate (l d) F := by
      apply List.ext_get
      · simp
      · intro i hi₁ hi₂
        simp [genFactor, F]
    rw [hconst, List.prod_replicate]
    dsimp only [F, G]
    split_ifs <;> rfl
  have hmap_attach : (((List.range' 1 n).attach).map fun p =>
      (List.map (genFactor n) (match p with
        | ⟨d, hd⟩ => (List.finRange (l d)).map fun i =>
            (⟨d, (List.mem_range'_1.mp hd).1, i⟩ : GenIdx l))).prod) =
      (List.range' 1 n).map G := by
    have hcongr : (((List.range' 1 n).attach).map fun p =>
        (List.map (genFactor n) (match p with
          | ⟨d, hd⟩ => (List.finRange (l d)).map fun i =>
              (⟨d, (List.mem_range'_1.mp hd).1, i⟩ : GenIdx l))).prod) =
        ((List.range' 1 n).attach).map (G ∘ Subtype.val) :=
      List.map_congr_left fun ⟨d, hd⟩ _ => hblock ⟨d, hd⟩
    rw [hcongr, ← List.map_map, List.attach_map_subtype_val]
  rw [hmap_attach]
  have hnd : (List.range' 1 n).Nodup := List.nodup_range'
  have hfin : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
    ext d
    simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  rw [← hfin]
  exact (List.prod_toFinset G hnd).symm

end Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts
