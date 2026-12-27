import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Polynomial

/-! 逐个模数记录余数多项式的高次项，真因子决定低次项。 -/

open Finset Polynomial
namespace DM02

def bins (d : ℕ) := Ico (d - d.totient) d
def labels (D : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 D).sigma bins
def rankCount (D : ℕ) := ∑ d ∈ Icc 1 D, d.totient
abbrev Label (D : ℕ) := ↥(labels D)

theorem bins_card (d : ℕ) : (bins d).card = d.totient := by
  rw [bins,Nat.card_Ico, Nat.sub_sub_self (Nat.totient_le d)]

theorem labels_card (D : ℕ) : (labels D).card = rankCount D := by
  simp only [labels, card_sigma, bins_card, rankCount]

theorem label_size (D : ℕ) : Fintype.card (Label D) = rankCount D := by
  rw [Fintype.card_coe, labels_card]

theorem rankCount_le (D : ℕ) : rankCount D ≤ D^2 := by
  unfold rankCount
  simpa [sq] using sum_le_card_nsmul (Icc 1 D) Nat.totient D
    (fun d hd => (Nat.totient_le d).trans (mem_Icc.mp hd).2)

theorem rankCount_pos {D : ℕ} (hd : 0 < D) : 0 < rankCount D := by
  unfold rankCount
  exact lt_of_lt_of_le (Nat.totient_pos.mpr hd)
    (single_le_sum (f := Nat.totient) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hd,le_rfl⟩))

variable {D d N : ℕ} {A B : Finset ℕ}

/-- 固定自然数落入的已记录坐标，每个模数至多贡献一项。 -/
def hit (x : ℕ) (i : Label D) : Prop := x % i.val.1 = i.val.2

instance (x : ℕ) (i : Label D) : Decidable (hit x i) := Nat.decEq _ _

theorem hit_bound (D x : ℕ) : (univ.filter (hit (D := D) x)).card ≤ D := by
  have h : (univ.filter (hit (D := D) x)).card ≤ (Icc 1 D).card := by
    refine card_le_card_of_injOn (fun i : Label D => i.val.1) (fun i _ =>
      (mem_sigma.mp i.property).1) ?_
    rintro ⟨⟨d,j⟩, _⟩ hi ⟨⟨e,k⟩,_⟩ hk he
    change d = e at he
    subst e
    have h1 : x % d = j := (mem_filter.mp hi).2
    have h2 : x % d = k := (mem_filter.mp hk).2
    exact Subtype.ext (by simp [h1.symm.trans h2])
  simpa using h

theorem lower_part (hd : 0 < d) (prev : Same (d-1) A B) :
    (∏ m ∈ d.divisors.erase d, cyclotomic m ℚ) ∣ folded A d - folded B d := by
  let C := ∏ m ∈ d.divisors.erase d, cyclotomic m ℚ
  have h1 : C ∣ farey (d-1) := by
    apply prod_dvd_prod_of_subset
    intro m hm
    obtain ⟨hne, hdiv⟩ := mem_erase.mp hm
    have := Nat.divisor_le hdiv
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, by omega⟩
  have h2 : C ∣ (X^d-1 : ℚ[X]) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hd ℚ]
    exact prod_dvd_prod_of_subset _ _ _ (erase_subset d _)
  convert dvd_sub (h1.trans (same_iff_farey.mp prev))
    (dvd_sub (h2.trans (fold_dvd A d)) (h2.trans (fold_dvd B d))) using 1
  ring

theorem partial_recovery (hd : 0 < d) (prev : Same (d-1) A B)
    (he : ∀ j ∈ bins d, (fibre A d j).card = (fibre B d j).card) :
    folded A d = folded B d := by
  by_contra hne
  have hn := sub_ne_zero.mpr hne
  let p := folded A d - folded B d
  have hle : p.natDegree ≤ d - 1 := (natDegree_sub_le _ _).trans
    (max_le (folded_degree A hd) (folded_degree B hd))
  have hge : d - d.totient ≤ p.natDegree := by
    have h := natDegree_le_of_dvd (lower_part hd prev) hn
    rw [natDegree_prod_of_monic _ _ (fun m _ => cyclotomic.monic m ℚ)] at h
    simp only [natDegree_cyclotomic] at h
    have hs := sum_erase_add d.divisors Nat.totient (Nat.mem_divisors_self d hd.ne')
    rw [Nat.sum_totient] at hs
    change _ ≤ p.natDegree at h
    omega
  have hh := he p.natDegree (mem_Ico.mpr ⟨hge, by omega⟩)
  have hc : p.coeff p.natDegree = 0 := by
    change (folded A d - folded B d).coeff _ = 0
    rw [coeff_sub, folded_coeff, folded_coeff, hh, sub_self]
  exact (leadingCoeff_ne_zero.mpr hn) ((coeff_natDegree (p := p)).symm.trans hc)

theorem same_iff_labels : Same D A B ↔ ∀ i : Label D,
    (fibre A i.val.1 i.val.2).card = (fibre B i.val.1 i.val.2).card := by
  constructor
  · intro h i
    obtain ⟨hd,hj⟩ := mem_sigma.mp i.property
    exact h _ hd _ (mem_range.mpr (mem_Ico.mp hj).2)
  · intro h
    induction D with
    | zero => intro d hd; simp at hd
    | succ d ih =>
      have prev : Same d A B := by
        apply ih
        intro i
        obtain ⟨h1,h2⟩ := mem_sigma.mp i.property
        exact h ⟨i.val,mem_sigma.mpr ⟨mem_Icc.mpr
          ⟨(mem_Icc.mp h1).1, Nat.le.step (mem_Icc.mp h1).2⟩,h2⟩⟩
      intro m hm j hj
      rcases Nat.eq_or_lt_of_le (mem_Icc.mp hm).2 with hmd | hmd
      · have hprev : Same (m-1) A B := by rw [hmd]; exact prev
        have hh := partial_recovery (mem_Icc.mp hm).1 hprev (fun k hk =>
          h ⟨⟨m,k⟩,mem_sigma.mpr ⟨hm,hk⟩⟩)
        have hc := congrArg (fun p : ℚ[X] => p.coeff j) hh
        simp only [folded_coeff, Nat.cast_inj] at hc
        exact hc
      · exact prev m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, Nat.le_of_lt_succ hmd⟩) j hj

theorem same_diff (h : Same D A B) : Same D (A \ B) (B \ A) := by
  intro d hd j hj
  have aux (S T : Finset ℕ) : fibre (S \ T) d j = fibre S d j \ fibre T d j := by
    ext
    simp only [fibre, mem_filter, mem_sdiff]
    tauto
  rw [aux, aux]
  have h1 := card_sdiff_add_card_inter (fibre A d j) (fibre B d j)
  have h2 := card_sdiff_add_card_inter (fibre B d j) (fibre A d j)
  rw [inter_comm] at h2
  have := h d hd j hj
  omega

theorem cancel_common (hd : 1 ≤ D) (ha : A ⊆ Icc 0 N) (hb : B ⊆ Icc 0 N)
    (hne : A ≠ B) (h : Same D A B) : Pair D N (A \ B) (B \ A) := by
  have hc := h.card hd
  refine ⟨(sdiff_subset).trans ha, (sdiff_subset).trans hb,
    sdiff_nonempty.mpr (fun hsub => hne (eq_of_subset_of_card_le hsub hc.ge)),
    sdiff_nonempty.mpr (fun hsub => hne (eq_of_subset_of_card_le hsub hc.le).symm),
    disjoint_left.mpr ?_,same_diff h⟩
  exact fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1

end DM02
