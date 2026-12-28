import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

noncomputable section
namespace PrefixH

variable {N d D : ℕ}

private theorem bin_formula (hd : 0 < D) (k : ℤ) (x : ℝ)
    (hl : (k:ℝ) / D ≤ x) (hu : x ≤ ((k:ℝ)+1) / D) :
    phi D x = ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*x-k))/(D:ℝ)^2 := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  rw [div_le_iff₀ hp, mul_comm] at hl
  rw [le_div_iff₀ hp, mul_comm] at hu
  unfold phi
  rcases hu.eq_or_lt with he | ht
  · have hf : ⌊(D:ℝ)*x⌋ = k+1 := by rw [he, ← Int.cast_one (R := ℝ), ← Int.cast_add, Int.floor_intCast]
    simp only [hf, Int.cast_add, Int.cast_one]
    rw [he]
    ring
  · rw [Int.floor_eq_iff.mpr ⟨hl, ht⟩]

private theorem bin_sum (D : ℕ) (t : ℝ) (l r : ℤ) (hle : l ≤ r) :
    ((r:ℝ)^2+(2*(r:ℝ)+1)*((D:ℝ)*t-r))/(D:ℝ)^2 =
    (-((l:ℝ)^2+l))/(D:ℝ)^2 + ((2*(l:ℝ)+1)/D)*t +
      (2/(D:ℝ))*∑ k ∈ Finset.Ioc l r, (t-(k:ℝ)/D) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r = l+n := ⟨(r-l).toNat, by omega⟩
  subst r
  clear hle
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ioc_self, Finset.sum_empty]
    by_cases hd : (D:ℝ) = 0
    · simp [hd]
    field_simp
    ring
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    have he : Finset.Ioc l (l + (n:ℤ) + 1) =
        insert (l + (n:ℤ) + 1) (Finset.Ioc l (l + (n:ℤ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), add_comm (t - _), mul_add, ← add_assoc, ← ih]
    push_cast
    by_cases hd : (D:ℝ) = 0
    · simp [hd]
    field_simp
    ring

private theorem bin_interval (hd : 0 < D) (a b : ℝ) (k₀ : ℤ) :
    ∃ (K : Finset ℤ) (A B : ℝ), k₀ ∈ K ∧ ∀ t ∈ Set.Icc a b,
      phi D t=A+B*t+(2/(D:ℝ))*∑ k ∈ K, max 0 (t-(k:ℝ)/(D:ℝ)) := by
  let l := min ⌊(D:ℝ)*a⌋ (k₀-1)
  let u := max ⌊(D:ℝ)*b⌋ k₀
  refine ⟨Finset.Ioc l u, (-((l:ℝ)^2+l))/(D:ℝ)^2, (2*(l:ℝ)+1)/D,
    Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (min_le_right _ _) (by omega), le_max_right _ _⟩, ?_⟩
  intro t ht
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  let r := ⌊(D:ℝ)*t⌋
  have hl : l ≤ r := (min_le_left _ _).trans (Int.floor_mono (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hu : r ≤ u := (Int.floor_mono (mul_le_mul_of_nonneg_left ht.2 hp.le)).trans (le_max_left _ _)
  change ((r:ℝ)^2+(2*(r:ℝ)+1)*((D:ℝ)*t-r))/(D:ℝ)^2 = _
  rw [bin_sum D t l r hl]
  congr 2
  calc
    _ = ∑ k ∈ Finset.Ioc l r, max 0 (t-(k:ℝ)/D) := by
      refine Finset.sum_congr rfl fun k hk => (max_eq_right (sub_nonneg.mpr ?_)).symm
      rw [div_le_iff₀ hp, mul_comm]
      exact (Int.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Int.floor_le _)
    _ = _ := by
      apply Finset.sum_subset (fun i hi => Finset.mem_Ioc.mpr
        ⟨(Finset.mem_Ioc.mp hi).1, (Finset.mem_Ioc.mp hi).2.trans hu⟩)
      intro i hi hnot
      have hri : r+1 ≤ i := by
        simp only [Finset.mem_Ioc] at hi hnot
        omega
      rw [max_eq_left (sub_nonpos.mpr ?_)]
      rw [le_div_iff₀ hp, mul_comm]
      have hc : (r:ℝ)+1 ≤ i := by exact_mod_cast hri
      exact (Int.lt_floor_add_one _).le.trans hc

variable {S : Fin (N+1) → Space d → ℝ}

private theorem hinge_chord (cv : ∀ j, ConvexOn ℝ Set.univ (S j))
    (a b : Space d) (r t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    hinge S r ((1-t) • a + t • b) ≤ (1-t)*hinge S r a + t*hinge S r b := by
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hb (x : Space d) : S j x - (j.val:ℝ)*r ≤ hinge S r x :=
    Finset.le_sup' (fun i : Fin (N+1) => S i x - (i.val:ℝ)*r) hj
  have h := (cv j).2 (Set.mem_univ a) (Set.mem_univ b) hn ht.1 (by ring)
  simp only [smul_eq_mul] at h
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hb a) hn)
    (mul_le_mul_of_nonneg_left (hb b) ht.1))
  linarith

private theorem ht_segment (hd : 0 < D) (hz : ∀ x, ∑ i, inc S x i = 0)
    (cv : ∀ j, ConvexOn ℝ Set.univ (S j))
    (hs : ∀ x r, hinge S r x = ∑ i, max 0 (inc S x i-r))
    (a b : Space d) (k₀ : ℤ) :
    ∃ (K : Finset ℤ) (C : ℝ), k₀ ∈ K ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      height D S ((1-t) • a+t • b) = C +
        (2/(D:ℝ))*∑ k ∈ K, hinge S ((k:ℝ)/D) ((1-t) • a+t • b) := by
  let p := fun t : ℝ => (1-t) • a + t • b
  have hc (j : Fin (N+1)) : Continuous (S j) :=
    continuousOn_univ.mp ((cv j).continuousOn isOpen_univ)
  have hp : Continuous p := by unfold p; fun_prop
  have hi : Continuous (fun t => inc S (p t)) := by
    apply continuous_pi
    intro i
    exact ((hc i.succ).comp hp).sub ((hc i.castSucc).comp hp)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) hi.continuousOn
  obtain ⟨K,A,B,hk,hf⟩ := bin_interval hd (-R) R k₀
  refine ⟨K, N*A, hk, ?_⟩
  intro t ht
  change height D S (p t) = _ + _ * ∑ k ∈ K, hinge S ((k:ℝ)/D) (p t)
  have hb (i : Fin N) : inc S (p t) i ∈ Set.Icc (-R) R := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (inc S (p t)) i).trans (hR t ht)
  unfold height
  simp_rw [fun i => hf _ (hb i), hs]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hz, mul_zero, add_zero,
    ← Finset.mul_sum, Finset.sum_comm]

private theorem chord_test (hd : 0 < D) (hz : ∀ x, ∑ i, inc S x i = 0)
    (cv : ∀ j, ConvexOn ℝ Set.univ (S j))
    (hs : ∀ x r, hinge S r x = ∑ i, max 0 (inc S x i-r))
    (a b : Space d) (k₀ : ℤ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let x := (1-t) • a+t • b
    height D S x ≤ (1-t)*height D S a+t*height D S b ∧
    (height D S x = (1-t)*height D S a+t*height D S b →
     hinge S ((k₀:ℝ)/D) x = (1-t)*hinge S ((k₀:ℝ)/D) a+t*hinge S ((k₀:ℝ)/D) b) := by
  obtain ⟨K,C,hk,h⟩ := ht_segment hd hz cv hs a b k₀
  have ha := h 0 (by simp)
  have hb := h 1 (by simp)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at ha
  simp only [sub_self, zero_smul, zero_add, one_smul] at hb
  let x := (1-t) • a + t • b
  let f := fun (y : Space d) (k : ℤ) => hinge S ((k:ℝ)/D) y
  let g := fun k => (1-t)*f a k+t*f b k
  have hh (k : ℤ) (_ : k ∈ K) : f x k ≤ g k := hinge_chord cv a b _ t ht
  have he : (1-t)*height D S a+t*height D S b =
      C + (2/(D:ℝ))*∑ k ∈ K, g k := by
    rw [ha,hb]
    unfold g f
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hp : 0 < 2/(D:ℝ) := by positivity
  constructor
  · rw [he, h t ht]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hh) hp.le)
  · intro eq
    rw [he, h t ht] at eq
    exact (Finset.sum_eq_sum_iff_of_le hh).mp
      (mul_left_cancel₀ hp.ne' (add_left_cancel eq)) k₀ hk

theorem poly : ∀ (N d D : ℕ) (S : Fin (N+1) → Space d → ℝ), 0 < D →
 (∀ x, Antitone (inc S x) ∧ ∑ i, inc S x i=0 ∧
      ∀ j : Fin (N+1), S j x=∑ i : Fin N, if i.val<j.val then inc S x i else 0) →
 (∀ j, ConvexOn ℝ Set.univ (S j)) →
 (∀ x r, hinge S r x = ∑ i, max 0 (inc S x i-r)) →
 let X := Space d
 let h := height D S
 let phi := phi D
 (∀ k : ℤ, phi ((k:ℝ)/(D:ℝ))=((k:ℝ)/(D:ℝ))^2) ∧
    (∀ a b : ℝ, a≤b →
      ∃ (K : Finset ℤ) (A B : ℝ), ∀ t ∈ Set.Icc a b,
        phi t=A+B*t+(2/(D:ℝ))*∑ k ∈ K, max 0 (t-(k:ℝ)/(D:ℝ))) ∧
    ConvexOn ℝ Set.univ h ∧
    (∀ a b : X, ∃ (K : Finset ℤ) (A B : ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      h ((1-t) • a+t • b)=A+B*t+(2/(D:ℝ))*∑ k ∈ K,
        Finset.univ.sup' (Finset.univ_nonempty) (fun j : Fin (N+1) =>
          S j ((1-t) • a+t • b)-(j.val:ℝ)*(k:ℝ)/(D:ℝ))) ∧
 (∀ a b : X, (∀ t ∈ Set.Icc (0:ℝ) 1, h ((1-t) • a+t • b)=(1-t)*h a+t*h b) →
  ∀ k : ℤ, ∀ t ∈ Set.Icc (0:ℝ) 1,
   hinge S ((k:ℝ)/D) ((1-t) • a+t • b)=(1-t)*hinge S ((k:ℝ)/D) a+t*hinge S ((k:ℝ)/D) b) ∧
 ∀ (k : ℤ) (x : ℝ), (k:ℝ)/D ≤ x → x ≤ ((k:ℝ)+1)/D →
 phi x = ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*x-k))/(D:ℝ)^2 := by
  intro N d D S hd hi cv hs
  have hz : ∀ x, ∑ i, inc S x i = 0 := fun x => (hi x).2.1
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_, ?_, ?_, bin_formula hd⟩
  · intro k
    have hu : (k:ℝ)/D ≤ ((k:ℝ)+1)/D :=
      div_le_div_of_nonneg_right (by linarith) hp.le
    rw [bin_formula hd k _ le_rfl hu]
    field_simp
    ring
  · intro a b _
    obtain ⟨K,A,B,_,h⟩ := bin_interval hd a b 0
    exact ⟨K,A,B,h⟩
  · refine ⟨convex_univ, ?_⟩
    intro a _ b _ u t hu ht hut
    have eq : u = 1-t := by linarith
    rw [eq, smul_eq_mul, smul_eq_mul]
    exact (chord_test hd hz cv hs a b 0 t ⟨ht, by linarith⟩).1
  · intro a b
    obtain ⟨K,C,_,h⟩ := ht_segment hd hz cv hs a b 0
    refine ⟨K,C,0,?_⟩
    intro t ht
    rw [h t ht, zero_mul, add_zero]
    simp only [hinge, ← mul_div_assoc]
  · intro a b he k t ht
    exact (chord_test hd hz cv hs a b k t ht).2 (he t ht)

end PrefixH
