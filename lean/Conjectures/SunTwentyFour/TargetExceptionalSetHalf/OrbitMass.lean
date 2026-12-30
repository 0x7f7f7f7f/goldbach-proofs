import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.OrbitNat

-- The progression estimate is due to allezgavin (Sun24ExceptionalSet11Part16).
open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun.OrbitEst

def F (q L Y a : ℕ) [NeZero q] (x : ZMod q) : ℝ := ‖xvSegCoeff q (seg L a Y) x‖
def cap (q Y : ℕ) : ℝ := 2*(Y:ℝ)/q
def nz (q : ℕ) [NeZero q] : Finset (ZMod q) := univ.filter (fun x => x ≠ 0)

variable {q L Y : ℕ} [NeZero q] {D : ℝ}

def mult (i : ZMod q) : ℝ := q.gcd i.val

theorem positiveF (L Y a : ℕ) (x : ZMod q) : 0 ≤ F q L Y a x := norm_nonneg _

theorem positiveCap (q Y : ℕ) : 0 ≤ cap q Y := by unfold cap; positivity

omit [NeZero q] in
theorem positiveMult (i : ZMod q) : 0 ≤ mult i := Nat.cast_nonneg _

theorem cap_le {a : ℕ} (hY : 1 ≤ Y) (hL : 1 ≤ L) (x : ZMod q) :
    F q L Y a x ≤ cap q Y := orbitCap hY hL x

omit [NeZero q] in
theorem nz_mul {i : ZMod q} (hi : i ≠ 0) (c : (ZMod q)ˣ) : (c:ZMod q)*i ≠ 0 :=
  fun he => hi (c.isUnit.mul_right_inj.mp (he.trans (mul_zero _).symm))

theorem plain (H : Budget q D) (hL : 1 ≤ L) (hc : q.Coprime L) (Y a : ℕ) :
    (∑ x ∈ nz q, F q L Y a x) ≤ 2*D := by
  have h := XG.progression hL hc (le_refl 1) (one_dvd _) a Y
  simpa [nz,F] using h.trans (by
    rw [Nat.cast_one, div_one]
    exact mul_le_mul_of_nonneg_left H.log (by norm_num) :
      2 * (1 + Real.log q) / ((1:ℕ):ℝ) ≤ 2 * D)

theorem weighted (H : Budget q D) (hL : 1 ≤ L) (hc : q.Coprime L) (Y a : ℕ) :
    (∑ x ∈ nz q, F q L Y a x * mult x) ≤ 2*D^2 := by
  have hq := NeZero.pos q
  have hD := H.one
  have hm (x : ZMod q) (_ : x ∈ nz q) : q.gcd x.val ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
  rw [←sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _d ∈ q.divisors, 2*D := by
      refine sum_le_sum fun d hd => ?_
      have hp := Nat.pos_of_mem_divisors hd
      have hdq := (Nat.mem_divisors.mp hd).1
      let s := (nz q).filter (fun x => q.gcd x.val = d)
      have hs : s ⊆ univ.filter (fun x : ZMod q => x ≠ 0 ∧ d ∣ x.val) := by
        intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2,
          he ▸ Nat.gcd_dvd_right q x.val⟩
      calc
        _ = (∑ x ∈ s, F q L Y a x) * (d:ℝ) := by
          rw [sum_mul]
          exact sum_congr rfl fun x hx => by rw [mult,(mem_filter.mp hx).2]
        _ ≤ _ := by
          have hr : (∑ x ∈ s, F q L Y a x) ≤ 2*D/d :=
            (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => positiveF ..).trans
              ((XG.progression hL hc hp hdq a Y).trans
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H.log (by norm_num))
                  (Nat.cast_nonneg _)))
          exact (le_div_iff₀ (by positivity : (0:ℝ) < d)).mp hr
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h := H.tau q hq (Nat.le_self_pow (by norm_num) q)
      exact (mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 2*D)).trans_eq (by ring)

theorem axis (H : Budget q D) (hL : 1 ≤ L) (hc : q.Coprime L) (Y a : ℕ)
    (i : ZMod q) (hi : i ≠ 0) :
    (∑ c : (ZMod q)ˣ, F q L Y a ((c:ZMod q)*i)) ≤ mult i * (2*D) := by
  have hm (c : (ZMod q)ˣ) (_ : c ∈ univ) : (c:ZMod q)*i ∈ nz q :=
    mem_filter.mpr ⟨mem_univ _,nz_mul hi c⟩
  rw [←sum_fiberwise_of_maps_to' hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (plain H hL hc Y a) (positiveMult i))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mul_fiber i j)) (positiveF ..)

private def rad (L : ℕ) (x : ZMod q) : ℕ := min ((L:ZMod q)*x).val (-((L:ZMod q)*x)).val

private theorem rad_sign (L : ℕ) (x : ZMod q) :
    (rad L x : ZMod q) = (L:ZMod q)*x ∨ (rad L x : ZMod q) = -((L:ZMod q)*x) := by
  unfold rad
  rcases le_total ((L:ZMod q)*x).val (-((L:ZMod q)*x)).val with h|h
  · exact Or.inl (by rw [min_eq_left h, ZMod.natCast_zmod_val])
  · exact Or.inr (by rw [min_eq_right h, ZMod.natCast_zmod_val])

omit [NeZero q] in
private theorem rad_pos (hc : q.Coprime L) {i : ZMod q} (hi : i ≠ 0) :
    0 < rad L i := by
  have hu : IsUnit (L:ZMod q) := (ZMod.isUnit_iff_coprime L q).mpr hc.symm
  have h : (L:ZMod q)*i ≠ 0 := fun he => hi (hu.mul_right_inj.mp (he.trans (mul_zero _).symm))
  exact lt_min (ZMod.val_pos.mpr h) (ZMod.val_pos.mpr (neg_ne_zero.mpr h))

private theorem rad_le (L : ℕ) (i : ZMod q) : rad L i ≤ q :=
  (min_le_left ..).trans (ZMod.val_lt _).le

private theorem rad_fiber (hc : q.Coprime L) (i : ZMod q)
    (s : Finset (ZMod q)ˣ) (d : ℕ) :
    (s.filter (fun c : (ZMod q)ˣ => rad L ((c:ZMod q)*i) = d)).card ≤ 2 * q.gcd i.val := by
  obtain ⟨u,hu⟩ : IsUnit (L:ZMod q) := (ZMod.isUnit_iff_coprime L q).mpr hc.symm
  let j : ZMod q := (↑u⁻¹ : ZMod q) * d
  have h : (s.filter (fun c : (ZMod q)ˣ => rad L ((c:ZMod q)*i) = d)) ⊆
      ((univ : Finset ((ZMod q)ˣ)).filter fun c : (ZMod q)ˣ => (c:ZMod q)*i = j) ∪
      ((univ : Finset ((ZMod q)ˣ)).filter fun c : (ZMod q)ˣ => (c:ZMod q)*i = -j) := by
    intro c h
    have he := rad_sign L ((c:ZMod q)*i)
    rw [(mem_filter.mp h).2,←hu] at he
    simp only [mem_union,mem_filter,mem_univ,true_and]
    rcases he with he|he
    · left
      dsimp only [j]
      rw [he]
      simp
    · right
      dsimp only [j]
      rw [he]
      simp
  rw [two_mul]
  exact (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add (mul_fiber ..) (mul_fiber ..)))

private def prodRad (L : ℕ) (i l : ZMod q) (c : (ZMod q)ˣ) : ℕ :=
  rad L ((c:ZMod q)*i) * rad L ((↑c⁻¹:ZMod q)*l)

private theorem prodRad_fiber (hc : q.Coprime L) (i l : ZMod q)
    (n : ℕ) (hn : 0 < n) :
    (univ.filter (fun c : (ZMod q)ˣ => prodRad L i l c = n)).card ≤
      n.divisors.card * (2 * q.gcd i.val) := by
  let s := univ.filter (fun c : (ZMod q)ˣ => prodRad L i l c = n)
  have hm : (s : Set ((ZMod q)ˣ)).MapsTo (fun c : (ZMod q)ˣ => rad L ((c:ZMod q)*i)) n.divisors := by
    intro c h
    exact Nat.mem_divisors.mpr ⟨⟨_,(mem_filter.mp h).2.symm⟩,hn.ne'⟩
  rw [card_eq_sum_card_fiberwise hm]
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum (s := n.divisors) (fun d _ => rad_fiber hc i s d))

private theorem prodRad_mem (hc : q.Coprime L) {i l : ZMod q} (hi : i ≠ 0)
    (hl : l ≠ 0) (c : (ZMod q)ˣ) :
    prodRad L i l c ∈ band q ((L:ZMod q)^2*i*l) ∪ band q (-((L:ZMod q)^2*i*l)) := by
  have hp : prodRad L i l c ∈ Icc 1 (q^2) :=
    mem_Icc.mpr ⟨Nat.mul_pos (rad_pos hc (nz_mul hi c)) (rad_pos hc (nz_mul hl c⁻¹)),
      (Nat.mul_le_mul (rad_le ..) (rad_le ..)).trans_eq (sq q).symm⟩
  have he : ((L:ZMod q)*((c:ZMod q)*i))*((L:ZMod q)*((↑c⁻¹:ZMod q)*l)) =
      (L:ZMod q)^2*i*l := by
    calc
      _ = (L:ZMod q)^2*i*l*((c:ZMod q)*(↑c⁻¹:ZMod q)) := by ring
      _ = _ := by simp
  simp only [band,mem_union,mem_filter,hp,true_and]
  rw [prodRad, Nat.cast_mul]
  rcases rad_sign L ((c:ZMod q)*i) with h|h <;>
    rcases rad_sign L ((↑c⁻¹:ZMod q)*l) with h'|h' <;>
    simp only [h,h',neg_mul,mul_neg,neg_neg,he,true_or,or_true]

private theorem rad_bound (hY : 1 ≤ Y) (hL : 1 ≤ L) (hc : q.Coprime L)
    (a : ℕ) {i : ZMod q} (hi : i ≠ 0) : F q L Y a i ≤ (rad L i:ℝ)⁻¹ := by
  have hu : IsUnit (L:ZMod q) := (ZMod.isUnit_iff_coprime L q).mpr hc.symm
  have h : (L:ZMod q)*i ≠ 0 := fun he => hi (hu.mul_right_inj.mp (he.trans (mul_zero _).symm))
  simpa only [F,rad,Nat.cast_min] using (orbitCoeff (a:=a) hY hL i h)

private theorem cap_size (hs : q ≤ Y^2) : (q:ℝ)⁻¹ ≤ (cap q Y)^2 := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have he : (q:ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast hs
  unfold cap
  field_simp
  nlinarith

theorem cross (H : Budget q D) (hY : 1 ≤ Y) (hL : 1 ≤ L) (hc : q.Coprime L)
    (hs : q ≤ Y^2) (a b : ℕ) {i l : ZMod q} (hi : i ≠ 0) (hl : l ≠ 0) :
    (∑ c : (ZMod q)ˣ, F q L Y a ((c:ZMod q)*i) * F q L Y b ((↑c⁻¹:ZMod q)*l)) ≤
      mult i * (8 * D^2 * (cap q Y)^2) := by
  let t := (L:ZMod q)^2*i*l
  let s := band q t ∪ band q (-t)
  let f := fun n : ℕ => min ((cap q Y)^2) (n:ℝ)⁻¹
  have hd := H.one
  have hm (c : (ZMod q)ˣ) (_ : c ∈ univ) : prodRad L i l c ∈ s := prodRad_mem hc hi hl c
  calc
    _ ≤ ∑ c : (ZMod q)ˣ, f (prodRad L i l c) := by
      refine sum_le_sum fun c _ => le_min ?_ ?_
      · rw [sq]
        exact mul_le_mul (cap_le hY hL _) (cap_le hY hL _) (positiveF ..) (positiveCap ..)
      · rw [prodRad, Nat.cast_mul,mul_inv]
        exact mul_le_mul (rad_bound hY hL hc a (nz_mul hi c))
          (rad_bound hY hL hc b (nz_mul hl c⁻¹)) (positiveF ..) (by positivity)
    _ ≤ (D * (2 * mult i)) * ∑ n ∈ s, f n := by
      rw [←sum_fiberwise_of_maps_to' hm,mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn' : n ∈ Icc 1 (q^2) := by
        rcases mem_union.mp hn with h|h <;> exact (mem_filter.mp h).1
      obtain ⟨hp,hb⟩ := mem_Icc.mp hn'
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (le_min (sq_nonneg _) (by positivity) : 0 ≤ f n)
      have hx := Nat.cast_le (α:=ℝ) |>.mpr (prodRad_fiber hc i l n hp)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
      exact hx.trans (mul_le_mul_of_nonneg_right (H.tau n hp hb) (by positivity))
    _ ≤ D * (2 * mult i) * (4 * D * (cap q Y)^2) := by
      apply mul_le_mul_of_nonneg_left (bands H (cap_size hs) t)
      have ht := positiveMult i
      have hd' : 0 ≤ D := by linarith
      positivity
    _ = _ := by ring

end HalfSun.OrbitEst
