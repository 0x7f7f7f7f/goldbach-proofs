import Conjectures.TriangleLogSaving.Er04.Core

namespace ER4
open Finset

def marks (x y : Tag) : Finset ℕ := {x.1, x.2, y.1, y.2}

theorem marks_size (x y : Tag) : (marks x y).card ≤ 4 := by
  unfold marks
  apply le_trans (card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le _ _)
  simp

theorem cut_lt_prime {n p : ℕ} (hp : p.Prime) (hp2 : n < p^2) :
    cut n < p := by
  by_contra! h
  exact hp2.not_ge ((Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 16)).trans (cut_iff.mp h))

theorem avoids {n p a l : ℕ} {x : Tag} (hs : small n a = label x)
    (hp : p.Prime) (hp2 : n < p^2) (hl : l.Prime)
    (hlT : l ≤ cut n) (h1 : l ≠ x.1) (h2 : l ≠ x.2) :
    ¬ l ∣ a * p := by
  intro h
  rcases hl.dvd_mul.mp h with hd | hd
  · have hm := mem_small.mpr ⟨hl.pos,hlT,hd⟩
    rw [hs] at hm
    simp [label, hl.ne_one, h1, h2] at hm
  · exact (lt_of_le_of_lt hlT (cut_lt_prime hp hp2)).ne
      ((Nat.prime_dvd_prime_iff_eq hl hp).mp hd)

theorem edge_avoids {n : ℕ} {e : Edge} (h : Fit n e) {x y : Tag}
    (hc : col n e = (label x,label y)) :
    ∀ l ∈ primesFor (cut n) n (marks x y),
      point e % l ≠ 0 ∧ point e % l ≠ n % l := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj hc
  intro l hl
  obtain ⟨hlT,hp,_,ho⟩ := mem_filter.mp hl
  have hle := (mem_Icc.mp hlT).2
  simp only [marks,mem_insert,mem_singleton,not_or] at ho
  refine ⟨fun h' => avoids ha h.p h.hp hp hle ho.1 ho.2.1 (Nat.dvd_of_mod_eq_zero h'), ?_⟩
  intro h'
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h'.symm)
  have eq : n - point e = e.1.2 * e.2.2 := by
    unfold point
    have := h.sum
    omega
  rw [eq] at hd
  exact avoids hb h.q h.hq hp hle ho.2.2.1 ho.2.2.2 hd

/- The extra divisor is imposed on the left endpoint only.
   Coprimality with the right modulus follows from the edge equation. -/
theorem edge_divides {n k : ℕ} {e : Edge} (h : Fit n e) {x y : Tag}
    (hy : y ∈ tags (cut n)) (hc : col n e = (label x,label y))
    (hd : den x * k ∣ e.1.1) :
    point e ≤ n ∧ den x * k ∣ point e ∧ den y ∣ n - point e := by
  have hb : small n e.1.2 = label y := (Prod.mk.inj hc).2
  have ht := h.sum
  unfold point
  refine ⟨by omega, dvd_mul_of_dvd_left hd _, ?_⟩
  rw [show n - e.1.1 * e.2.1 = e.1.2 * e.2.2 by omega]
  exact dvd_mul_of_dvd_left (den_divides hy hb) _

theorem edge_coprime {n k : ℕ} {e : Edge} (h : Fit n e) {x y : Tag}
    (hy : y ∈ tags (cut n)) (hc : col n e = (label x,label y))
    (hd : den x * k ∣ e.1.1) : Nat.Coprime (den x * k) (den y) := by
  have hn := h.cop
  rw [show small n e.1.2 = label y from (Prod.mk.inj hc).2] at hn
  have hny : Nat.Coprime n (den y) := hn.of_dvd_right (dvd_mul_of_dvd_right (tag_dvd hy) _)
  obtain ⟨hle,hl,hr⟩ := edge_divides h hy hc hd
  apply Nat.eq_one_of_dvd_coprimes hny _ (Nat.gcd_dvd_right _ _)
  have hsum := Nat.dvd_add ((Nat.gcd_dvd_left _ (den y)).trans hl)
    ((Nat.gcd_dvd_right (den x * k) _).trans hr)
  rwa [Nat.add_sub_of_le hle] at hsum

/-- An edge in the fibre certifies that its step avoids the sifting primes. -/
theorem sieve_primes {n k : ℕ} {e : Edge} (h : Fit n e) {x y : Tag}
    (hy : y ∈ tags (cut n)) (hc : col n e = (label x,label y))
    (hd : den x * k ∣ e.1.1) :
    ∀ l ∈ primesFor (cut n) n (marks x y), ¬l ∣ den x * k * den y ∧ ¬l ∣ n := by
  intro l hl
  obtain ⟨_,hp,hn,_⟩ := mem_filter.mp hl
  obtain ⟨hle,ha,hb⟩ := edge_divides h hy hc hd
  obtain ⟨h0,h1⟩ := edge_avoids h hc l hl
  refine ⟨?_,hn⟩
  intro hdiv
  rcases hp.dvd_mul.mp hdiv with hleft | hright
  · exact h0 (Nat.mod_eq_zero_of_dvd (hleft.trans ha))
  · apply h1
    calc
      point e % l = (point e + (n - point e)) % l := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hright.trans hb), Nat.add_zero, Nat.mod_mod]
      _ = n % l := by rw [Nat.add_sub_of_le hle]

theorem ap_indices (n A B : ℕ) (S : Finset ℕ) (hS : S.Nonempty)
    (hAB : Nat.Coprime A B) (hs : ∀ z ∈ S, z ≤ n ∧ A ∣ z ∧ B ∣ n - z) :
    ∃ (a : ℕ) (I : Finset ℕ), I ⊆ range (n / (A * B) + 1) ∧
      S.card = I.card ∧ ∀ i ∈ I, a + A * B * i ∈ S := by
  let a := S.min' hS
  have ha : a ∈ S := S.min'_mem hS
  obtain ⟨han,haa,hba⟩ := hs _ ha
  let f := fun z : ℕ => (z - a) / (A * B)
  have hf (z : ℕ) (hz : z ∈ S) : a + A * B * f z = z := by
    have haz : a ≤ z := S.min'_le z hz
    obtain ⟨hzn,haz',hbz⟩ := hs _ hz
    have hd : A * B ∣ z - a := by
      apply hAB.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub haz' haa)
      rw [show z - a = (n - a) - (n - z) by omega]
      exact Nat.dvd_sub hba hbz
    rw [show f z = (z-a)/(A*B) from rfl, Nat.mul_div_cancel' hd]
    omega
  refine ⟨a,S.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      ((Nat.sub_le z a).trans (hs z hz).1)))
  · symm
    apply card_image_of_injOn
    intro z hz w hw he
    exact (hf _ hz).symm.trans ((congrArg (fun j => a + A * B * j) he).trans (hf _ hw))
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    rwa [hf _ hz]

theorem single_progression {n k : ℕ} {F : Finset Edge} (hF : ∀ e ∈ F, Fit n e)
    (hne : F.Nonempty) {x y : Tag} (hy : y ∈ tags (cut n))
    (hc : ∀ e ∈ F, col n e = (label x,label y)) (hd : ∀ e ∈ F, den x * k ∣ e.1.1) :
    ∃ (a : ℕ) (I : Finset ℕ), I ⊆ range (n / (den x * k * den y) + 1) ∧
      F.card = I.card ∧ ∀ i ∈ I, ∀ p ∈ primesFor (cut n) n (marks x y),
        (a + den x * k * den y * i) % p ≠ 0 ∧ (a + den x * k * den y * i) % p ≠ n % p := by
  obtain ⟨e,he⟩ := hne
  have hp := edge_coprime (hF e he) hy (hc e he) (hd e he)
  obtain ⟨a,I,hI,heq,hi⟩ :=
    ap_indices n (den x * k) (den y) (F.image point) ⟨point e,mem_image_of_mem _ he⟩ hp
      (by
        intro z hz
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
        exact edge_divides (hF w hw) hy (hc w hw) (hd w hw))
  rw [card_image_of_injOn (point_injective hF)] at heq
  refine ⟨a,I,hI,heq,?_⟩
  intro i h
  obtain ⟨v,hv,eq⟩ := mem_image.mp (hi i h)
  rw [← eq]
  exact edge_avoids (hF v hv) (hc v hv)

end ER4
