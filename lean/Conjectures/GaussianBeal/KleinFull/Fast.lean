import Conjectures.GaussianBeal.KleinFull.Lattice

namespace GKlein.Cub.Fast
open GKlein.Cub.Metric

private def miss (p mask n : ℕ) : Bool :=
  ((mask >>> (n % p)) &&& 1) == 0

private def obstruct (n j : ℕ) : Bool :=
  if j = 0 then n == 0 || 
miss 7 67 n ||
    miss 13 4387 n ||
    miss 19 268675 n ||
    miss 31 1753317655 n ||
    miss 37 71613566275 n ||
    miss 43 7185620863255 n ||
    miss 61 1455791217086302987 n ||
    miss 67 97723657792524436267 n ||
    miss 73 6041388139249378920331 n ||
    miss 79 305393202591304499254531 n ||
    miss 97 79886915695334382210901610755 n ||
    miss 103 6409438875050223577857859282699 n ||
    miss 109 529894126590076699003748065411351 n ||
    miss 127 144390480366845522447407333004847678775 n ||
    miss 139 362783626835797505495711405551784571192643 n ||
    miss 151 1800793591454480341970779146165214289059119883 n
  else decide (j^3<n ∧ n<(j+1)^3)

private theorem miss_false (p m : ℕ) (hp : 0 < p)
    (h : ∀ i : Fin p, miss p m (i.val^3) = false) (t : ℕ) :
    miss p m (t^3) = false := by
  have ht := h ⟨t % p,Nat.mod_lt _ hp⟩
  change miss p m ((t % p)^3) = false at ht
  unfold miss at ht ⊢
  rw [Nat.pow_mod]
  exact ht

set_option maxHeartbeats 2400000 in
private theorem not_cube (t j : ℕ) (ht : t≠0) : obstruct (t^3) j=false := by
  unfold obstruct
  split
  · rw [miss_false 7 67 (by decide) (by decide +kernel),
        miss_false 13 4387 (by decide) (by decide +kernel),
        miss_false 19 268675 (by decide) (by decide +kernel),
        miss_false 31 1753317655 (by decide) (by decide +kernel),
        miss_false 37 71613566275 (by decide) (by decide +kernel),
        miss_false 43 7185620863255 (by decide) (by decide +kernel),
        miss_false 61 1455791217086302987 (by decide) (by decide +kernel),
        miss_false 67 97723657792524436267 (by decide) (by decide +kernel),
        miss_false 73 6041388139249378920331 (by decide) (by decide +kernel),
        miss_false 79 305393202591304499254531 (by decide) (by decide +kernel),
        miss_false 97 79886915695334382210901610755 (by decide) (by decide +kernel),
        miss_false 103 6409438875050223577857859282699 (by decide) (by decide +kernel),
        miss_false 109 529894126590076699003748065411351 (by decide) (by decide +kernel),
        miss_false 127 144390480366845522447407333004847678775 (by decide) (by decide +kernel),
        miss_false 139 362783626835797505495711405551784571192643 (by decide) (by decide +kernel),
        miss_false 151 1800793591454480341970779146165214289059119883 (by decide) (by decide +kernel)]
    simp [ht]
  · apply decide_eq_false
    rintro ⟨h1,h2⟩
    rcases le_or_gt t j with h|h
    · exact h1.not_ge (Nat.pow_le_pow_left h 3)
    · exact h2.not_ge (Nat.pow_le_pow_left h 3)

private lemma ratio (f : Form) (p q r s : G) (hd : p*s-q*r=0) :
    V f p q * r^3 = V f r s * p^3 ∧ V f p q * s^3 = V f r s * q^3 := by
  have h : p*s=q*r := sub_eq_zero.mp hd
  constructor
  · calc
      _ = f.a*(p*r)^3+3*f.b*(p*r)^2*(q*r)+3*f.d*(p*r)*(q*r)^2+f.e*(q*r)^3 := by unfold V;ring
      _ = _ := by rw [← h];unfold V;ring
  · calc
      _ = f.a*(p*s)^3+3*f.b*(p*s)^2*(q*s)+3*f.d*(p*s)*(q*s)^2+f.e*(q*s)^3 := by unfold V;ring
      _ = _ := by rw [h];unfold V;ring

private lemma cube (A B u v : G) (hu : u ≠ 0) (ha : A ≠ 0) (h : A*u^3 = B*v^3) :
    ∃ t : ℕ, t≠0 ∧ N A*(N B)^2=t^3 := by
  have hb : B≠0 := by
    intro e
    rw [e,zero_mul] at h
    exact mul_ne_zero ha (pow_ne_zero _ hu) h
  have hh : (N u)^3*(N A*(N B)^2)=(N v*N B)^3 := by
    have h1 := congrArg N h
    rw [nm,nm,np,np] at h1
    linear_combination (N B)^2*h1
  have dh : N u ∣ N v*N B := (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp ⟨_,hh.symm⟩
  obtain ⟨t,ht⟩ := dh
  rw [ht,mul_pow] at hh
  have he := Nat.eq_of_mul_eq_mul_left (pow_pos ((nz u).mpr hu) 3) hh
  refine ⟨t,?_,he⟩
  intro e
  rw [e] at he
  exact (Nat.mul_pos ((nz A).mpr ha) (pow_pos ((nz B).mpr hb) 2)).ne' (by simpa using he)

def test (c : G) (f : Form) (g : G) (L : Mat) (a b : G) (j : ℕ) : Bool :=
  let r := L.x a b
  let s := L.y a b
  decide (r ≠ 0 ∨ s ≠ 0) && direction g f r s && limit c f r s (g^2*L.det) 0 &&
    obstruct (N (c^2)*(N (V f r s))^2) j

theorem sound {c x : G} {f : Form} {p q g : G} (h : Data c x f p q) (hg : Matched c x g)
    {L : Mat} (hl : L.inL p q) (hd : IsCoprime g L.det)
    (a b : G) (j : ℕ) (hc : test c f g L a b j=true) : False := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := hc
  have hr := ratio f p q _ _ (crossZero h hg hl hd a b h1 h2)
  rw [h.value] at hr
  have nz' := pow_ne_zero 2 ((nz c).mp h.hc)
  rcases h0 with hs|hs
  · obtain ⟨t,ht,he⟩ := cube _ _ _ _ hs nz' hr.1
    rw [he,not_cube t j ht] at h3
    contradiction
  · obtain ⟨t,ht,he⟩ := cube _ _ _ _ hs nz' hr.2
    rw [he,not_cube t j ht] at h3
    contradiction

end GKlein.Cub.Fast
