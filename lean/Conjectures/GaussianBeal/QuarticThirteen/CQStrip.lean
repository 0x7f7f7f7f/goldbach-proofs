import Conjectures.GaussianBeal.QuarticThirteen.CQRoots
namespace QuarticOdd.Axis

variable {k : ℕ} {c p q b r s n : G} {f : Form}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem three : Prime (3:G) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem ofNorm {x : G} (h : (N x).Prime) : Prime x := by
  apply Irreducible.prime
  refine ⟨fun w => h.ne_one (Zsqrtd.norm_eq_one_iff.mpr w),?_⟩
  intro a b e
  have q : N x=N a*N b := e ▸ normMul a b
  obtain u|u := h.eq_one_or_self_of_dvd (N a) ⟨N b,q⟩
  · exact .inl (Zsqrtd.norm_eq_one_iff.mp u)
  rw [u] at q
  exact .inr (Zsqrtd.norm_eq_one_iff.mp ((Nat.mul_left_cancel h.pos) ((Nat.mul_one _).trans q)).symm)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Factor (r : G) : Prop := r=1 ∨ (N r).Prime

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem stripPrime (p : G) (h : Prime p) (hp : 2≤N p)
    (c : G) (hc : c≠0) : ∃ n : G, ∃ l : ℕ, c=n*p^l ∧ IsCoprime p n := by
  by_cases e : p ∣ c
  · obtain ⟨u,hu⟩ := e
    have un : u≠0 := right_ne_zero_of_mul (hu ▸ hc : p*u≠0)
    have lt : N u<N c := by
      rw [hu,normMul]
      nlinarith only [normNonzero un,hp]
    obtain ⟨v,k,hv,hk⟩ := stripPrime p h hp u un
    refine ⟨v,k+1,?_,hk⟩
    rw [hu,hv,pow_succ];ring
  · exact ⟨c,0,by simp,h.coprime_iff_not_dvd.mpr e⟩
termination_by N c

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem strip (h : Factor r) (c : G) (hc : c≠0) :
    ∃ n : G, ∃ l : ℕ, c=n*r^l ∧ IsCoprime r n ∧ (r=1 → l=0) := by
  rcases h with rfl|hr
  · exact ⟨c,0,by simp,isCoprime_one_left,fun _ => rfl⟩
  obtain ⟨n,l,e,ht⟩ := stripPrime r (ofNorm hr) hr.two_le c hc
  exact ⟨n,l,e,ht,fun e => False.elim (hr.ne_one (by rw [e];decide))⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cap {j : ℕ} (hf : Factor r) (hl : r=1 → j=0) (hc : c≠0)
    (hd : r^j ∣ c) (hm : N c≤31066) : j≤14 := by
  rcases hf with he|he
  · rw [hl he];decide
  have a := normDvd hc hd
  rw [normPow] at a
  by_contra! t
  have b := (Nat.pow_le_pow_right (by decide : 0<2) (show 15≤j from t)).trans
    (Nat.pow_le_pow_left he.two_le j)
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cap3 {j : ℕ} (hc : c≠0) (hd : (3:G)^j ∣ c) (hm : N c≤31066) : j≤4 := by
  have a := normDvd hc hd
  rw [normPow,show N 3=9 by decide] at a
  by_contra! t
  have b := Nat.pow_le_pow_right (by decide : 0<9) (show 5≤j from t)
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Valid (b r s : G) : Prop :=
  Factor r ∧ Factor s ∧ r ∣ b ∧ s ∣ b ∧ b ∣ (3*r*s)^4

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Base (b r s c n : G) (i j l : ℕ) : Prop where
  eq : c = n*r^i*s^j*3^l
  co3 : IsCoprime (3:G) n
  cor : IsCoprime r n
  cos : IsCoprime s n
  cob : IsCoprime b n
  ir : i≤14
  js : j≤14
  ll : l≤4
  ur : r=1 → i=0
  us : s=1 → j=0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem base (h : Valid b r s) (hc : c≠0) (hm : N c≤31066) :
    ∃ n : G, ∃ i j l : ℕ, Base b r s c n i j l := by
  obtain ⟨hr,hs,_,_,hb⟩ := h
  obtain ⟨x,l,he,h3⟩ := stripPrime 3 three (by decide) c hc
  have hx : x≠0 := left_ne_zero_of_mul (he ▸ hc : x*(3:G)^l≠0)
  obtain ⟨y,j,hy,hsy,us⟩ := strip hs x hx
  have hy0 : y≠0 := left_ne_zero_of_mul (hy ▸ hx : y*s^j≠0)
  obtain ⟨n,i,hn,hrn,ur⟩ := strip hr y hy0
  have hny : n ∣ y := ⟨_,hn⟩
  have hyx : y ∣ x := ⟨_,hy⟩
  have hxc : x ∣ c := ⟨_,he⟩
  have hsn := hsy.of_isCoprime_of_dvd_right hny
  have h3n := h3.of_isCoprime_of_dvd_right (hny.trans hyx)
  have hbn := ((h3n.mul_left hrn).mul_left hsn).pow_left.of_isCoprime_of_dvd_left hb
  refine ⟨n,i,j,l,by rw [he,hy,hn],h3n,hrn,hsn,hbn,cap hr ur hc ?_ hm,
    cap hs us hc ?_ hm,cap3 hc ?_ hm,ur,us⟩
  · exact (show r^i ∣ y by rw [hn];exact dvd_mul_left _ _).trans (hyx.trans hxc)
  · exact (show s^j ∣ x by rw [hy];exact dvd_mul_left _ _).trans hxc
  · rw [he];exact dvd_mul_left _ _
end QuarticOdd.Axis
