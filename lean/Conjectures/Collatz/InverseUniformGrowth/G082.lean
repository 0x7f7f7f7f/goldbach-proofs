import Conjectures.Collatz.InverseUniformGrowth.G060
section
 



noncomputable section

namespace Ternary.Sync

open IntegerTree

 
structure State where
  p : ℕ
  v : ℤ

variable {x y x' y' u v : State} {s k r : ℕ} {A B : ℤ}

 
def value (x : State) (z : ℤ) : ℤ := x.v + 3^x.p*z

 
def Good (x : State) : Prop := x.p = 0 ∨ ¬3 ∣ x.v

 
def advance (s : ℕ) (A : ℤ) (x : State) : State :=
  ⟨x.p + odds s (value x A), T^[s] (value x A)⟩

theorem unit_after (s : ℕ) (a : ℤ) (h : 0 < odds s a ∨ ¬3 ∣ a) : ¬3 ∣ T^[s] a := by
  induction s generalizing a with
  | zero => simp [odds] at h ⊢; exact h
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [odds] at h
    by_cases he : a % 2 = 0
    · rw [ite_eq_left he,T,ite_eq_left he] at h
      rw [T,ite_eq_left he]
      omega
    · right; rw [T,ite_eq_right he]; omega

theorem Good.advance {x : State} (h : Good x) (s : ℕ) (A : ℤ) :
    Good (advance s A x) := by
  change x.p + odds s (value x A) = 0 ∨ ¬3 ∣ T^[s] (value x A)
  by_cases h0 : x.p + odds s (value x A) = 0
  · exact Or.inl h0
  right
  apply unit_after
  rcases h with he|hu
  · left; omega
  by_cases hp : x.p = 0
  · left; omega
  right
  rwa [value, Int.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self 3 hp) A)]

theorem odds_add (s k : ℕ) (a : ℤ) :
    odds (s+k) a = odds k a + odds s (T^[k] a) := by
  induction k generalizing a with
  | zero => simp [odds]
  | succ k ih =>
    rw [Nat.add_succ,odds,odds,Function.iterate_succ_apply,ih]
    omega

theorem value_advance (s : ℕ) (A : ℤ) (x : State) (z : ℤ) :
    value (advance s A x) z = T^[s] (value x (A+2^s*z)) := by
  have h : value x (A+2^s*z) = value x A + 2^s*(3^x.p*z) := by unfold value; ring
  rw [h,(translate _ _ _).2]
  change T^[s] (value x A) + 3^(x.p + odds s (value x A))*z = _
  rw [pow_add]
  ring

theorem advance_add (s k : ℕ) (A B : ℤ) (x : State) :
    advance (s+k) (A+2^s*B) x = advance k B (advance s A x) := by
  have h : value x (A+2^s*B) = value x A + 2^s*(3^x.p*B) := by unfold value; ring
  unfold advance at *
  rw [Nat.add_comm s k,odds_add,Function.iterate_add_apply,h,(translate _ _ _).1,
    (translate _ _ _).2]
  simp only [value,pow_add]
  ring_nf

theorem address_add (ha : 0 ≤ A ∧ A < 2^s) (hb : 0 ≤ B ∧ B < 2^k) :
    0 ≤ A+2^s*B ∧ A+2^s*B < 2^(s+k) := by
  have h2 : (0:ℤ) < 2^s := by positivity
  constructor
  · exact add_nonneg ha.1 (mul_nonneg h2.le hb.1)
  · rw [pow_add]
    have h := mul_le_mul_of_nonneg_left (show B+1 ≤ (2:ℤ)^k by omega) h2.le
    rw [mul_add,mul_one] at h
    omega

 
def Reach (x y x' y' : State) : Prop :=
  ∃ s : ℕ, ∃ A : ℤ, (0 ≤ A ∧ A < 2^s) ∧ advance s A x = x' ∧ advance s A y = y'

theorem Reach.refl (x y : State) : Reach x y x y := by
  exact ⟨0,0,by simp,by simp [advance,value,odds],by simp [advance,value,odds]⟩

theorem Reach.symm (h : Reach x y x' y') : Reach y x y' x' := by
  obtain ⟨s,A,ha,hx,hy⟩ := h
  exact ⟨s,A,ha,hy,hx⟩

theorem Reach.trans (h : Reach x y x' y') (g : Reach x' y' u v) : Reach x y u v := by
  obtain ⟨s,A,ha,rfl,rfl⟩ := h
  obtain ⟨k,B,hb,rfl,rfl⟩ := g
  exact ⟨s+k,A+2^s*B,address_add ha hb,advance_add _ _ _ _ _,advance_add _ _ _ _ _⟩

theorem Reach.good (h : Reach x y x' y') (hx : Good x) (hy : Good y) :
    Good x' ∧ Good y' := by
  obtain ⟨s,A,ha,rfl,rfl⟩ := h
  exact ⟨hx.advance _ _,hy.advance _ _⟩


 
theorem choose_even (x : State) :
    ∃ A : ℤ, (0 ≤ A ∧ A < 2^1) ∧ value x A % 2 = 0 := by
  have h3 : (3:ℤ)^x.p % 2 = 1 :=
    (show (3:ℤ)^x.p ≡ 1 [ZMOD 2] by
      simpa only [one_pow] using (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow x.p).eq
  by_cases he : x.v % 2 = 0
  · exact ⟨0,by norm_num,by simp [value,he]⟩
  · exact ⟨1,by norm_num,by rw [value,mul_one]; omega⟩

theorem step_even (h : value x A % 2 = 0) :
    (advance 1 A x).p = x.p ∧ 2*(advance 1 A x).v = value x A := by
  constructor
  · simp [advance,odds,h]
  · change 2*T (value x A) = _
    rw [T,ite_eq_left h]
    omega

theorem step_odd (h : value x A % 2 ≠ 0) :
    (advance 1 A x).p = x.p+1 ∧ 2*(advance 1 A x).v = 3*value x A+1 := by
  constructor
  · simp [advance,odds,h]
  · change 2*T (value x A) = _
    rw [T,ite_eq_right h]
    omega

theorem value_diff (hp : x.p = y.p+r) (A : ℤ) :
    value x A - 3^r*value y A = x.v - 3^r*y.v := by
  rw [value,value,hp,pow_add]
  ring

end Ternary.Sync
end
end

section
 



noncomputable section

namespace Ternary.Sync

open IntegerTree

variable {x y x' y' u v : State} {s k r : ℕ} {A B : ℤ}



 
theorem close_one (hp : x.p = y.p+(r+1)) (hne : x.v - 3^(r+1)*y.v ≠ 0) :
    ∃ u v : State, Reach x y u v ∧ u.p = v.p+r ∧
      (0 < x.v - 3^(r+1)*y.v →
        0 < 2*(u.v - 3^r*v.v) + 3^r ∧
        2*(u.v - 3^r*v.v) + 3^r ≤ x.v - 3^(r+1)*y.v) := by
  generalize hn : (x.v - 3^(r+1)*y.v).natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    obtain ⟨A,ha,he⟩ := choose_even x
    let X := advance 1 A x
    let Y := advance 1 A y
    have hstep : Reach x y X Y := ⟨1,A,ha,rfl,rfl⟩
    have hx : X.p = x.p ∧ 2*X.v = value x A := step_even he
    have hd := value_diff hp A
    by_cases hy' : value y A % 2 = 0
    · have hy : Y.p = y.p ∧ 2*Y.v = value y A := step_even hy'
      have hb : 2*(X.v - 3^(r+1)*Y.v) = x.v - 3^(r+1)*y.v := by
        rw [show 2*(X.v - 3^(r+1)*Y.v) = 2*X.v - 3^(r+1)*(2*Y.v) by ring,
          hx.2,hy.2,hd]
      have hlt : (X.v - 3^(r+1)*Y.v).natAbs < n := by omega
      obtain ⟨u,v,hreach,hp',hs⟩ := ih _ hlt (x := X) (y := Y)
        (by omega) (by omega) rfl
      refine ⟨u,v,hstep.trans hreach,hp',?_⟩
      intro hpos
      have := hs (by omega)
      omega
    · have hy : Y.p = y.p+1 ∧ 2*Y.v = 3*value y A+1 := step_odd hy'
      have hb : 2*(X.v - 3^r*Y.v) + 3^r = x.v - 3^(r+1)*y.v := by
        rw [show 2*(X.v - 3^r*Y.v) + 3^r = 2*X.v - 3^r*(2*Y.v) + 3^r by ring,
          hx.2,hy.2,← hd,pow_succ]
        ring
      exact ⟨X,Y,hstep,by omega,by omega⟩


 
theorem align (hx : Good x) (hy : Good y) (hp : x.p = y.p+r) :
    ∃ u v : State, Reach x y u v ∧ u.p = v.p := by
  induction r generalizing x y with
  | zero => exact ⟨x,y,Reach.refl _ _,by omega⟩
  | succ r ih =>
    have hn : x.v - 3^(r+1)*y.v ≠ 0 := by
      intro he
      have hu : ¬3 ∣ x.v := Or.resolve_left hx (by omega)
      apply hu
      rw [sub_eq_zero.mp he]
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero r)) _
    obtain ⟨a,b,hreach,he,_⟩ := close_one hp hn
    obtain ⟨ha,hb⟩ := hreach.good hx hy
    obtain ⟨u,v,hrest,hp'⟩ := ih ha hb he
    exact ⟨u,v,hreach.trans hrest,hp'⟩



 
theorem close_equal (hp : x.p = y.p) (hxy : y.v ≤ x.v) :
    ∃ u : State, Reach x y u u := by
  generalize hn : (x.v-y.v).toNat = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases h0 : x.v = y.v
    · have he : x = y := by cases x; cases y; simp_all
      subst y
      exact ⟨x,Reach.refl _ _⟩
    obtain ⟨A,ha,he⟩ := choose_even y
    let X := advance 1 A x
    let Y := advance 1 A y
    have hstep : Reach x y X Y := ⟨1,A,ha,rfl,rfl⟩
    have hy : Y.p = y.p ∧ 2*Y.v = value y A := step_even he
    have hd : value x A - value y A = x.v - y.v := by rw [value,value,hp]; ring
    by_cases hx' : value x A % 2 = 0
    · have hx : X.p = x.p ∧ 2*X.v = value x A := step_even hx'
      have hlt : (X.v-Y.v).toNat < n := by omega
      obtain ⟨u,hreach⟩ := ih _ hlt (x := X) (y := Y) (by omega) (by omega) rfl
      exact ⟨u,hstep.trans hreach⟩
    · have hx : X.p = x.p+1 ∧ 2*X.v = 3*value x A+1 := step_odd hx'
      have hpos : 0 < X.v - 3^(0+1)*Y.v := by norm_num; omega
      obtain ⟨u,v,hreach,hp',hbound⟩ := close_one (x := X) (y := Y) (r := 0)
        (by omega) hpos.ne'
      have hb := hbound hpos
      norm_num at hb
      have hlt : (u.v-v.v).toNat < n := by omega
      obtain ⟨w,hrest⟩ := ih _ hlt (x := u) (y := v) (by omega) (by omega) rfl
      exact ⟨w,hstep.trans (hreach.trans hrest)⟩


 
theorem pair (hx : Good x) (hy : Good y) : ∃ u : State, Reach x y u u := by
  have h : ∃ a b : State, Reach x y a b ∧ a.p = b.p := by
    rcases le_total y.p x.p with h|h
    · exact align (r := x.p-y.p) hx hy (by omega)
    · obtain ⟨a,b,hreach,hp⟩ := align (r := y.p-x.p) hy hx (by omega)
      exact ⟨b,a,hreach.symm,hp.symm⟩
  obtain ⟨a,b,hreach,hp⟩ := h
  rcases le_total b.v a.v with h|h
  · obtain ⟨u,hrest⟩ := close_equal hp h
    exact ⟨u,hreach.trans hrest⟩
  · obtain ⟨u,hrest⟩ := close_equal hp.symm h
    exact ⟨u,hreach.trans hrest.symm⟩


 
theorem table {ι : Type*} (f : ι → State) (hf : ∀ i, Good (f i)) (I : Finset ι) :
    ∃ s : ℕ, ∃ A : ℤ, ∃ u : State, (0 ≤ A ∧ A < 2^s) ∧ Good u ∧
      ∀ i ∈ I, advance s A (f i) = u := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,0,⟨0,0⟩,by norm_num,Or.inl rfl,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨s,A,u,ha,hu,he⟩ := ih
    obtain ⟨v,k,B,hb,hv,hi⟩ := pair hu ((hf i).advance s A)
    have hgood := hu.advance k B
    rw [hv] at hgood
    refine ⟨s+k,A+2^s*B,v,address_add ha hb,hgood,?_⟩
    intro j hj
    rw [advance_add]
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hi
    · rw [he j h,hv]

end Ternary.Sync
end
end

section
 



noncomputable section

namespace Ternary.Sync

open IntegerTree

 
def L (a b : ℕ) (c x : ℤ) : ℤ := 3^a*2^b*x+c

 
def initial (a b : ℕ) (c : ℤ) : State := advance b 0 ⟨a,c⟩

theorem advance_initial (s : ℕ) (A : ℤ) (a b : ℕ) (c : ℤ) :
    advance s A (initial a b c) =
      ⟨a + odds (s+b) (L a b c A), T^[s+b] (L a b c A)⟩ := by
  have he : value ⟨a,c⟩ (0+2^b*A) = L a b c A := by
    simp only [value,L]
    ring
  rw [initial,← advance_add,advance,he,Nat.add_comm b s]


 
theorem parity_lift {j k : ℕ} (hj : j < k) (x z : ℤ) :
    T^[j] (x+2^k*z) % 2 = T^[j] x % 2 := by
  have he : x+2^k*z = x+2^j*(2*(2^(k-(j+1))*z)) := by
    conv => lhs; rw [show k = j + (1+(k-(j+1))) by omega,pow_add,pow_add,pow_one]
    ring
  rw [he,(translate _ _ _).2,mul_left_comm ((3:ℤ)^odds j x) 2]
  omega

 
def Row (s d : ℕ) (A t : ℤ) (a b : ℕ) (c : ℤ) : Prop :=
  ∀ z : ℤ, a + odds (s+b) (L a b c (A+2^s*z)) = d ∧
    T^[s+b] (L a b c (A+2^s*z)) = t + 3^d*z ∧
    ∀ j < s+b, T^[j] (L a b c (A+2^s*z)) % 2 = T^[j] (L a b c A) % 2

theorem row_of_advance {s : ℕ} {A : ℤ} {a b : ℕ} {c : ℤ} {u : State}
    (h : advance s A (initial a b c) = u) : Row s u.p A u.v a b c := by
  rw [advance_initial] at h
  subst u
  intro z
  have he : L a b c (A+2^s*z) = L a b c A + 2^(s+b)*(3^a*z) := by
    unfold L
    rw [pow_add]
    ring
  rw [he,(translate _ _ _).1,(translate _ _ _).2]
  refine ⟨rfl,?_,fun _ hj => parity_lift hj _ _⟩
  change _ = T^[s+b] (L a b c A) + 3^(a + odds (s+b) (L a b c A))*z
  rw [pow_add]
  ring



 
theorem synchronize {ι : Type*} [Fintype ι] (a b : ι → ℕ) (c : ι → ℤ)
    (hc : ∀ i, a i = 0 ∨ ¬3 ∣ c i) :
    ∃ s d : ℕ, ∃ A t : ℤ, 0 ≤ A ∧ A < 2^s ∧
      ∀ (i : ι) (z : ℤ),
        a i + odds (s+b i) (L (a i) (b i) (c i) (A+2^s*z)) = d ∧
        T^[s+b i] (L (a i) (b i) (c i) (A+2^s*z)) = t+3^d*z ∧
        ∀ j < s+b i, T^[j] (L (a i) (b i) (c i) (A+2^s*z)) % 2 =
          T^[j] (L (a i) (b i) (c i) A) % 2 := by
  let f (i : ι) := initial (a i) (b i) (c i)
  have hf (i : ι) : Good (f i) := Good.advance (x := ⟨a i,c i⟩) (hc i) (b i) 0
  obtain ⟨s,A,u,ha,_,he⟩ := table f hf Finset.univ
  exact ⟨s,u.p,A,u.v,ha.1,ha.2,fun i => row_of_advance (he i (Finset.mem_univ i))⟩


 
theorem translations (C : Finset ℤ) :
    ∃ s d : ℕ, ∃ A t : ℤ, 0 ≤ A ∧ A < 2^s ∧
      ∀ c ∈ C, ∀ z : ℤ, odds s (A+2^s*z+c) = d ∧
        T^[s] (A+2^s*z+c) = t+3^d*z ∧
        ∀ j < s, T^[j] (A+2^s*z+c) % 2 = T^[j] (A+c) % 2 := by
  obtain ⟨s,d,A,t,h0,h1,h⟩ := synchronize (ι := C) (fun _ => 0) (fun _ => 0)
    (fun c => c.val) (fun _ => Or.inl rfl)
  refine ⟨s,d,A,t,h0,h1,?_⟩
  intro c hc z
  simpa only [L,pow_zero,one_mul,Nat.zero_add,Nat.add_zero] using h ⟨c,hc⟩ z

end Ternary.Sync
end
end

section
 



noncomputable section

namespace Ternary.Sync

open IntegerTree


 
theorem suffix_class (s h : ℕ) (A u : ℤ) :
    ∃ z₀ : ℤ, ∀ z : ℤ, (A+2^s*z ≡ u [ZMOD (3:ℤ)^h]) ↔
      z ≡ z₀ [ZMOD (3:ℤ)^h] := by
  let w := ((3:ℤ)^h+1)/2
  have hodd : (3:ℤ)^h % 2 = 1 :=
    (show (3:ℤ)^h ≡ 1 [ZMOD 2] by
      simpa only [one_pow] using (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow h).eq
  have hw : 2*w ≡ 1 [ZMOD (3:ℤ)^h] := by
    refine Int.modEq_iff_dvd.mpr ⟨-1,?_⟩
    unfold w
    omega
  have hinv : 2^s*w^s ≡ 1 [ZMOD (3:ℤ)^h] := by
    simpa only [mul_pow,one_pow] using hw.pow s
  refine ⟨w^s*(u-A),?_⟩
  intro z
  constructor
  · intro he
    have hs := he.sub_right A
    rw [add_sub_cancel_left] at hs
    have hz := hs.mul_left (w^s)
    rw [← mul_assoc,mul_comm (w^s)] at hz
    have ht := (hinv.mul_right z).symm.trans hz
    rwa [one_mul] at ht
  · intro he
    have hs := hinv.mul_right (u-A)
    rw [mul_assoc,one_mul] at hs
    have ht := ((he.mul_left (2^s)).trans hs).add_left A
    rwa [add_sub_cancel] at ht


 
theorem endpoint_class (d h : ℕ) (t z₀ w : ℤ) :
    (w ≡ t+3^d*z₀ [ZMOD (3:ℤ)^(d+h)]) ↔
      ∃! z : ℤ, (z ≡ z₀ [ZMOD (3:ℤ)^h]) ∧ t+3^d*z = w := by
  constructor
  · intro hw
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hw
    rw [pow_add] at hk
    have he : t + 3^d*(z₀-3^h*k) = w := by
      calc
        _ = t + 3^d*z₀ - (3^d*3^h)*k := by ring
        _ = w := by rw [← hk]; ring
    refine ⟨z₀-3^h*k,⟨Int.modEq_iff_dvd.mpr ⟨k,by ring⟩,he⟩,?_⟩
    intro z hz
    exact mul_left_cancel₀ (show (3:ℤ)^d ≠ 0 by positivity)
      (add_left_cancel (hz.2.trans he.symm))
  · rintro ⟨z,⟨hz,rfl⟩,_⟩
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hz
    refine Int.modEq_iff_dvd.mpr ⟨k,?_⟩
    rw [pow_add,show t+3^d*z₀-(t+3^d*z) = 3^d*(z₀-z) by ring,hk,mul_assoc]


 
theorem unit_path {a b h : ℕ} {c u x : ℤ} (hh : 1 ≤ h)
    (hu : ¬3 ∣ L a b c u) (hx : x ≡ u [ZMOD (3:ℤ)^h]) (j : ℕ) :
    ¬3 ∣ T^[j] (L a b c x) := by
  have hm := hx.of_dvd (dvd_pow_self (3:ℤ) (by omega : h ≠ 0))
  have he : L a b c x ≡ L a b c u [ZMOD 3] := (hm.mul_left _).add_right _
  exact unit_after j _ (Or.inr (fun hx => hu (he.dvd_iff.mp hx)))




 
theorem synchronize_class {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℕ) (c : ι → ℤ) (h : ℕ) (hh : 1 ≤ h) (u : ℤ)
    (hu : ∀ i, ¬3 ∣ L (a i) (b i) (c i) u) :
    ∃ s d : ℕ, ∃ A t z₀ : ℤ, 0 ≤ A ∧ A < 2^s ∧
      (∀ i : ι, Row s d A t (a i) (b i) (c i)) ∧
      (∀ z : ℤ, (A+2^s*z ≡ u [ZMOD (3:ℤ)^h]) ↔ z ≡ z₀ [ZMOD (3:ℤ)^h]) ∧
      (∀ z : ℤ, A+2^s*z ≡ u [ZMOD (3:ℤ)^h] →
        ∀ (i : ι) (j : ℕ), ¬3 ∣ T^[j] (L (a i) (b i) (c i) (A+2^s*z))) ∧
      (¬3 ∣ t+3^d*z₀) ∧
      (∀ w : ℤ, (w ≡ t+3^d*z₀ [ZMOD (3:ℤ)^(d+h)]) ↔
        ∃! z : ℤ, (A+2^s*z ≡ u [ZMOD (3:ℤ)^h]) ∧ t+3^d*z = w) := by
  have hc (i : ι) : a i = 0 ∨ ¬3 ∣ c i := by
    by_cases ha : a i = 0
    · exact Or.inl ha
    right
    intro he
    exact hu i (dvd_add (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self 3 ha) _) _) he)
  obtain ⟨s,d,A,t,h0,h1,hr⟩ := synchronize a b c hc
  obtain ⟨z₀,hz⟩ := suffix_class s h A u
  refine ⟨s,d,A,t,z₀,h0,h1,hr,hz,fun _ hw i j => unit_path hh (hu i) hw j,?_,?_⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← (hr i z₀).2.1]
    exact unit_path hh (hu i) ((hz z₀).mpr (Int.ModEq.refl _)) _
  · intro w
    simp only [hz,endpoint_class]

end Ternary.Sync
end
end
