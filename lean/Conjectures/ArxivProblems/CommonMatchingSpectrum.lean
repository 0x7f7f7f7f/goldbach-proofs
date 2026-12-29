import Mathlib

namespace CMS
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {S B I : Finset V} {j k d : ℕ}

def inc (A B : Finset V) : ℝ := if A ⊆ B then 1 else 0

theorem restrict_sum (h : B ⊆ S) (k : ℕ) (f : Finset V → ℝ) :
    (∑ A ∈ S.powersetCard k, inc A B * f A) = ∑ A ∈ B.powersetCard k, f A := by
  have eq : (S.powersetCard k).filter (· ⊆ B) = B.powersetCard k := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun x => ⟨x.2,x.1.2⟩, fun x => ⟨⟨x.1.trans h,x.2⟩,x.1⟩⟩
  rw [← eq, sum_filter]
  simp only [inc, ite_mul, one_mul, zero_mul]

def liftF (S : Finset V) (j : ℕ) (f : Finset V → ℝ) (B : Finset V) :=
  ∑ A ∈ S.powersetCard j, inc A B * f A

def Harm (S : Finset V) (j : ℕ) (f : Finset V → ℝ) : Prop :=
  ∀ I : Finset V, I.card < j → ∑ A ∈ S.powersetCard j, inc I A * f A = 0

lemma diagonal (f : Finset V → ℝ) (h : B ∈ S.powersetCard j) : liftF S j f B = f B := by
  unfold liftF
  rw [sum_eq_single_of_mem B h]
  · simp [inc]
  intro A ha ne
  have hn : ¬ A ⊆ B := fun g => ne (eq_of_subset_of_card_le g
    ((mem_powersetCard.mp h).2.trans (mem_powersetCard.mp ha).2.symm).le)
  simp [inc,hn]

lemma avoid (ha : I ⊆ S) (B : Finset V) :
    inc I (S \ B) = ∑ T ∈ B.powerset, (-1:ℝ)^T.card * inc T I := by
  have eq : B.powerset.filter (· ⊆ I) = (B ∩ I).powerset := by
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => subset_inter h.1 h.2, fun h => ⟨h.trans inter_subset_left,h.trans inter_subset_right⟩⟩
  have e : I ⊆ S \ B ↔ B ∩ I = ∅ := by
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (mem_sdiff.mp (h (mem_inter.mp hx).2)).2 (mem_inter.mp hx).1
    · intro h x hx
      exact mem_sdiff.mpr ⟨ha hx,fun hb => by
        have : x ∈ B ∩ I := mem_inter.mpr ⟨hb,hx⟩
        simp [h] at this⟩
  simp only [inc,mul_ite,mul_one,mul_zero,← sum_filter,eq,e]
  have p := prod_one_add (f := fun _ : V => (-1:ℝ)) (B ∩ I)
  simp only [prod_const] at p
  rw [← p]
  by_cases z : B ∩ I = ∅
  · simp [z]
  · simp [z,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr z)]

lemma complement {f : Finset V → ℝ} (hf : Harm S j f) (B : Finset V) :
    liftF S j f (S \ B) = (-1:ℝ)^j * liftF S j f B := by
  unfold liftF
  calc
    _ = ∑ A ∈ S.powersetCard j, ∑ T ∈ B.powerset, (-1:ℝ)^T.card * (inc T A * f A) := by
      refine sum_congr rfl fun A ha => ?_
      rw [avoid (mem_powersetCard.mp ha).1, sum_mul]
      simp only [mul_assoc]
    _ = ∑ T ∈ B.powerset, ∑ A ∈ S.powersetCard j, (-1:ℝ)^j * ((if T = A then 1 else 0) * f A) := by
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rcases lt_trichotomy T.card j with h|h|h
      · rw [← mul_sum,hf T h,mul_zero]
        symm
        refine sum_eq_zero fun A ha => ?_
        have hn : T ≠ A := fun g => h.ne ((congrArg card g).trans (mem_powersetCard.mp ha).2)
        simp [hn]
      · refine sum_congr rfl fun A ha => ?_
        have e : T ⊆ A ↔ T = A := ⟨fun g => eq_of_subset_of_card_le g
          ((mem_powersetCard.mp ha).2.trans h.symm).le,fun g => g ▸ Subset.rfl⟩
        simp only [inc,e,h]
      · refine sum_congr rfl fun A ha => ?_
        have hn : ¬ T ⊆ A := fun g => h.not_ge ((card_le_card g).trans (mem_powersetCard.mp ha).2.le)
        have ne : T ≠ A := fun e => hn (e ▸ Subset.rfl)
        simp [inc,hn,ne]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun A ha => ?_
      rw [← mul_sum,← sum_mul]
      simp [inc,mem_powerset]

def R (a c j : ℕ) : ℝ := (c.choose j : ℝ) / a.choose j

def U (S : Finset V) (k d : ℕ) (f : Finset V → ℝ) (B : Finset V) :=
  liftF S k f B / d.choose k

def L (S : Finset V) (k d : ℕ) (f : Finset V → ℝ) (A : Finset V) :=
  (∑ B ∈ S.powersetCard d, inc A B * f B) / (S.card-k).choose (S.card-d)

lemma chain (I B : Finset V) (k : ℕ) (hi : I.card ≤ k) :
    (∑ A ∈ B.powersetCard k, inc I A) =
      ((B.card-I.card).choose (k-I.card) : ℝ) * inc I B := by
  by_cases sub : I ⊆ B
  · have eq : ((B.powersetCard k).filter (I ⊆ ·)).card = ((B \ I).powersetCard (k-I.card)).card := by
      refine card_bij' (fun A _ => A \ I) (fun T _ => T ∪ I) ?_ ?_ ?_ ?_
      · intro A ha
        obtain ⟨ha,h⟩ := mem_filter.mp ha
        obtain ⟨a,c⟩ := mem_powersetCard.mp ha
        exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨a (mem_sdiff.mp hx).1,
          (mem_sdiff.mp hx).2⟩,by rw [card_sdiff_of_subset h,c]⟩
      · intro T ht
        obtain ⟨a,c⟩ := mem_powersetCard.mp ht
        have dis : Disjoint T I := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (a hx)).2
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (a.trans sdiff_subset) sub,
          by rw [card_union_of_disjoint dis,c,Nat.sub_add_cancel hi]⟩,subset_union_right⟩
      · intro A ha
        have h := (mem_filter.mp ha).2
        ext x
        simp only [mem_union,mem_sdiff]
        by_cases p : x ∈ I
        · simp [p,h p]
        · simp [p]
      · intro T ht
        have h := (mem_powersetCard.mp ht).1
        ext x
        simp only [mem_sdiff,mem_union]
        by_cases p : x ∈ T
        · simp [p,(mem_sdiff.mp (h p)).2]
        · simp [p]
    unfold inc
    rw [if_pos sub,mul_one,← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq,card_powersetCard,card_sdiff_of_subset sub]
  · rw [show inc I B = 0 by simp [inc,sub],mul_zero]
    exact sum_eq_zero fun A ha => if_neg (fun h => sub (h.trans (mem_powersetCard.mp ha).1))

lemma ratio {a b c : ℕ} (h : b ≤ a) (g : c ≤ a) (w : c ≤ b) :
    (((a-c).choose (b-c) : ℝ) / a.choose b) = R a b c := by
  have e : (a.choose c : ℝ) * (a-c).choose (b-c) = (a.choose b : ℝ) * b.choose c := by
    exact_mod_cast (show a.choose b * b.choose c = a.choose c * (a-c).choose (b-c) from Nat.choose_mul w).symm
  unfold R
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos h).ne')
    (by exact_mod_cast (Nat.choose_pos g).ne')).mpr
  linarith

lemma up_lift (f : Finset V → ℝ) (h : B ∈ S.powersetCard d) (hk : k ≤ d) :
    U S k d (liftF S j f) B = R d k j * liftF S j f B := by
  obtain ⟨sub,c⟩ := mem_powersetCard.mp h
  unfold U liftF
  rw [restrict_sum sub]
  rw [sum_comm,sum_div,mul_sum]
  refine sum_congr rfl fun I hi => ?_
  have ci := (mem_powersetCard.mp hi).2
  rw [← sum_mul]
  by_cases w : j ≤ k
  · rw [chain I B k (ci.trans_le w),ci,c,← ratio hk (w.trans hk) w]
    ring
  · have z : (∑ A ∈ B.powersetCard k, inc I A) = 0 := by
      refine sum_eq_zero fun A ha => ?_
      exact if_neg fun s => w (ci.symm.trans_le ((card_le_card s).trans (mem_powersetCard.mp ha).2.le))
    simp [z,R,Nat.choose_eq_zero_of_lt (lt_of_not_ge w)]

lemma flip_sum (f : Finset V → ℝ) (ha : I ∈ S.powersetCard k) (hd : d ≤ S.card) :
    L S k d f I = U S (S.card-d) (S.card-k) (fun A => f (S \ A)) (S \ I) := by
  obtain ⟨si,ci⟩ := mem_powersetCard.mp ha
  have inv (A : Finset V) (h : A ⊆ S) : S \ (S \ A) = A := by
    ext x
    simp only [mem_sdiff]
    by_cases p : x ∈ A
    · simp [p,h p]
    · simp [p]
  unfold L U liftF
  congr 1
  refine sum_bij' (fun A _ => S \ A) (fun A _ => S \ A) ?_ ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset s,c]⟩
  · intro A ha
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset s,c]; omega⟩
  · exact fun A ha => inv A (mem_powersetCard.mp ha).1
  · exact fun A ha => inv A (mem_powersetCard.mp ha).1
  · intro A ha
    have e : I ⊆ A ↔ S \ A ⊆ S \ I := by
      constructor
      · intro h x hx
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun p => (mem_sdiff.mp hx).2 (h p)⟩
      · intro h x hx
        by_contra p
        exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨si hx,p⟩))).2 hx
    simp only [inv A (mem_powersetCard.mp ha).1]
    simp only [inc,e]

lemma down_lift {f : Finset V → ℝ} (hf : Harm S j f) (ha : I ∈ S.powersetCard k)
    (hk : k ≤ d) (hd : d ≤ S.card) :
    L S k d (liftF S j f) I = R (S.card-k) (S.card-d) j * liftF S j f I := by
  have mem : S \ I ∈ S.powersetCard (S.card-k) := mem_powersetCard.mpr
    ⟨sdiff_subset,by rw [card_sdiff_of_subset (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2]⟩
  rw [flip_sum _ ha hd]
  have e : (fun A => liftF S j f (S \ A)) = fun A => (-1:ℝ)^j * liftF S j f A :=
    funext (complement hf)
  rw [e]
  have scale (r : ℝ) (g : Finset V → ℝ) (a b : ℕ) (X : Finset V) :
      U S a b (fun A => r * g A) X = r * U S a b g X := by
    unfold U liftF
    rw [← mul_div_assoc,mul_sum]
    exact congrArg (fun x : ℝ => x / b.choose a) (sum_congr rfl fun _ _ => by ring)
  rw [scale, up_lift _ mem (by omega),complement hf]
  have z : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  linear_combination R (S.card-k) (S.card-d) j * liftF S j f I * z

def avg (S : Finset V) (k : ℕ) (f : Finset V → ℝ) :=
  (∑ A ∈ S.powersetCard k, f A) / S.card.choose k

lemma adj (f g : Finset V → ℝ) (hk : k ≤ d) (hd : d ≤ S.card) :
    avg S d (fun B => U S k d f B * g B) = avg S k (fun A => f A * L S k d g A) := by
  have e : (S.card.choose d : ℝ) * d.choose k =
      (S.card.choose k : ℝ) * (S.card-k).choose (S.card-d) := by
    have q := Nat.choose_symm (show d-k ≤ S.card-k by omega)
    rw [show S.card-k-(d-k) = S.card-d by omega] at q
    rw [q]
    exact_mod_cast Nat.choose_mul hk
  unfold avg U L liftF
  simp only [div_mul_eq_mul_div,← mul_div_assoc,← sum_div]
  simp only [div_div, sum_mul,mul_sum]
  rw [mul_comm (d.choose k : ℝ), e, mul_comm (S.card.choose k : ℝ),sum_comm]
  congr 1
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  ring

def annih (S : Finset V) (k j : ℕ) (f : Finset V → ℝ) : Prop :=
  ∀ I ∈ S.powerset, I.card < j → ∑ A ∈ S.powersetCard k, inc I A * f A = 0

lemma step {f : Finset V → ℝ} (hf : annih S k j f) (hj : j ≤ k) (hk : 2*k ≤ S.card) :
    ∃ g, Harm S j g ∧ annih S k (j+1) (fun A => f A - liftF S j g A) := by
  let r := R (S.card-j) (S.card-k) j
  have hr : 0 < r := div_pos (by exact_mod_cast Nat.choose_pos (show j ≤ S.card-k by omega))
    (by exact_mod_cast Nat.choose_pos (show j ≤ S.card-j by omega))
  let g := fun I => L S j k f I / r
  have hg : Harm S j g := by
    intro I hi
    let c := ((k-I.card).choose (j-I.card) : ℝ)
    have aux : (∑ T ∈ S.powersetCard j, inc I T * (∑ A ∈ S.powersetCard k, inc T A * f A)) =
        c * ∑ A ∈ S.powersetCard k, inc I A * f A := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun A ha => ?_
      obtain ⟨sub,ca⟩ := mem_powersetCard.mp ha
      calc
        _ = (∑ T ∈ S.powersetCard j, inc T A * inc I T) * f A := by
          rw [sum_mul]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [restrict_sum sub,chain I A j hi.le,ca,mul_assoc]
    have z : (∑ A ∈ S.powersetCard k, inc I A * f A) = 0 := by
      by_cases h : I ⊆ S
      · exact hf I (mem_powerset.mpr h) hi
      · refine sum_eq_zero fun A ha => ?_
        have hn : ¬ I ⊆ A := fun s => h (s.trans (mem_powersetCard.mp ha).1)
        simp [inc,hn]
    simp only [g,L,← mul_div_assoc,← sum_div,aux,z,mul_zero,zero_div]
  refine ⟨g,hg,?_⟩
  intro I hi ci
  have mem : I ∈ S.powersetCard I.card := mem_powersetCard.mpr ⟨mem_powerset.mp hi,rfl⟩
  have e := down_lift hg mem (show I.card ≤ k by omega) (by omega)
  have v : L S I.card k f I = L S I.card k (liftF S j g) I := by
    rw [e]
    by_cases eq : I.card = j
    · rw [eq,diagonal g (mem_powersetCard.mpr ⟨mem_powerset.mp hi,eq⟩)]
      exact (mul_div_cancel₀ _ hr.ne').symm
    · have z : liftF S j g I = 0 := by
        refine sum_eq_zero fun T ht => ?_
        have hn : ¬ T ⊆ I := fun s => by
          have := card_le_card s
          have := (mem_powersetCard.mp ht).2
          omega
        simp [inc,hn]
      rw [z,mul_zero,L,hf I hi (by omega),zero_div]
  have p : (0:ℝ) < (S.card-I.card).choose (S.card-k) := by
    exact_mod_cast Nat.choose_pos (show S.card-k ≤ S.card-I.card by omega)
  simp only [mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr ((div_left_inj' p.ne').mp v)

lemma decomp (S : Finset V) (f : Finset V → ℝ) (hk : 2*k ≤ S.card) (p : ℕ) (hp : p ≤ k+1) :
    ∃ g : ℕ → Finset V → ℝ, (∀ j, Harm S j (g j)) ∧
      annih S k p (fun A => f A - ∑ j ∈ range p, liftF S j (g j) A) := by
  induction p with
  | zero =>
    exact ⟨fun _ _ => 0,fun _ _ _ => by simp,fun _ _ h => by omega⟩
  | succ p ih =>
    obtain ⟨g,hg,h⟩ := ih (by omega)
    obtain ⟨w,hw,q⟩ := step h (by omega) hk
    let u := Function.update g p w
    have up : u p = w := Function.update_self _ _ _
    have off (i : ℕ) (ne : i ≠ p) : u i = g i := Function.update_of_ne ne _ _
    refine ⟨u,?_,?_⟩
    · intro i
      by_cases a : i = p
      · rw [a,up]; exact hw
      · rw [off i a]; exact hg i
    · have eq (A : Finset V) : f A - (∑ j ∈ range (p+1), liftF S j (u j) A) =
          f A - (∑ j ∈ range p, liftF S j (g j) A) - liftF S p w A := by
        rw [sum_range_succ,up,← sub_sub]
        have e : (∑ j ∈ range p, liftF S j (u j) A) = ∑ j ∈ range p, liftF S j (g j) A := by
          exact sum_congr rfl fun i hi => by rw [off i (mem_range.mp hi).ne]
        rw [e]
      simp_rw [eq]
      exact q

lemma avg_eq {f g : Finset V → ℝ} (h : ∀ A ∈ S.powersetCard k, f A = g A) :
    avg S k f = avg S k g := by unfold avg; rw [sum_congr rfl h]

lemma orth {i : ℕ} {f : Finset V → ℝ} (hf : Harm S j f) (g : Finset V → ℝ)
    (h : i < j) (hj : j ≤ k) (hk : k ≤ S.card) :
    avg S k (fun A => liftF S i g A * liftF S j f A) = 0 := by
  have a := adj (S:=S) g (liftF S j f) (h.le.trans hj) hk
  have z : avg S i (fun A => g A * L S i k (liftF S j f) A) = 0 := by
    unfold avg
    rw [sum_eq_zero,zero_div]
    intro A ha
    rw [down_lift hf ha (h.le.trans hj) hk]
    have q : liftF S j f A = 0 := by
      rw [liftF,restrict_sum (mem_powersetCard.mp ha).1]
      apply sum_eq_zero
      intro T ht
      obtain ⟨s,c⟩ := mem_powersetCard.mp ht
      have := card_le_card s
      have := (mem_powersetCard.mp ha).2
      omega
    rw [q,mul_zero,mul_zero]
  rw [z] at a
  have p : (k.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (h.le.trans hj)).ne'
  simp only [avg,U,div_mul_eq_mul_div,← sum_div,div_right_comm _ (k.choose i : ℝ) (S.card.choose k : ℝ)] at a
  exact (div_eq_zero_iff.mp a).resolve_right p

lemma expand (f : Finset V → ℝ) (g : ℕ → Finset V → ℝ) (c : ℕ → ℝ)
    (F : Finset V → ℝ) (h : ∀ A ∈ S.powersetCard k, F A = ∑ i ∈ range (k+1), c i * liftF S i (g i) A) :
    avg S k (fun A => f A * F A) = ∑ i ∈ range (k+1), c i * avg S k (fun A => f A * liftF S i (g i) A) := by
  trans avg S k (fun A => f A * ∑ i ∈ range (k+1), c i * liftF S i (g i) A)
  · exact avg_eq fun A ha => by rw [h A ha]
  unfold avg
  simp only [mul_sum,← mul_div_assoc,← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma spectral (S : Finset V) (f : Finset V → ℝ) (hk : 2*k ≤ S.card) :
    ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ (∑ j ∈ range (k+1), e j) = avg S k (fun A => f A ^ 2) ∧
      (∀ d, k ≤ d → k+d ≤ S.card → avg S d (fun B => U S k d f B ^ 2) =
        ∑ j ∈ range (k+1), R d k j * R (S.card-k) (S.card-d) j * e j) ∧
      (∀ t, t ≤ k → avg S t (fun I => L S t k f I ^ 2) =
        ∑ j ∈ range (k+1), R k t j * R (S.card-t) (S.card-k) j * e j) ∧
      avg S k (fun A => f A * U S k (S.card-k) f (S \ A)) =
        ∑ j ∈ range (k+1), R (S.card-k) k j * (-1:ℝ)^j * e j := by
  obtain ⟨g,hg,h⟩ := decomp S f hk (k+1) le_rfl
  let J := range (k+1)
  let v := fun i => liftF S i (g i)
  have rep (A : Finset V) (ha : A ∈ S.powersetCard k) : f A = ∑ i ∈ J, v i A := by
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    have q := h A (mem_powerset.mpr s) (by omega)
    rw [sum_eq_single_of_mem A ha] at q
    · simp only [inc,Subset.rfl,if_true,one_mul,sub_eq_zero] at q
      exact q
    · intro B hb ne
      have hn : ¬ A ⊆ B := fun t => ne (eq_of_subset_of_card_le t ((mem_powersetCard.mp hb).2.trans c.symm).le).symm
      simp [inc,hn]
  let e := fun i => avg S k (fun A => f A * v i A)
  have up (d : ℕ) (hd : k ≤ d) (B : Finset V) (hb : B ∈ S.powersetCard d) :
      U S k d f B = ∑ i ∈ J, R d k i * v i B := by
    unfold U liftF
    trans (∑ A ∈ S.powersetCard k, ∑ i ∈ J, inc A B * v i A) / d.choose k
    · congr 1
      exact sum_congr rfl fun A ha => by rw [rep A ha,mul_sum]
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun i _ => up_lift (g i) hb hd
  have dn (t : ℕ) (ht : t ≤ k) (I : Finset V) (hi : I ∈ S.powersetCard t) :
      L S t k f I = ∑ i ∈ J, R (S.card-t) (S.card-k) i * v i I := by
    unfold L
    trans (∑ A ∈ S.powersetCard k, ∑ i ∈ J, inc I A * v i A) / (S.card-t).choose (S.card-k)
    · congr 1
      exact sum_congr rfl fun A ha => by rw [rep A ha,mul_sum]
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun i _ => down_lift (hg i) hi ht (by omega)
  refine ⟨fun i => if i ∈ J then e i else 0,?_,?_⟩
  · intro i
    change 0 ≤ if i ∈ J then e i else 0
    split
    · rename_i hi
      have ik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have ee : e i = avg S k (fun A => v i A * v i A) := by
        calc
          _ = avg S k (fun A => v i A * f A) := avg_eq fun _ _ => mul_comm _ _
          _ = ∑ j ∈ J, (1:ℝ) * avg S k (fun A => v i A * v j A) :=
            expand (v i) g (fun _ => 1) f (fun A ha => by simpa only [one_mul] using rep A ha)
          _ = _ := by
            rw [sum_eq_single_of_mem i hi,one_mul]
            intro j hj ne
            rw [one_mul]
            rcases lt_or_gt_of_ne ne with l|l
            · exact (avg_eq (S:=S) (k:=k) (g:=fun A => v j A * v i A) (fun _ _ => mul_comm _ _)).trans
                (orth (hg i) (g j) l ik (by omega))
            · exact orth (hg j) (g i) l (Nat.le_of_lt_succ (mem_range.mp hj)) (by omega)
      rw [ee]
      exact div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have eval (c : ℕ → ℝ) (F : Finset V → ℝ)
      (a : ∀ A ∈ S.powersetCard k, F A = ∑ i ∈ J, c i * v i A) :
      avg S k (fun A => f A * F A) = ∑ i ∈ J, c i * (if i ∈ J then e i else 0) := by
    rw [expand f g c F a]
    exact sum_congr rfl fun i hi => by rw [if_pos hi]
  refine ⟨?_,?_,?_,?_⟩
  · have q := eval (fun _ => 1) f (fun A ha => by simpa only [one_mul] using rep A ha)
    simpa only [one_mul,sq] using q.symm
  · intro d hd hn
    simp only [sq]
    rw [adj f (U S k d f) hd (by omega : d ≤ S.card)]
    apply eval
    intro A ha
    unfold L
    trans (∑ B ∈ S.powersetCard d, ∑ i ∈ J, R d k i * (inc A B * v i B)) / (S.card-k).choose (S.card-d)
    · congr 1
      refine sum_congr rfl fun B hb => ?_
      rw [up d hd B hb,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,mul_div_assoc,mul_assoc]
    exact congrArg (fun x => R d k i * x) (down_lift (hg i) ha hd (by omega))
  · intro t ht
    simp only [sq]
    rw [← adj (L S t k f) f ht (by omega : k ≤ S.card)]
    trans avg S k (fun A => f A * U S t k (L S t k f) A)
    · exact avg_eq fun _ _ => mul_comm _ _
    apply eval
    intro A ha
    unfold U liftF
    trans (∑ B ∈ S.powersetCard t, ∑ i ∈ J, R (S.card-t) (S.card-k) i * (inc B A * v i B)) / k.choose t
    · congr 1
      refine sum_congr rfl fun B hb => ?_
      rw [dn t ht B hb,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,mul_div_assoc,mul_comm (R k t i),mul_assoc]
    exact congrArg (fun x => R (S.card-t) (S.card-k) i * x) (up_lift (g i) ha ht)
  · apply eval
    intro A ha
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    rw [up _ (by omega : k ≤ S.card-k) _ (mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset s,c]⟩)]
    refine sum_congr rfl fun i _ => ?_
    unfold v
    rw [complement (hg i),mul_assoc]

def E (s : Finset V) (r : ℕ) (x : V → ℝ) := ∑ T ∈ s.powersetCard r, ∏ i ∈ T, x i

lemma point (s : Finset V) (r : ℕ) (F : Finset V → V → ℝ) :
    (∑ T ∈ s.powersetCard (r+1), ∑ i ∈ T, F T i) =
    ∑ i ∈ s, ∑ T ∈ (s.erase i).powersetCard r, F (insert i T) i := by
  trans ∑ T ∈ s.powersetCard (r+1), ∑ i ∈ s, if i ∈ T then F T i else 0
  · refine sum_congr rfl fun T ht => ?_
    rw [← sum_filter,show s.filter (· ∈ T) = T from by
      ext i
      exact mem_filter.trans ⟨And.right,fun hi => ⟨(mem_powersetCard.mp ht).1 hi,hi⟩⟩]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  refine sum_bij' (fun T _ => T.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨h,p⟩ := mem_filter.mp ht
    obtain ⟨a,c⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨erase_subset_erase i a,by rw [card_erase_of_mem p,c];omega⟩
  · intro T ht
    obtain ⟨a,c⟩ := mem_powersetCard.mp ht
    have n : i ∉ T := fun h => notMem_erase i s (a h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (a.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem n,c]⟩,mem_insert_self _ _⟩
  · exact fun T ht => insert_erase (mem_filter.mp ht).2
  · intro T ht
    exact erase_insert (fun h => notMem_erase i s ((mem_powersetCard.mp ht).1 h))
  · intro T ht
    rw [insert_erase (mem_filter.mp ht).2]

lemma weighted (s : Finset V) (r : ℕ) (x y : V → ℝ) :
    (∑ T ∈ s.powersetCard (r+1), (∏ i ∈ T, x i) * ∑ i ∈ T, y i) =
      ∑ i ∈ s, x i * y i * E (s.erase i) r x := by
  simp only [mul_sum]
  rw [point s r (fun T i => (∏ j ∈ T, x j) * y i)]
  refine sum_congr rfl fun i _ => ?_
  rw [E,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have n : i ∉ T := fun h => notMem_erase i s ((mem_powersetCard.mp ht).1 h)
  rw [prod_insert n]
  ring

lemma countE (s : Finset V) (r : ℕ) (x : V → ℝ) :
    ((r:ℝ)+1) * E s (r+1) x = ∑ i ∈ s, x i * E (s.erase i) r x := by
  have q := weighted s r x (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at q
  rw [← q,E,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [(mem_powersetCard.mp ht).2,Nat.cast_add,Nat.cast_one,mul_comm]

lemma splitE (s : Finset V) (r : ℕ) (x : V → ℝ) {i : V} (hi : i ∈ s) :
    E s (r+1) x = E (s.erase i) (r+1) x + x i * E (s.erase i) r x := by
  have e := weighted s r x (fun j => if i = j then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,if_pos hi] at e
  unfold E at *
  have h : (s.erase i).powersetCard (r+1) = (s.powersetCard (r+1)).filter (i ∉ ·) := by
    ext T
    simp only [mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨a,c⟩
      exact ⟨⟨a.trans (erase_subset _ _),c⟩,fun p => notMem_erase _ _ (a p)⟩
    · rintro ⟨⟨a,c⟩,p⟩
      exact ⟨fun j hj => mem_erase.mpr ⟨fun eq => p (eq ▸ hj),a hj⟩,c⟩
  rw [h,sum_filter,← e,← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases p : i ∈ T <;> simp [p]

lemma bias (s : Finset V) (r : ℕ) (x : V → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i) * (∑ i ∈ s, x i * x i * E (s.erase i) r x) ≤
      (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i * E (s.erase i) r x) := by
  let z := fun i => E (s.erase i) r x
  have a (i : V) (hi : i ∈ s) (j : V) (hj : j ∈ s) : 0 ≤ (x i - x j) * (z j - z i) := by
    by_cases h : i = j
    · simp [h]
    unfold z
    cases r with
    | zero => simp [E]
    | succ r =>
      rw [splitE _ r x (mem_erase.mpr ⟨h,hi⟩ : i ∈ s.erase j),
        splitE _ r x (mem_erase.mpr ⟨Ne.symm h,hj⟩ : j ∈ s.erase i),erase_right_comm]
      have nn : 0 ≤ E ((s.erase i).erase j) r x := by
        apply sum_nonneg
        intro T ht
        exact prod_nonneg fun t h => hx t (mem_of_mem_erase (mem_of_mem_erase ((mem_powersetCard.mp ht).1 h)))
      nlinarith only [mul_nonneg (sq_nonneg (x i-x j)) nn]
  let F := fun i j => x i ^ 2 * (x j * z j) - x i * (x j * x j * z j)
  have nn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (F i j + F j i) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    unfold F
    linarith only [mul_nonneg (mul_nonneg (hx i hi) (hx j hj)) (a i hi j hj)]
  simp only [sum_add_distrib] at nn
  have swap : (∑ i ∈ s, ∑ j ∈ s, F j i) = ∑ i ∈ s, ∑ j ∈ s, F i j := sum_comm
  rw [swap] at nn
  simp only [F,z,sum_sub_distrib,← mul_sum,← sum_mul] at nn
  linarith only [nn]

lemma extendE (s : Finset V) (r : ℕ) (x : V → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ((∑ i ∈ s, x i)^2 - (r:ℝ) * ∑ i ∈ s, x i^2) * E s r x ≤
    (∑ i ∈ s, x i) * ((r:ℝ)+1) * E s (r+1) x := by
  have recE : ((r:ℝ)+1) * E s (r+1) x = (∑ i ∈ s, x i) * E s r x -
      ∑ T ∈ s.powersetCard r, (∏ i ∈ T, x i) * ∑ i ∈ T, x i := by
    rw [countE]
    cases r with
    | zero => simp [E]
    | succ r =>
      rw [weighted,sum_mul,← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [splitE s r x hi]
      ring
  rw [mul_assoc,recE]
  cases r with
  | zero => simp [E,sq]
  | succ r =>
    rw [weighted,Nat.cast_succ]
    have a := bias s r x hx
    rw [← countE] at a
    linarith only [a]

lemma pairE (s : Finset V) (x : V → ℝ) :
    2 * E s 2 x = (∑ i ∈ s, x i)^2 - ∑ i ∈ s, x i^2 := by
  have one (u : Finset V) : E u 1 x = ∑ i ∈ u, x i := by
    simpa [show ∀ t : Finset V, E t 0 x = 1 from fun t => by simp [E]] using countE u 0 x
  have h := countE s 1 x
  norm_num at h
  rw [h,sq,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [one,← add_sum_erase s x hi]
  ring

lemma prod_bound (s : Finset V) (m : ℕ) (x : V → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hm : 1 ≤ m) (hb : m < s.card) :
    (max 0 (((∑ i ∈ s, x i)^2 - (m:ℝ) * ∑ i ∈ s, x i^2) /
      ((s.card:ℝ)*(s.card-m))))^(m+1) ≤ (E s (m+1) x / s.card.choose (m+1))^2 := by
  let b : ℝ := s.card
  let a := ∑ i ∈ s, x i
  let q := ∑ i ∈ s, x i^2
  let p (r : ℕ) := E s r x / (s.card.choose r : ℝ)
  let w := (a^2 - m*q) / (b*(b-m))
  change (max 0 w)^(m+1) ≤ p (m+1)^2
  by_cases hw : w ≤ 0
  · rw [max_eq_left hw,zero_pow (by omega : m+1 ≠ 0)]
    exact sq_nonneg _
  have wp := lt_of_not_ge hw
  rw [max_eq_right wp.le]
  have bm : (m:ℝ) < b := by unfold b; exact_mod_cast hb
  have bp : 0 < b := lt_of_le_of_lt (Nat.cast_nonneg _) bm
  have cp : 0 < b*(b-m) := mul_pos bp (sub_pos.mpr bm)
  have we : w*(b*(b-m)) = a^2 - m*q := div_mul_cancel₀ _ cp.ne'
  have aq : a^2 ≤ b*q := by
    simpa [a,b,q] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) x
  have qn : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have ap : 0 < a := by
    have an : 0 ≤ a := sum_nonneg hx
    by_contra! h
    have z := le_antisymm h an
    rw [z] at we
    nlinarith [mul_pos wp cp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) qn]
  have pn (r : ℕ) : 0 ≤ p r := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun T ht => prod_nonneg fun i hi => hx i ((mem_powersetCard.mp ht).1 hi)
  have incP (r : ℕ) (hr : r ≤ m) :
      (a^2 - (r:ℝ)*q) * p r ≤ a*(b-r)*p (r+1) := by
    have h := extendE s r x hx
    have cr : (0:ℝ) < s.card.choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ s.card)
    have cs : (0:ℝ) < s.card.choose (r+1) := by exact_mod_cast Nat.choose_pos (by omega : r+1 ≤ s.card)
    have eq : (s.card.choose (r+1) : ℝ) * (r+1 : ℝ) = (s.card.choose r : ℝ) * (b-r) := by
      unfold b
      have t : s.card.choose (r+1) * (r+1) = s.card.choose r * (s.card-r) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq s.card r
      have u := congrArg (Nat.cast : ℕ → ℝ) t
      push_cast [Nat.cast_sub (by omega : r ≤ s.card)] at u
      exact u
    unfold p
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ cr cs]
    change (a^2 - (r:ℝ)*q) * E s r x ≤ a*((r:ℝ)+1)*E s (r+1) x at h
    linarith only [mul_le_mul_of_nonneg_right h cs.le,congrArg (fun z => a * E s (r+1) x * z) eq]
  have wb : w*b^2 ≤ a^2 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr bm)
    linarith only [congrArg (fun z => b*z) we,mul_le_mul_of_nonneg_left aq (Nat.cast_nonneg (α:=ℝ) m)]
  have wq : w*a^2 ≤ q^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos bp)
    linarith only [mul_le_mul_of_nonneg_right wb (sq_nonneg a),
      pow_le_pow_left₀ (sq_nonneg a) aq 2]
  let y (r : ℕ) := (a^2 - r*q)/(a*(b-r))
  have den (r : ℕ) (hr : r ≤ m) : 0 < a*(b-r) :=
    mul_pos ap (sub_pos.mpr (lt_of_le_of_lt (by exact_mod_cast hr) bm))
  have yn (r : ℕ) (hr : r ≤ m) : 0 ≤ y r := by
    apply div_nonneg _ (den r hr).le
    have mr : (r:ℝ) ≤ m := by exact_mod_cast hr
    linarith only [we,mul_pos wp cp,mul_le_mul_of_nonneg_right mr qn]
  have advance (r : ℕ) (hr : r ≤ m) : y r * p r ≤ p (r+1) := by
    unfold y
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (den r hr)).mpr (by rw [mul_comm (p (r+1))];exact incP r hr)
  have pair (r : ℕ) (hr : r ≤ m) : w ≤ y r * y (m-r) := by
    unfold y
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos (den r hr) (den _ (Nat.sub_le m r))),Nat.cast_sub hr]
    have mr : (r:ℝ) ≤ m := by exact_mod_cast hr
    have u := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr mr)
    linarith only [mul_le_mul_of_nonneg_left wq u,congrArg (fun z => a^2*z) we]
  have bound (r : ℕ) (hr : r ≤ m+1) : (∏ i ∈ range r, y i) ≤ p r := by
    induction r with
    | zero => simp [p,E]
    | succ r ih =>
      rw [prod_range_succ,mul_comm]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (yn r (by omega))).trans (advance r (by omega))
  have rev : (∏ i ∈ range (m+1), y (m-i)) = ∏ i ∈ range (m+1), y i := by
    refine prod_bij' (fun i _ => m-i) (fun i _ => m-i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _;rw [mem_range];omega
    · intro i _;rw [mem_range];omega
    · intro i hi;rw [mem_range] at hi;omega
    · intro i hi;rw [mem_range] at hi;omega
  calc
    _ = ∏ _i ∈ range (m+1), w := by rw [prod_const,card_range]
    _ ≤ ∏ i ∈ range (m+1), y i * y (m-i) := prod_le_prod₀ (fun _ _ => wp.le)
      (fun i hi => pair i (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = (∏ i ∈ range (m+1), y i)^2 := by rw [prod_mul_distrib,rev,sq]
    _ ≤ _ := pow_le_pow_left₀ (prod_nonneg fun i hi => yn i (Nat.le_of_lt_succ (mem_range.mp hi))) (bound _ le_rfl) 2

open scoped Classical

def M (S : Finset V) (k b : ℕ) := ((S.powersetCard k).powersetCard b).filter
  (fun T : Finset (Finset V) => (↑T : Set (Finset V)).PairwiseDisjoint id)

def P (S : Finset V) (k b : ℕ) (f : Finset V → ℝ) :=
  (∑ T ∈ M S k b, ∏ A ∈ T, f A) / (M S k b).card

lemma memM {T : Finset (Finset V)} {b : ℕ} : T ∈ M S k b ↔
    (∀ A ∈ T, A ∈ S.powersetCard k) ∧ T.card = b ∧
    ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B := by
  rw [M,mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨fun _ ha => h.1.1 ha,h.1.2,fun _ ha _ hb => h.2 ha hb⟩,
    fun h => ⟨⟨fun _ => h.1 _,h.2.1⟩,fun _ ha _ hb => h.2.2 _ ha _ hb⟩⟩

lemma peel {T : Finset (Finset V)} {r : ℕ} (ha : B ∈ S.powersetCard k) (hk : 0 < k) :
    insert B T ∈ M S k (r+1) ∧ B ∉ T ↔ T ∈ M (S \ B) k r := by
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp ha
  rw [memM,memM]
  constructor
  · rintro ⟨⟨p,c,l⟩,n⟩
    rw [card_insert_of_notMem n] at c
    refine ⟨?_,by omega,fun A a C t => l A (mem_insert_of_mem a) C (mem_insert_of_mem t)⟩
    intro A a
    obtain ⟨s,e⟩ := mem_powersetCard.mp (p A (mem_insert_of_mem a))
    have dis := l A (mem_insert_of_mem a) B (mem_insert_self _ _) (fun eq => n (eq ▸ a))
    exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨s hx,disjoint_left.mp dis hx⟩,e⟩
  · rintro ⟨p,c,l⟩
    have dis (A : Finset V) (a : A ∈ T) : Disjoint A B := disjoint_left.mpr fun _ hx =>
      (mem_sdiff.mp ((mem_powersetCard.mp (p A a)).1 hx)).2
    have n : B ∉ T := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (cb.symm ▸ hk : 0 < B.card)
      exact disjoint_left.mp (dis B h) hx hx
    refine ⟨⟨?_,by rw [card_insert_of_notMem n,c],?_⟩,n⟩
    · intro A a
      rcases mem_insert.mp a with rfl|t
      · exact mem_powersetCard.mpr ⟨sb,cb⟩
      obtain ⟨s,e⟩ := mem_powersetCard.mp (p A t)
      exact mem_powersetCard.mpr ⟨s.trans sdiff_subset,e⟩
    · intro A a C t ne
      rcases mem_insert.mp a with rfl|a1 <;> rcases mem_insert.mp t with rfl|t
      · exact (ne rfl).elim
      · exact (dis _ t).symm
      · exact dis _ a1
      · exact l _ a1 _ t ne

lemma pointedM (S : Finset V) (k r : ℕ) (hk : 0 < k) (F : Finset (Finset V) → Finset V → ℝ) :
    (∑ T ∈ M S k (r+1), ∑ A ∈ T, F T A) =
    ∑ A ∈ S.powersetCard k, ∑ T ∈ M (S \ A) k r, F (insert A T) A := by
  trans ∑ T ∈ M S k (r+1), ∑ A ∈ S.powersetCard k, if A ∈ T then F T A else 0
  · refine sum_congr rfl fun T ht => ?_
    rw [← sum_filter,show (S.powersetCard k).filter (· ∈ T) = T from by
      ext i
      exact mem_filter.trans ⟨And.right,fun hi => ⟨(memM.mp ht).1 i hi,hi⟩⟩]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  rw [← sum_filter]
  refine sum_bij' (fun T _ => T.erase A) (fun T _ => insert A T) ?_ ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨t,a⟩ := mem_filter.mp ht
    exact (peel ha hk).mp ⟨by rw [insert_erase a];exact t,notMem_erase _ _⟩
  · exact fun T ht => mem_filter.mpr ⟨((peel ha hk).mpr ht).1,mem_insert_self _ _⟩
  · exact fun T ht => insert_erase (mem_filter.mp ht).2
  · exact fun T ht => erase_insert ((peel ha hk).mpr ht).2
  · intro T ht;rw [insert_erase (mem_filter.mp ht).2]

def cnt (n k : ℕ) : ℕ → ℝ
  | 0 => 1
  | r+1 => (n.choose k : ℝ) * cnt (n-k) k r / (r+1 : ℝ)

lemma cnt_pos {n r : ℕ} (h : r*k ≤ n) : 0 < cnt n k r := by
  induction r generalizing n with
  | zero => simp [cnt]
  | succ r ih =>
    rw [Nat.succ_mul] at h
    rw [cnt]
    exact div_pos (mul_pos (by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)) (ih (by omega))) (by positivity)

lemma cardM (S : Finset V) (k r : ℕ) (hk : 0 < k) : ((M S k r).card : ℝ) = cnt S.card k r := by
  induction r generalizing S with
  | zero =>
    have e : M S k 0 = {∅} := by ext T; simp [M]; rintro rfl; simp
    rw [e,card_singleton,Nat.cast_one,cnt]
  | succ r ih =>
    have e := pointedM S k r hk (fun _ _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at e
    rw [cnt,eq_div_iff (by positivity : (r:ℝ)+1 ≠ 0)]
    calc
      _ = ∑ T ∈ M S k (r+1), (T.card:ℝ) := by
        symm
        trans ∑ _T ∈ M S k (r+1), ((r:ℝ)+1)
        · exact sum_congr rfl fun T ht => by rw [(memM.mp ht).2.1,Nat.cast_succ]
        rw [sum_const,nsmul_eq_mul]
      _ = _ := by
        rw [e]
        trans ∑ _A ∈ S.powersetCard k, cnt (S.card-k) k r
        · refine sum_congr rfl fun A ha => ?_
          rw [ih,card_sdiff_of_subset (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2]
        rw [sum_const,nsmul_eq_mul,card_powersetCard]

lemma recurP (S : Finset V) (k r : ℕ) (hk : 0 < k) (f : Finset V → ℝ) :
    P S k (r+1) f = avg S k (fun A => f A * P (S \ A) k r f) := by
  let X := fun T : Finset (Finset V) => ∏ A ∈ T, f A
  have eq : (∑ T ∈ M S k (r+1), X T) * ((r:ℝ)+1) =
      ∑ A ∈ S.powersetCard k, f A * ∑ T ∈ M (S \ A) k r, X T := by
    trans ∑ T ∈ M S k (r+1), ∑ _A ∈ T, X T
    · rw [sum_mul]
      exact sum_congr rfl fun T ht => by rw [sum_const,nsmul_eq_mul,(memM.mp ht).2.1,Nat.cast_succ,mul_comm]
    rw [pointedM S k r hk (fun T _ => X T)]
    refine sum_congr rfl fun A ha => ?_
    rw [mul_sum]
    exact sum_congr rfl fun T ht => prod_insert ((peel ha hk).mpr ht).2
  unfold P avg
  rw [cardM _ _ _ hk,cnt,div_div_eq_mul_div]
  change (∑ T ∈ M S k (r+1), X T) * ((r:ℝ)+1) / _ = _
  rw [eq,mul_comm (S.card.choose k : ℝ),← div_div,sum_div]
  congr 1
  refine sum_congr rfl fun A ha => ?_
  dsimp only
  rw [cardM _ _ _ hk,card_sdiff_of_subset (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2,mul_div_assoc]

lemma oneP (S : Finset V) (hk : 0 < k) (f : Finset V → ℝ) : P S k 1 f = avg S k f := by
  have zero (C : Finset V) : P C k 0 f = 1 := by
    have e : M C k 0 = {∅} := by ext T; simp [M]; rintro rfl; simp
    simp [P,e]
  rw [recurP S k 0 hk]
  simp only [zero,mul_one]

lemma Uavg (f : Finset V → ℝ) (ha : B ∈ S.powersetCard d) :
    U S k d f B = avg B k f := by
  unfold U liftF avg
  rw [restrict_sum (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2]

lemma mix (f : Finset V → ℝ) (hk : k ≤ d) (hd : d ≤ S.card) :
    avg S d (fun B => avg B k f) = avg S k f := by
  have a := adj (S:=S) f (fun _ => 1) hk hd
  simp only [mul_one] at a
  trans avg S d (U S k d f)
  · exact avg_eq fun _ h => (Uavg f h).symm
  rw [a]
  refine avg_eq fun A ha => ?_
  rw [flip_sum _ ha hd,Uavg _ (mem_powersetCard.mpr ⟨sdiff_subset,by
    rw [card_sdiff_of_subset (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2]⟩ : S \ A ∈ S.powersetCard (S.card-k))]
  have p := Nat.choose_pos (show S.card-d ≤ S.card-k by omega)
  simp only [avg,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_sdiff_of_subset (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2]
  rw [div_self (by exact_mod_cast p.ne'),mul_one]

lemma removeAvg (g : Finset V → ℝ) (ha : I ∈ S.powersetCard k) (hk : k ≤ d) (hd : d ≤ S.card) :
    L S k d (fun B => g (S \ B)) I = avg (S \ I) (S.card-d) g := by
  rw [flip_sum _ ha hd,Uavg _ (mem_powersetCard.mpr ⟨sdiff_subset,by
    rw [card_sdiff_of_subset (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2]⟩ : S \ I ∈ S.powersetCard (S.card-k))]
  refine avg_eq fun A h => ?_
  have a : A ⊆ S := (mem_powersetCard.mp h).1.trans sdiff_subset
  have eq : S \ (S \ A) = A := by
    ext x
    by_cases p : x ∈ A
    · simp [p,a p]
    · simp [p]
  rw [eq]

lemma reduceP (S : Finset V) (k r d : ℕ) (hk : 0 < k) (hd : r*k ≤ d) (hn : d ≤ S.card)
    (f : Finset V → ℝ) : avg S d (fun B => P B k r f) = P S k r f := by
  induction r generalizing S d with
  | zero =>
    have z (C : Finset V) : P C k 0 f = 1 := by
      have e : M C k 0 = {∅} := by ext T;simp [M]; rintro rfl; simp
      simp [P,e]
    simp only [z,avg,sum_const,nsmul_eq_mul,card_powersetCard,mul_one]
    exact div_self (by exact_mod_cast (Nat.choose_pos hn).ne')
  | succ r ih =>
    rw [Nat.succ_mul] at hd
    simp_rw [recurP _ k r hk]
    let F := fun A B : Finset V => f A * P (B \ A) k r f
    have e : avg S d (fun B => avg B k (fun A => F A B)) =
        avg S k (fun A => L S k d (F A) A) := by
      trans avg S d (fun B => U S k d (fun A => F A B) B)
      · exact avg_eq fun B hb => (Uavg _ hb).symm
      have q := Nat.choose_symm (show d-k ≤ S.card-k by omega)
      rw [show S.card-k-(d-k) = S.card-d by omega] at q
      have c : (S.card.choose d : ℝ) * d.choose k =
          (S.card.choose k : ℝ) * (S.card-k).choose (S.card-d) := by
        rw [q]
        exact_mod_cast Nat.choose_mul (by omega : k ≤ d)
      unfold avg U L liftF
      simp only [← sum_div,div_div]
      rw [mul_comm (d.choose k : ℝ),c,mul_comm (S.card.choose k : ℝ),sum_comm]
    change avg S d (fun B => avg B k (fun A => F A B)) = _
    rw [e]
    refine avg_eq fun A ha => ?_
    have s := (mem_powersetCard.mp ha).1
    have c := (mem_powersetCard.mp ha).2
    have card : (S \ A).card = S.card-k := by rw [card_sdiff_of_subset s,c]
    have flip : L S k d (F A) A = avg (S \ A) (d-k) (fun B => f A * P B k r f) := by
      unfold L avg
      have q := Nat.choose_symm (show d-k ≤ S.card-k by omega)
      rw [show S.card-k-(d-k) = S.card-d by omega] at q
      rw [card,q]
      apply congrArg (fun z : ℝ => z / (S.card-k).choose (d-k))
      simp only [inc,ite_mul,one_mul,zero_mul,← sum_filter]
      refine sum_bij' (fun B _ => B \ A) (fun T _ => T ∪ A) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro B hb
        obtain ⟨hb,h⟩ := mem_filter.mp hb
        obtain ⟨a,e⟩ := mem_powersetCard.mp hb
        exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨a (mem_sdiff.mp hx).1,
          (mem_sdiff.mp hx).2⟩,by rw [card_sdiff_of_subset h,e,c]⟩
      · intro T ht
        obtain ⟨a,e⟩ := mem_powersetCard.mp ht
        have dis : Disjoint T A := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (a hx)).2
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (a.trans sdiff_subset) s,
          by rw [card_union_of_disjoint dis,e,c,Nat.sub_add_cancel (by omega)]⟩,subset_union_right⟩
      · intro B hb
        have h := (mem_filter.mp hb).2
        ext x
        by_cases p : x ∈ A
        · simp [p,h p]
        · simp [p]
      · intro T ht
        have h := (mem_powersetCard.mp ht).1
        ext x
        by_cases p : x ∈ T
        · simp [p,(mem_sdiff.mp (h p)).2]
        · simp [p]
    rw [flip]
    have red := ih (S \ A) (d-k) (by omega) (by omega)
    unfold avg at red ⊢
    rw [← mul_sum,mul_div_assoc,red]

lemma blockP (S : Finset V) (k r d : ℕ) (hk : 0 < k) (hd : k ≤ d) (hn : r*d ≤ S.card)
    (f : Finset V → ℝ) : P S d r (U S k d f) = P S k r f := by
  have dp : 0 < d := hk.trans_le hd
  induction r generalizing S with
  | zero =>
    have z (t : ℕ) : M S t 0 = {∅} := by ext T;simp [M]; rintro rfl; simp
    simp [P,z]
  | succ r ih =>
    rw [Nat.succ_mul] at hn
    let g := fun C : Finset V => P C k r f
    rw [recurP S d r dp,recurP S k r hk]
    trans avg S d (fun B => U S k d f B * g (S \ B))
    · refine avg_eq fun B hb => ?_
      obtain ⟨s,c⟩ := mem_powersetCard.mp hb
      have h : r*d ≤ (S \ B).card := by rw [card_sdiff_of_subset s,c];omega
      apply congrArg (fun z : ℝ => U S k d f B * z)
      unfold g
      rw [← ih (S \ B) h]
      unfold P
      apply congrArg (fun z : ℝ => z / (M (S \ B) d r).card)
      refine sum_congr rfl fun T ht => prod_congr rfl fun A ha => ?_
      have a := (memM.mp ht).1 A ha
      obtain ⟨u,v⟩ := mem_powersetCard.mp a
      rw [Uavg _ (mem_powersetCard.mpr ⟨u.trans sdiff_subset,v⟩ : A ∈ S.powersetCard d),
        Uavg _ (mem_powersetCard.mpr ⟨u,v⟩ : A ∈ (S \ B).powersetCard d)]
    rw [adj f (fun B => g (S \ B)) hd (by omega : d ≤ S.card)]
    refine avg_eq fun A ha => ?_
    rw [removeAvg g ha hd (by omega)]
    have rk := Nat.mul_le_mul_left r hd
    have c := (mem_powersetCard.mp ha).2
    have s := (mem_powersetCard.mp ha).1
    exact congrArg (fun x => f A * x) (reduceP (S \ A) k r (S.card-d) hk (by omega)
      (by rw [card_sdiff_of_subset s,c];omega) f)

lemma family (S : Finset V) (d b r : ℕ) (hd : 0 < d) (hr : r ≤ b) (hn : b*d ≤ S.card)
    (x : Finset V → ℝ) :
    (∑ T ∈ M S d b, E T r x / b.choose r) / (M S d b).card = P S d r x := by
  have all (T : Finset (Finset V)) (ht : T ∈ M S d b) :
      E T r x = ∑ U ∈ M S d r, if U ⊆ T then ∏ A ∈ U, x A else 0 := by
    rw [← sum_filter]
    have e : (M S d r).filter (· ⊆ T) = T.powersetCard r := by
      ext U
      rw [mem_filter,mem_powersetCard,memM]
      obtain ⟨p,c,l⟩ := memM.mp ht
      exact ⟨fun a => ⟨a.2,a.1.2.1⟩,fun a => ⟨⟨fun A h => p A (a.1 h),a.2,
        fun A h B g => l A (a.1 h) B (a.1 g)⟩,a.1⟩⟩
    rw [e];rfl
  have extn (U : Finset (Finset V)) (hu : U ∈ M S d r) :
      (((M S d b).filter (U ⊆ ·)).card : ℝ) = cnt (S.card-r*d) d (b-r) := by
    clear all
    induction r generalizing S b U with
    | zero =>
      have z := card_eq_zero.mp (memM.mp hu).2.1
      simp [z,cardM S d b hd]
    | succ r ih =>
      obtain ⟨A,ha⟩ := card_pos.mp (show 0 < U.card by rw [(memM.mp hu).2.1];omega)
      have a := (memM.mp hu).1 A ha
      have small := (peel a hd (r:=r) (T:=U.erase A)).mp ⟨by rw [insert_erase ha];exact hu,notMem_erase _ _⟩
      cases b with
      | zero => omega
      | succ b =>
        have c : (S \ A).card = S.card-d := by rw [card_sdiff_of_subset (mem_powersetCard.mp a).1,(mem_powersetCard.mp a).2]
        rw [Nat.succ_mul] at hn
        have h := ih (S \ A) b (by omega) (by omega) (U.erase A) small
        rw [c,Nat.sub_sub,add_comm d (r*d)] at h
        rw [Nat.succ_mul,Nat.succ_sub_succ_eq_sub,← h]
        congr 1
        refine card_bij' (fun T _ => T.erase A) (fun T _ => insert A T) ?_ ?_ ?_ ?_
        · intro T ht
          obtain ⟨p,q⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨(peel a hd).mp ⟨by rw [insert_erase (q ha)];exact p,notMem_erase _ _⟩,erase_subset_erase _ q⟩
        · intro T ht
          obtain ⟨p,q⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨((peel a hd).mpr p).1,by simpa only [insert_erase ha] using insert_subset_insert A q⟩
        · exact fun T ht => insert_erase ((mem_filter.mp ht).2 ha)
        · exact fun T ht => erase_insert ((peel a hd).mpr (mem_filter.mp ht).1).2
  let c := cnt (S.card-r*d) d (b-r)
  have total (y : Finset (Finset V) → ℝ) :
      (∑ T ∈ M S d b, ∑ U ∈ M S d r, if U ⊆ T then y U else 0) = c * ∑ U ∈ M S d r, y U := by
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun U hu => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,extn U hu]
  have eq : (∑ T ∈ M S d b, E T r x) = c * ∑ U ∈ M S d r, ∏ A ∈ U, x A := by
    rw [sum_congr rfl all]
    exact total (fun U => ∏ A ∈ U, x A)
  have mass : (b.choose r : ℝ) * (M S d b).card = c * (M S d r).card := by
    have h := total (fun _ => 1)
    have a (T : Finset (Finset V)) (ht : T ∈ M S d b) :
        (∑ U ∈ M S d r, if U ⊆ T then (1:ℝ) else 0) = b.choose r := by
      have t := all T ht
      have e : (M S d r).filter (· ⊆ T) = T.powersetCard r := by
        ext U
        rw [mem_filter,mem_powersetCard,memM]
        obtain ⟨p,_,l⟩ := memM.mp ht
        exact ⟨fun a => ⟨a.2,a.1.2.1⟩,fun a => ⟨⟨fun A h => p A (a.1 h),a.2,
          fun A h B g => l A (a.1 h) B (a.1 g)⟩,a.1⟩⟩
      rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,(memM.mp ht).2.1]
    rw [sum_congr rfl a,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm (↑(M S d b).card : ℝ)] at h
    exact h
  have cp : 0 < c := cnt_pos (by rw [Nat.sub_mul];omega)
  rw [← sum_div,div_div,eq,mass,mul_div_mul_left _ _ cp.ne']
  rfl

lemma jensen (s : Finset V) (f g : V → ℝ) (m : ℕ) (hm : 1 ≤ m) (hs : 0 < (s.card:ℝ))
    (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, (max 0 (f i))^(m+1) ≤ g i ^ 2) :
    (max 0 ((∑ i ∈ s, f i) / s.card))^(m+1) ≤ ((∑ i ∈ s, g i) / s.card)^2 := by
  let p : ℝ := ((m:ℝ)+1)/2
  have hp : 1 ≤ p := by unfold p; linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  have sqr (x : ℝ) (hx : 0 ≤ x) : (x ^ p)^2 = x^(m+1) := by
    rw [← Real.rpow_mul_natCast hx,show p*(2:ℕ) = ((m+1:ℕ):ℝ) by unfold p;push_cast;ring,Real.rpow_natCast]
  let y := fun i => max 0 (f i)
  have yn (i : V) : 0 ≤ y i := le_max_left _ _
  have w : (∑ _i ∈ s, (1:ℝ) / s.card) = 1 := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hs.ne']
  have a := (convexOn_rpow hp).map_sum_le (t:=s) (w:=fun _ => (1:ℝ) / s.card) (p:=y)
    (fun _ _ => by positivity) w (fun i _ => yn i)
  simp only [smul_eq_mul,one_div,← div_eq_inv_mul,← sum_div] at a
  have b : (∑ i ∈ s, y i ^ p) ≤ ∑ i ∈ s, g i := by
    refine sum_le_sum fun i hi => ?_
    have q := h i hi
    rw [← sqr _ (yn i)] at q
    exact le_of_sq_le_sq q (hg i hi)
  have n := div_nonneg (sum_nonneg (s:=s) (fun i _ => yn i)) hs.le
  have c := a.trans (div_le_div_of_nonneg_right b hs.le)
  have l : max 0 ((∑ i ∈ s, f i) / s.card) ≤ (∑ i ∈ s, y i) / s.card :=
    max_le n (div_le_div_of_nonneg_right (sum_le_sum fun i _ => le_max_right _ _) hs.le)
  exact (pow_le_pow_left₀ (le_max_left _ _) l _).trans ((sqr _ n).symm.le.trans
    (pow_le_pow_left₀ (Real.rpow_nonneg n p) c 2))

lemma mainBound (S : Finset V) (k : ℕ) (f : Finset V → ℝ) (hk : 0 < k)
    (hf : ∀ A ∈ S.powersetCard k, 0 ≤ f A) (m b d : ℕ) (hm : 1 ≤ m) (hb : m < b)
    (hd : k ≤ d) (hn : b*d ≤ S.card) :
    (max 0 ((((b:ℝ)-1)*P S k 2 f - ((m:ℝ)-1)*avg S d (fun B => U S k d f B ^ 2)) / (b-m)))^(m+1)
      ≤ P S k (m+1) f ^ 2 := by
  let x := U S k d f
  let s := M S d b
  let q (T : Finset (Finset V)) := ∑ A ∈ T, x A ^ 2
  let y (T : Finset (Finset V)) := (2 * E T 2 x - ((m:ℝ)-1)*q T) / ((b:ℝ)*(b-m))
  let z (T : Finset (Finset V)) := E T (m+1) x / b.choose (m+1)
  have dp := hk.trans_le hd
  have sp : 0 < (s.card:ℝ) := by unfold s;rw [cardM _ _ _ dp];exact cnt_pos hn
  have xn (T : Finset (Finset V)) (ht : T ∈ s) (A : Finset V) (ha : A ∈ T) : 0 ≤ x A := by
    unfold x U liftF
    apply div_nonneg _ (Nat.cast_nonneg _)
    refine sum_nonneg fun I hi => mul_nonneg ?_ (hf I hi)
    unfold inc
    split <;> norm_num
  have zn (T : Finset (Finset V)) (ht : T ∈ s) : 0 ≤ z T := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun U hu => prod_nonneg fun A ha => xn T ht A ((mem_powersetCard.mp hu).1 ha)
  have h (T : Finset (Finset V)) (ht : T ∈ s) : (max 0 (y T))^(m+1) ≤ z T ^ 2 := by
    have c := (memM.mp ht).2.1
    have a := prod_bound T m x (xn T ht) hm (by omega)
    rw [c] at a
    unfold y z q
    rw [pairE,show (∑ i ∈ T, x i)^2 - (∑ i ∈ T, x i^2) - ((m:ℝ)-1)*(∑ i ∈ T, x i^2) =
      (∑ i ∈ T, x i)^2 - (m:ℝ)*(∑ i ∈ T, x i^2) by ring]
    exact a
  have j := jensen s y z m hm sp zn h
  have e (r : ℕ) (hr : r ≤ b) : (∑ T ∈ s, E T r x / b.choose r) / s.card = P S k r f :=
    (family S d b r dp hr hn x).trans (blockP S k r d hk hd ((Nat.mul_le_mul_right d hr).trans hn) f)
  have ez : (∑ T ∈ s, z T) / s.card = P S k (m+1) f := e _ hb
  rw [ez] at j
  have eq : (∑ T ∈ s, q T / b) / s.card = avg S d (fun B => x B ^ 2) := by
    have a := family S d b 1 dp (by omega) hn (fun A => x A ^ 2)
    rw [oneP _ dp,Nat.choose_one_right] at a
    have one (T : Finset (Finset V)) : E T 1 (fun A => x A ^ 2) = q T := by
      have h := countE T 0 (fun A => x A ^ 2)
      rw [Nat.cast_zero,zero_add,one_mul] at h
      unfold q
      refine h.trans ?_
      refine sum_congr rfl fun i _ => ?_
      change x i ^ 2 * E (T.erase i) 0 (fun A => x A ^ 2) = x i ^ 2
      simp [E]
    simp_rw [one] at a
    exact a
  have bb : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have bp : (0:ℝ) < b := by linarith
  have cp : (b.choose 2 : ℝ) = (b:ℝ)*(b-1)/2 := by
    have a : b.choose 2 * 2 = b * (b-1) := by
      have t := Nat.choose_succ_right_eq b 1
      simpa [mul_comm] using t
    have a' : (b.choose 2 : ℝ) * 2 = (b:ℝ)*(b-1) := by
      have t := congrArg (Nat.cast : ℕ → ℝ) a
      push_cast [Nat.cast_sub (by omega : 1 ≤ b)] at t
      exact t
    linarith
  have yy : (∑ T ∈ s, y T) / s.card =
      (((b:ℝ)-1)*P S k 2 f - ((m:ℝ)-1)*avg S d (fun B => x B ^ 2)) / (b-m) := by
    rw [← e 2 (by omega),← eq]
    simp only [y,cp,← sum_div,sum_sub_distrib,← mul_sum]
    have u : (b:ℝ)-1 ≠ 0 := by linarith
    have v : (b:ℝ)-m ≠ 0 := (sub_pos.mpr (by exact_mod_cast hb : (m:ℝ) < b)).ne'
    field_simp
    <;> ring
  rw [yy] at j
  exact j

end
end CMS
open CMS

theorem Conjectures.ArxivProblems.CommonMatchingSpectrum : (by
  classical
  exact ∀ (V : Type) [DecidableEq V] (S : Finset V) (k : ℕ) (f : Finset V → ℝ),
    0 < k → 2*k ≤ S.card → (∀ A ∈ S.powersetCard k, 0 ≤ f A) →
    let n := S.card
    let K := S.powersetCard k
    let avg := fun d (g : Finset V → ℝ) => (∑ A ∈ S.powersetCard d, g A) / n.choose d
    let inc := fun (A B : Finset V) => if A ⊆ B then (1:ℝ) else 0
    let up := fun B => ∑ A ∈ K, inc A B * f A
    let dn := fun I => ∑ A ∈ K, inc I A * f A
    let D := avg k (fun A => f A * (up (S \ A) / (n-k).choose k))
    let R := fun (a c j : ℕ) => (c.choose j : ℝ) / a.choose j
    let H := fun a d j => R d a j * R (n-a) (n-d) j
    let G := fun j => R (n-k) k j * (-1:ℝ)^j
    let J := Finset.range (k+1)
    let M := fun b => (K.powersetCard b).filter (fun T : Finset (Finset V) => (↑T : Set (Finset V)).PairwiseDisjoint id)
    let P := fun b => (∑ T ∈ M b, ∏ A ∈ T, f A) / (M b).card
    ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ (∑ j ∈ J, e j) = avg k (fun A => (f A)^2) ∧
      (∀ d, k ≤ d → k+d ≤ n → avg d (fun B => (up B / d.choose k)^2) =
        ∑ j ∈ J, H k d j * e j) ∧
      (∀ t, t ≤ k → avg t (fun I => (dn I / (n-t).choose (n-k))^2) =
        ∑ j ∈ J, H t k j * e j) ∧
      D = (∑ j ∈ J, G j * e j) ∧
      ∀ m b d : ℕ, 1 ≤ m → m < b → k ≤ d → b*d ≤ n →
        max 0 (∑ j ∈ J, ((((b:ℝ)-1) * G j - ((m:ℝ)-1) * H k d j) / ((b:ℝ)-m)) * e j)
          ^ (m+1) ≤ P (m+1) ^ 2) := by
  intro V _ S k f hk hn hf
  intro n K avg inc up dn D R H G J M P
  obtain ⟨e,he,h0,h1,h2,h3⟩ := spectral S f hn
  refine ⟨e,he,h0,h1,h2,h3,?_⟩
  intro m b d hm hb hd hbd
  have dd : 2*d ≤ S.card := (Nat.mul_le_mul_right d (show 2 ≤ b by omega)).trans hbd
  have eq : CMS.P S k 2 f = D := by
    rw [recurP S k 1 hk]
    refine avg_eq fun A ha => ?_
    rw [oneP _ hk]
    have mem : S \ A ∈ S.powersetCard (S.card-k) := Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp ha).1,(Finset.mem_powersetCard.mp ha).2]⟩
    exact congrArg (fun z => f A * z) (Uavg (k:=k) f mem).symm
  have a := mainBound S k f hk hf m b d hm hb hd hbd
  rw [eq,show D = _ from h3,h1 d hd (by omega)] at a
  have q : (∑ j ∈ J, ((((b:ℝ)-1)*G j - ((m:ℝ)-1)*H k d j)/((b:ℝ)-m))*e j) =
      (((b:ℝ)-1)*(∑ j ∈ J, G j * e j) - ((m:ℝ)-1)*(∑ j ∈ J, H k d j * e j))/((b:ℝ)-m) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [q]
  exact a
