import Mathlib

import Conjectures.ArxivProblems.EvenBandBlockingSetTripleThresholdCapTradeoffBound

def QTerm (Y d : ℕ) := ((Y/(2*d) ⊓ Nat.sqrt (Y/10)) ⊓ ((d+6)/7 ⊓ ((2*d+17)/15 ⊓ ((d+13)/8 ⊓ (((2*d+1)/29 ⊔ 61) ⊓ (((2*d+1)/33 ⊔ 71) ⊓ (((2*d+1)/37 ⊔ 132) ⊓ (((2*d+1)/41 ⊔ 248) ⊓ (((2*d+1)/45 ⊔ 470) ⊓ (((2*d+1)/49 ⊔ 893) ⊓ (((2*d+1)/53 ⊔ 1707) ⊓ (((2*d+1)/57 ⊔ 3273) ⊓ (((2*d+1)/61 ⊔ 6298) ⊓ (((2*d+1)/65 ⊔ 12149) ⊓ (((2*d+1)/69 ⊔ 23495) ⊓ (((2*d+1)/73 ⊔ 45532) ⊓ ((2*d+1)/81 ⊔ 181337)))))))))))))))))

def QSmall (d : ℕ) := ((d+6)/7 ⊓ (((2*d+1)/29 ⊔ 61) ⊓ (((2*d+1)/33 ⊔ 71) ⊓ (((2*d+1)/37 ⊔ 132) ⊓ (((2*d+1)/41 ⊔ 248) ⊓ (((2*d+1)/45 ⊔ 470) ⊓ (((2*d+1)/49 ⊔ 893) ⊓ (((2*d+1)/53 ⊔ 1707) ⊓ (((2*d+1)/57 ⊔ 3273) ⊓ (((2*d+1)/61 ⊔ 6298) ⊓ (((2*d+1)/65 ⊔ 12149) ⊓ (((2*d+1)/69 ⊔ 23495) ⊓ (((2*d+1)/73 ⊔ 45532) ⊓ ((2*d+1)/81 ⊔ 181337))))))))))))))

def QBig (s : ℕ) := ((Nat.sqrt (5*s^2/8)+2) ⊓ ((61 ⊔ (Nat.sqrt (10*s^2/29)+1)) ⊓ ((71 ⊔ (Nat.sqrt (10*s^2/33)+1)) ⊓ ((132 ⊔ (Nat.sqrt (10*s^2/37)+1)) ⊓ ((248 ⊔ (Nat.sqrt (10*s^2/41)+1)) ⊓ ((470 ⊔ (Nat.sqrt (10*s^2/45)+1)) ⊓ ((893 ⊔ (Nat.sqrt (10*s^2/49)+1)) ⊓ ((1707 ⊔ (Nat.sqrt (10*s^2/53)+1)) ⊓ ((3273 ⊔ (Nat.sqrt (10*s^2/57)+1)) ⊓ ((6298 ⊔ (Nat.sqrt (10*s^2/61)+1)) ⊓ ((12149 ⊔ (Nat.sqrt (10*s^2/65)+1)) ⊓ ((23495 ⊔ (Nat.sqrt (10*s^2/69)+1)) ⊓ ((45532 ⊔ (Nat.sqrt (10*s^2/73)+1)) ⊓ (181337 ⊔ (Nat.sqrt (10*s^2/81)+1)))))))))))))))

def QTail (B w s a : ℕ) := min w ((8*B+11)/(15*a*s)+1)

def QCap (B w s : ℕ) :=
  (w-QTail B w s 5) * min (QSmall (5*s)) (QBig s) +
  (QTail B w s 5-QTail B w s 6) * min (QSmall (6*s)) (QBig s) +
  (QTail B w s 6-QTail B w s 8) * min (QSmall (8*s)) (QBig s) +
  (QTail B w s 8-QTail B w s 11) * min (QSmall (11*s)) (QBig s) +
  QTail B w s 11 * QBig s

section
theorem fourLevels (D : Finset ℕ) (s w i j k l a b c d e : ℕ) (u : ℕ → ℕ)
    (hw : D.card ≤ w) (h1 : (D.filter fun t => ¬ t ≤ 5*s).card ≤ i)
    (h2 : (D.filter fun t => ¬ t ≤ 6*s).card ≤ j)
    (h3 : (D.filter fun t => ¬ t ≤ 8*s).card ≤ k)
    (h4 : (D.filter fun t => ¬ t ≤ 11*s).card ≤ l)
    (hwi : i ≤ w) (hij : j ≤ i) (hjk : k ≤ j) (hkl : l ≤ k) (ha : a ≤ b)
    (hb : b ≤ c) (hc : c ≤ d) (hd : d ≤ e)
    (hu : ∀ t ∈ D, (t ≤ 5*s → u t ≤ a) ∧ (t ≤ 6*s → u t ≤ b) ∧
      (t ≤ 8*s → u t ≤ c) ∧ (t ≤ 11*s → u t ≤ d) ∧ u t ≤ e) :
    ∑ t ∈ D, u t ≤ (w-i)*a + (i-j)*b + (j-k)*c + (k-l)*d + l*e := by
  have ht (v y : ℕ) : (∑ t ∈ D, if ¬ t ≤ v then y else 0) =
      (D.filter fun t => ¬ t ≤ v).card * y := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  calc
    _ ≤ ∑ t ∈ D, (a + (if ¬ t ≤ 5*s then b-a else 0) +
        (if ¬ t ≤ 6*s then c-b else 0) + (if ¬ t ≤ 8*s then d-c else 0) +
        (if ¬ t ≤ 11*s then e-d else 0)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu t ht
      split_ifs <;> omega
    _ ≤ w*a + i*(b-a) + j*(c-b) + k*(d-c) + l*(e-d) := by
      simp only [Finset.sum_add_distrib,ht,Finset.sum_const,smul_eq_mul]
      gcongr
    _ = _ := by
      zify [hwi,hij,hjk,hkl,ha,hb,hc,hd]
      ring
end

section
theorem qMono : Monotone QSmall := by
  intro d e h
  have key (q c : ℕ) : ((2*d+1)/q ⊔ c) ≤ ((2*e+1)/q ⊔ c) :=
    sup_le_sup (Nat.div_le_div_right (by omega)) le_rfl
  unfold QSmall
  refine inf_le_inf (Nat.div_le_div_right (by omega)) ?_
  repeat' first | exact key _ _ | refine inf_le_inf (key _ _) ?_

theorem qSmall (Y d : ℕ) : QTerm Y d ≤ QSmall d := by
  have h := le_refl (QTerm Y d)
  simp only [QTerm,le_inf_iff] at h
  simp only [QSmall,le_inf_iff]
  exact ⟨h.2.1,h.2.2.2.2⟩

private theorem qAdded {u d Y q c : ℕ} (hq : 0 < q)
    (hy : u ≤ Y/(2*d)) (hh : u ≤ (2*d+1)/q ⊔ c) :
    u ≤ c ⊔ (Nat.sqrt (Y/q)+1) := by
  by_cases hc : u ≤ c
  · exact le_sup_of_le_left hc
  have hu : 0 < u := by omega
  have hd : u ≤ (2*d+1)/q := (le_max_iff.mp hh).resolve_right hc
  have he := Nat.mul_le_mul_right (2*d) hy |>.trans (Nat.div_mul_le_self Y (2*d))
  apply le_sup_of_le_right
  apply EBSC q Y 1 u hq
  · rw [one_mul,two_mul,add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left u hq) (Nat.le_mul_of_pos_right q hu)
  · calc
      _ = u*(u*q) := by ring
      _ ≤ u*(2*d+1) := Nat.mul_le_mul_left u ((Nat.le_div_iff_mul_le hq).mp hd)
      _ = u*(2*d)+u := by rw [mul_add,mul_one]
      _ ≤ _ := by rw [one_mul]; exact Nat.add_le_add_right he _

theorem qBig (s d : ℕ) : QTerm (10*s^2) d ≤ QBig s := by
  let u := QTerm (10*s^2) d
  have h : u ≤ QTerm (10*s^2) d := le_rfl
  simp only [QTerm,le_inf_iff] at h
  obtain ⟨⟨hy,_⟩,_,_,h8,h29,h33,h37,h41,h45,h49,h53,h57,h61,h65,h69,h73,h81⟩ := h
  have h₀ := EBTC s d u hy h8 h29 h33 h37 h41 h45 h49 h53 h57 h61 h65
  simp only [le_min_iff] at h₀
  obtain ⟨e8,e29,e33,e37,e41,e45,e49,e53,e57,e61,e65⟩ := h₀
  simp only [QBig,le_inf_iff]
  exact ⟨e8,e29,e33,e37,e41,e45,e49,e53,e57,e61,e65,qAdded (by decide) hy h69,
    qAdded (by decide) hy h73,qAdded (by decide) hy h81⟩
end

section
private theorem qThreshold {m d : ℕ} (q z : ℕ)
    (h : (529*d^2*m^2)^m ≤ 81*2^(2*d+7*m+2))
    (h₁ : 6*q ≤ 2*z+1) (h₂ : 64*q^2*2^q < 529*z^2*(z+1)^2)
    (hz : z ≤ d) : q*m ≤ 2*d+1 := by
  apply EBPCR q m d (h₁.trans (by omega)) _ h
  exact h₂.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hz 2))
    (Nat.pow_le_pow_left (Nat.succ_le_succ hz) 2))

private theorem qNext {m d p c z q : ℕ} (b : ℕ)
    (prev : m ≤ ((2*d+1)/p ⊔ c)) (next : z ≤ d → q*m ≤ 2*d+1)
    (hq : 0 < q) (hc : (2*z-1)/p ⊔ c ≤ b) : m ≤ ((2*d+1)/q ⊔ b) := by
  by_cases hz : z ≤ d
  · exact le_sup_of_le_left ((Nat.le_div_iff_mul_le hq).mpr
      ((Nat.mul_comm m q).le.trans (next hz)))
  · exact le_sup_of_le_right (prev.trans ((sup_le_sup_right
      (Nat.div_le_div_right (show 2*d+1 ≤ 2*z-1 by omega)) c).trans hc))

set_option maxHeartbeats 600000 in
theorem qFiber (t : ℕ) (L D : Finset ℕ) (f : ℕ → ℕ) (ht : 0 < t)
    (hm : ∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2^(6*t-1)+1)
    (hd : ∀ d ∈ D, 7 ≤ d ∧ d ∣ 6*t-1 ∧ ¬3 ∣ d ∧ Odd d)
    (hf : ∀ ℓ ∈ L, f ℓ ∈ D ∧ ℓ ∣ 2^(f ℓ)+1 ∧ 2*f ℓ ∣ ℓ-1) (Y : ℕ) :
    (∀ d ∈ D,763613 ≤ d → 69*((L.filter fun ℓ => ℓ ≤ Y).filter fun ℓ => f ℓ = d).card ≤ 2*d+1) ∧
    (∀ d ∈ D,1570869 ≤ d → 73*((L.filter fun ℓ => ℓ ≤ Y).filter fun ℓ => f ℓ = d).card ≤ 2*d+1) ∧
    (∀ d ∈ D,6618827 ≤ d → 81*((L.filter fun ℓ => ℓ ≤ Y).filter fun ℓ => f ℓ = d).card ≤ 2*d+1) ∧
    (L.filter fun ℓ => ℓ ≤ Y).card ≤ ∑ d ∈ D, QTerm Y d := by
  let S := L.filter fun ℓ => ℓ ≤ Y
  let T (d : ℕ) := S.filter fun ℓ => f ℓ = d
  have hg := EBGp t L hm (EBSt t L ht hm)
  have hv (d : ℕ) (h : d ∈ D) :
      (763613 ≤ d → 69*(T d).card ≤ 2*d+1) ∧
      (1570869 ≤ d → 73*(T d).card ≤ 2*d+1) ∧
      (6618827 ≤ d → 81*(T d).card ≤ 2*d+1) := by
    obtain ⟨hb, -, hn, ho⟩ := hd d h
    have hs : T d ⊆ L := fun _ hx =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hp (ℓ : ℕ) (hℓ : ℓ ∈ T d) : ℓ ∣ 2^d+1 ∧ 2*d ∣ ℓ-1 := by
      rw [← (Finset.mem_filter.mp hℓ).2]
      exact (hf ℓ (hs hℓ)).2
    obtain ⟨-, -, -, -, -, -, -, -, hfac⟩ := hg d (T d) (by omega) ho hn hs hp
    exact ⟨qThreshold 69 763613 hfac (by decide) (by norm_num),
      qThreshold 73 1570869 hfac (by decide) (by norm_num),
      qThreshold 81 6618827 hfac (by decide) (by norm_num)⟩
  refine ⟨fun d h => (hv d h).1, fun d h => (hv d h).2.1, fun d h => (hv d h).2.2, ?_⟩
  have hr (d : ℕ) (h : d ∈ D) : d % 6 = 1 ∨ d % 6 = 5 := by
    obtain ⟨-, -, hn, ⟨k, he⟩⟩ := hd d h
    omega
  have hs : S.card = ∑ d ∈ D, (T d).card := by
    apply Finset.card_eq_sum_card_fiberwise
    exact fun ℓ hℓ => (hf ℓ (Finset.mem_filter.mp hℓ).1).1
  refine hs.le.trans (Finset.sum_le_sum ?_)
  intro d h
  obtain ⟨-, h0, -, -, h7, h15, h8, h29, h33, h37, h41, h45, h49, h53, h57, h61, h65⟩ :=
    EBFb L D f hg hf (fun a ha => (hd a ha).1) hr Y d h
  obtain ⟨h69, h73, h81⟩ := hv d h
  have b29 : (T d).card ≤ (2*d+1)/29 ⊔ 61 := by
    by_cases hd' : 483 ≤ d
    · exact le_sup_of_le_left ((Nat.le_div_iff_mul_le (by decide : 0 < 29)).mpr
        ((Nat.mul_comm _ _).le.trans (h29 hd')))
    · apply le_sup_of_le_right
      change 8*(T d).card ≤ d+13 at h8
      omega
  have b33 := qNext 71 b29 h33 (by decide) (by decide)
  have b37 := qNext 132 b33 h37 (by decide) (by decide)
  have b41 := qNext 248 b37 h41 (by decide) (by decide)
  have b45 := qNext 470 b41 h45 (by decide) (by decide)
  have b49 := qNext 893 b45 h49 (by decide) (by decide)
  have b53 := qNext 1707 b49 h53 (by decide) (by decide)
  have b57 := qNext 3273 b53 h57 (by decide) (by decide)
  have b61 := qNext 6298 b57 h61 (by decide) (by decide)
  have b65 := qNext 12149 b61 h65 (by decide) (by decide)
  have b69 := qNext 23495 b65 h69 (by decide) (by decide)
  have b73 := qNext 45532 b69 h73 (by decide) (by decide)
  have b81 := qNext 181337 b73 h81 (by decide) (by decide)
  have divbound {n b : ℕ} (hn : 0 < n) (h' : n*(T d).card ≤ b) :
      (T d).card ≤ b/n := (Nat.le_div_iff_mul_le hn).mpr ((Nat.mul_comm _ _).le.trans h')
  exact le_inf h0 (le_inf (divbound (by decide : 0 < 7) h7)
    (le_inf (divbound (by decide : 0 < 15) h15) (le_inf (divbound (by decide : 0 < 8) h8)
    (le_inf b29 (le_inf b33 (le_inf b37 (le_inf b41 (le_inf b45 (le_inf b49 (le_inf b53
    (le_inf b57 (le_inf b61 (le_inf b65 (le_inf b69 (le_inf b73 b81)))))))))))))))
end

section
theorem QTail_antitone (B w s : ℕ) (hs : 0 < s) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    QTail B w s b ≤ QTail B w s a := by
  exact min_le_min le_rfl (Nat.add_le_add_right (Nat.div_le_div_left
    (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 15 hab)) (by positivity)) _)

theorem quadBound
    (qBig : ∀ s d : ℕ, QTerm (10*s^2) d ≤ QBig s)
    (qMono : Monotone QSmall)
    (qSmall : ∀ Y d : ℕ, QTerm Y d ≤ QSmall d)
    (t B w : ℕ) (L D : Finset ℕ) (ht : 0 < t)
    (htB : 5*(6*t-1) ≤ 8*B+11) (h43 : ∀ ℓ ∈ L, 43 ≤ ℓ)
    (hw : D.card ≤ w) (hd : ∀ d ∈ D, 7 ≤ d ∧ d ∣ 6*t-1 ∧ ¬3 ∣ d ∧ Odd d)
    (h : ∀ Y : ℕ, (L.filter fun ℓ => ℓ ≤ Y).card ≤ ∑ d ∈ D, QTerm Y d)
    (s : ℕ) : (L.filter fun ℓ => ℓ ≤ 10*s^2).card ≤ QCap B w s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have eh : L.filter (fun ℓ => ℓ ≤ 10*0^2) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro l hl
      obtain ⟨hl,hl'⟩ := Finset.mem_filter.mp hl
      have := h43 l hl
      omega
    rw [eh,Finset.card_empty]
    exact Nat.zero_le _
  have tail (a : ℕ) (ha : 0 < a) :
      (D.filter fun t => ¬ t ≤ a*s).card ≤ QTail B w s a := by
    refine le_min ((Finset.card_filter_le _ _).trans hw)
      ((EBDl t D (a*s) ht (Nat.mul_pos ha hs) hd).trans (Nat.add_le_add_right ?_ 1))
    rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity : 0 < 15*a*s)]
    rw [show 15*a*s = a*s*3*5 by ring, ← mul_assoc, mul_comm _ 5]
    exact le_trans (Nat.mul_le_mul_left 5 (Nat.div_mul_le_self _ _)) htB
  have low (d a : ℕ) (hda : d ≤ a*s) :
      QTerm (10*s^2) d ≤ min (QSmall (a*s)) (QBig s) :=
    le_min ((qSmall _ d).trans (qMono hda)) (qBig s d)
  apply (h _).trans
  unfold QCap
  refine fourLevels D s w _ _ _ _ _ _ _ _ _ (QTerm (10*s^2)) hw
    (tail 5 (by decide)) (tail 6 (by decide)) (tail 8 (by decide)) (tail 11 (by decide))
    (min_le_left _ _) (QTail_antitone B w s hs (by decide) (by decide))
    (QTail_antitone B w s hs (by decide) (by decide))
    (QTail_antitone B w s hs (by decide) (by decide)) ?_ ?_ ?_ (min_le_right _ _) ?_
  · exact min_le_min (qMono (by omega)) le_rfl
  · exact min_le_min (qMono (by omega)) le_rfl
  · exact min_le_min (qMono (by omega)) le_rfl
  · exact fun d _ => ⟨low d 5, low d 6, low d 8, low d 11, qBig s d⟩
end

theorem Conjectures.ArxivProblems.EvenBandBlockingSetQuadThresholdFiberLadderCapBound : (∀t B:ℕ,∀L:Finset ℕ,0< t→2^(6*t)≤2*3^(B+1)+1→ L=(2^(6*t-1)+1).divisors.filter (fun ℓ=>Nat.Prime ℓ∧ℓ≠3∧ℓ≠11∧ℓ≤2*3^B+1)→(∀ℓ∈L,43≤ℓ∧(ℓ% 24=1∨ℓ% 24=11∨ℓ% 24=17∨ℓ% 24=19)∧∃d:ℕ,7≤ d∧d∣6*t-1∧¬3∣d∧Odd d∧ℓ∣2^d+1∧2*d∣ℓ-1∧2*d+1≤ℓ)∧6*t-1≤2*B+2∧5*(6*t-1)≤8*B+11∧(∏ℓ∈L,ℓ)≤3^B∧∀Y:ℕ,∃D:Finset ℕ,∃f:ℕ→ℕ,D=(6*t-1).divisors.filter (fun d=>7≤ d∧¬3∣d∧Odd d)∧(∀ℓ∈L,f ℓ∈D∧ℓ∣2^(f ℓ)+1∧2*f ℓ∣ℓ-1)∧(∀d∈D,10*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card^2≤ Y)∧(Y+1)^(L.filter fun ℓ=>Y<ℓ).card≤3^B∧D.card≤2*(Nat.sqrt (6*t-1)/3)+1∧(D.card+1)^4*50≤663*((8*B+11)/5)∧(D.card+1)^5*10≤17343*((8*B+11)/5)∧(D.card+1)^9≤10600*((8*B+11)/5)^2∧(D.card+1)^17≤1170320*((8*B+11)/5)^4∧(D.card+1)^39≤110172446671147734642461*((8*B+11)/5)^8∧(∀d∈D,7*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤ d+6)∧(∀d∈D,15*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+17)∧(∀d∈D,8*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤ d+13)∧(∀d∈D,483≤ d→29*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,1031≤ d→33*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,2184≤ d→37*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,4599≤ d→41*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,9636≤ d→45*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,20109≤ d→49*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,41828≤ d→53*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,86755≤ d→57*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,179495≤ d→61*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,370574≤ d→65*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,763613≤ d→69*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,1570869≤ d→73*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧(∀d∈D,6618827≤ d→81*((L.filter fun ℓ=>ℓ≤Y).filter fun ℓ=>f ℓ=d).card≤2*d+1)∧((L.filter fun ℓ=>ℓ≤Y).card ≤∑d∈D,((Y/(2*d)⊓Nat.sqrt (Y/10))⊓((d+6)/7⊓((2*d+17)/15⊓((d+13)/8⊓(((2*d+1)/29⊔61)⊓(((2*d+1)/33⊔71)⊓(((2*d+1)/37⊔132)⊓(((2*d+1)/41⊔248)⊓(((2*d+1)/45⊔470)⊓(((2*d+1)/49⊔893)⊓(((2*d+1)/53⊔1707)⊓(((2*d+1)/57⊔3273)⊓(((2*d+1)/61⊔6298)⊓(((2*d+1)/65⊔12149)⊓(((2*d+1)/69⊔23495)⊓(((2*d+1)/73⊔45532)⊓((2*d+1)/81⊔181337))))))))))))))))))∧(∀w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8:ℕ,∀F:ℕ→ℕ,(∀s:ℕ,F s=((w-(w⊓((8*B+11)/(75*s)+1)))*(((5*s+6)/7⊓(((2*(5*s)+1)/29⊔61)⊓(((2*(5*s)+1)/33⊔71)⊓(((2*(5*s)+1)/37⊔132)⊓(((2*(5*s)+1)/41⊔248)⊓(((2*(5*s)+1)/45⊔470)⊓(((2*(5*s)+1)/49⊔893)⊓(((2*(5*s)+1)/53⊔1707)⊓(((2*(5*s)+1)/57⊔3273)⊓(((2*(5*s)+1)/61⊔6298)⊓(((2*(5*s)+1)/65⊔12149)⊓(((2*(5*s)+1)/69⊔23495)⊓(((2*(5*s)+1)/73⊔45532)⊓((2*(5*s)+1)/81⊔181337))))))))))))))⊓((Nat.sqrt (5*s^2/8)+2)⊓((61⊔(Nat.sqrt (10*s^2/29)+1))⊓((71⊔(Nat.sqrt (10*s^2/33)+1))⊓((132⊔(Nat.sqrt (10*s^2/37)+1))⊓((248⊔(Nat.sqrt (10*s^2/41)+1))⊓((470⊔(Nat.sqrt (10*s^2/45)+1))⊓((893⊔(Nat.sqrt (10*s^2/49)+1))⊓((1707⊔(Nat.sqrt (10*s^2/53)+1))⊓((3273⊔(Nat.sqrt (10*s^2/57)+1))⊓((6298⊔(Nat.sqrt (10*s^2/61)+1))⊓((12149⊔(Nat.sqrt (10*s^2/65)+1))⊓((23495⊔(Nat.sqrt (10*s^2/69)+1))⊓((45532⊔(Nat.sqrt (10*s^2/73)+1))⊓(181337⊔(Nat.sqrt (10*s^2/81)+1))))))))))))))))+((w⊓((8*B+11)/(75*s)+1))-(w⊓((8*B+11)/(90*s)+1)))*(((6*s+6)/7⊓(((2*(6*s)+1)/29⊔61)⊓(((2*(6*s)+1)/33⊔71)⊓(((2*(6*s)+1)/37⊔132)⊓(((2*(6*s)+1)/41⊔248)⊓(((2*(6*s)+1)/45⊔470)⊓(((2*(6*s)+1)/49⊔893)⊓(((2*(6*s)+1)/53⊔1707)⊓(((2*(6*s)+1)/57⊔3273)⊓(((2*(6*s)+1)/61⊔6298)⊓(((2*(6*s)+1)/65⊔12149)⊓(((2*(6*s)+1)/69⊔23495)⊓(((2*(6*s)+1)/73⊔45532)⊓((2*(6*s)+1)/81⊔181337))))))))))))))⊓((Nat.sqrt (5*s^2/8)+2)⊓((61⊔(Nat.sqrt (10*s^2/29)+1))⊓((71⊔(Nat.sqrt (10*s^2/33)+1))⊓((132⊔(Nat.sqrt (10*s^2/37)+1))⊓((248⊔(Nat.sqrt (10*s^2/41)+1))⊓((470⊔(Nat.sqrt (10*s^2/45)+1))⊓((893⊔(Nat.sqrt (10*s^2/49)+1))⊓((1707⊔(Nat.sqrt (10*s^2/53)+1))⊓((3273⊔(Nat.sqrt (10*s^2/57)+1))⊓((6298⊔(Nat.sqrt (10*s^2/61)+1))⊓((12149⊔(Nat.sqrt (10*s^2/65)+1))⊓((23495⊔(Nat.sqrt (10*s^2/69)+1))⊓((45532⊔(Nat.sqrt (10*s^2/73)+1))⊓(181337⊔(Nat.sqrt (10*s^2/81)+1))))))))))))))))+((w⊓((8*B+11)/(90*s)+1))-(w⊓((8*B+11)/(120*s)+1)))*(((8*s+6)/7⊓(((2*(8*s)+1)/29⊔61)⊓(((2*(8*s)+1)/33⊔71)⊓(((2*(8*s)+1)/37⊔132)⊓(((2*(8*s)+1)/41⊔248)⊓(((2*(8*s)+1)/45⊔470)⊓(((2*(8*s)+1)/49⊔893)⊓(((2*(8*s)+1)/53⊔1707)⊓(((2*(8*s)+1)/57⊔3273)⊓(((2*(8*s)+1)/61⊔6298)⊓(((2*(8*s)+1)/65⊔12149)⊓(((2*(8*s)+1)/69⊔23495)⊓(((2*(8*s)+1)/73⊔45532)⊓((2*(8*s)+1)/81⊔181337))))))))))))))⊓((Nat.sqrt (5*s^2/8)+2)⊓((61⊔(Nat.sqrt (10*s^2/29)+1))⊓((71⊔(Nat.sqrt (10*s^2/33)+1))⊓((132⊔(Nat.sqrt (10*s^2/37)+1))⊓((248⊔(Nat.sqrt (10*s^2/41)+1))⊓((470⊔(Nat.sqrt (10*s^2/45)+1))⊓((893⊔(Nat.sqrt (10*s^2/49)+1))⊓((1707⊔(Nat.sqrt (10*s^2/53)+1))⊓((3273⊔(Nat.sqrt (10*s^2/57)+1))⊓((6298⊔(Nat.sqrt (10*s^2/61)+1))⊓((12149⊔(Nat.sqrt (10*s^2/65)+1))⊓((23495⊔(Nat.sqrt (10*s^2/69)+1))⊓((45532⊔(Nat.sqrt (10*s^2/73)+1))⊓(181337⊔(Nat.sqrt (10*s^2/81)+1))))))))))))))))+((w⊓((8*B+11)/(120*s)+1))-(w⊓((8*B+11)/(165*s)+1)))*(((11*s+6)/7⊓(((2*(11*s)+1)/29⊔61)⊓(((2*(11*s)+1)/33⊔71)⊓(((2*(11*s)+1)/37⊔132)⊓(((2*(11*s)+1)/41⊔248)⊓(((2*(11*s)+1)/45⊔470)⊓(((2*(11*s)+1)/49⊔893)⊓(((2*(11*s)+1)/53⊔1707)⊓(((2*(11*s)+1)/57⊔3273)⊓(((2*(11*s)+1)/61⊔6298)⊓(((2*(11*s)+1)/65⊔12149)⊓(((2*(11*s)+1)/69⊔23495)⊓(((2*(11*s)+1)/73⊔45532)⊓((2*(11*s)+1)/81⊔181337))))))))))))))⊓((Nat.sqrt (5*s^2/8)+2)⊓((61⊔(Nat.sqrt (10*s^2/29)+1))⊓((71⊔(Nat.sqrt (10*s^2/33)+1))⊓((132⊔(Nat.sqrt (10*s^2/37)+1))⊓((248⊔(Nat.sqrt (10*s^2/41)+1))⊓((470⊔(Nat.sqrt (10*s^2/45)+1))⊓((893⊔(Nat.sqrt (10*s^2/49)+1))⊓((1707⊔(Nat.sqrt (10*s^2/53)+1))⊓((3273⊔(Nat.sqrt (10*s^2/57)+1))⊓((6298⊔(Nat.sqrt (10*s^2/61)+1))⊓((12149⊔(Nat.sqrt (10*s^2/65)+1))⊓((23495⊔(Nat.sqrt (10*s^2/69)+1))⊓((45532⊔(Nat.sqrt (10*s^2/73)+1))⊓(181337⊔(Nat.sqrt (10*s^2/81)+1))))))))))))))))+(w⊓((8*B+11)/(165*s)+1))*(((Nat.sqrt (5*s^2/8)+2)⊓((61⊔(Nat.sqrt (10*s^2/29)+1))⊓((71⊔(Nat.sqrt (10*s^2/33)+1))⊓((132⊔(Nat.sqrt (10*s^2/37)+1))⊓((248⊔(Nat.sqrt (10*s^2/41)+1))⊓((470⊔(Nat.sqrt (10*s^2/45)+1))⊓((893⊔(Nat.sqrt (10*s^2/49)+1))⊓((1707⊔(Nat.sqrt (10*s^2/53)+1))⊓((3273⊔(Nat.sqrt (10*s^2/57)+1))⊓((6298⊔(Nat.sqrt (10*s^2/61)+1))⊓((12149⊔(Nat.sqrt (10*s^2/65)+1))⊓((23495⊔(Nat.sqrt (10*s^2/69)+1))⊓((45532⊔(Nat.sqrt (10*s^2/73)+1))⊓(181337⊔(Nat.sqrt (10*s^2/81)+1))))))))))))))))))→663*((8*B+11)/5)<50*(w+2)^4∨17343*((8*B+11)/5)<10*(w+2)^5∨10600*((8*B+11)/5)^2<(w+2)^9∨1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→(∑ℓ∈L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1 else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3 else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5 else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8)≤ m*B∧k8*L.card≤ m*B+(k1-k0)*F s1+(k2-k1)*F s2+(k3-k2)*F s3+(k4-k3)*F s4+(k5-k4)*F s5+(k6-k5)*F s6+(k7-k6)*F s7+(k8-k7)*F s8)) := by
  intro t B L ht hb hl
  obtain ⟨hst,ht2,ht5,hprod,hbase⟩ :=
    Conjectures.ArxivProblems.EvenBandBlockingSetTripleThresholdCapTradeoffBound t B L ht hb hl
  have hm : ∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2^(6*t-1)+1 := by
    intro ℓ hℓ
    rw [hl] at hℓ
    obtain ⟨hd,hp,h3,h11,-⟩ := Finset.mem_filter.mp hℓ
    exact ⟨hp,h3,h11,(Nat.mem_divisors.mp hd).1⟩
  have h43 : ∀ ℓ ∈ L, 43 ≤ ℓ := fun l hl' => (hst l hl').1
  refine ⟨hst,ht2,ht5,hprod,?_⟩
  intro Y
  obtain ⟨D,f,hD,hf,h10,h3,hsq,h4,h5,h9,h17,h39,c7,c15,c8,c29,c33,c37,c41,
    c45,c49,c53,c57,c61,c65,-⟩ := hbase Y
  have hd : ∀ d ∈ D, 7 ≤ d ∧ d ∣ 6*t-1 ∧ ¬3 ∣ d ∧ Odd d := by
    intro d hd
    rw [hD] at hd
    obtain ⟨hdiv,hl',h3',ho⟩ := Finset.mem_filter.mp hd
    exact ⟨hl',(Nat.mem_divisors.mp hdiv).1,h3',ho⟩
  have hfib := qFiber t L D f ht hm hd hf
  obtain ⟨c69,c73,c81,hterm⟩ := hfib Y
  refine ⟨D,f,hD,hf,h10,h3,hsq,h4,h5,h9,h17,h39,c7,c15,c8,c29,c33,c37,c41,
    c45,c49,c53,c57,c61,c65,c69,c73,c81,hterm,?_⟩
  intro w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF hw
    hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  have hDw := EBWB B w D.card h4 h5 h9 h17 h39 hw
  have hC (s : ℕ) : (L.filter fun ℓ => ℓ ≤ 10*s^2).card ≤ F s := by
    rw [hF]
    exact quadBound qBig qMono qSmall t B w L D ht ht5 h43 hDw hd
      (fun Z => (hfib Z).2.2.2) s
  have mono {x y : ℕ} (hxy : x ≤ y) : 10*x^2 ≤ 10*y^2 :=
    Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hxy 2)
  exact EBRationalEight L B m (10*s1^2) (10*s2^2) (10*s3^2) (10*s4^2)
    (10*s5^2) (10*s6^2) (10*s7^2) (10*s8^2) k0 k1 k2 k3 k4 k5 k6 k7 k8
    (F s1) (F s2) (F s3) (F s4) (F s5) (F s6) (F s7) (F s8) hprod h43
    (mono hs12) (mono hs23) (mono hs34) (mono hs45) (mono hs56) (mono hs67) (mono hs78)
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    (hC s1) (hC s2) (hC s3) (hC s4) (hC s5) (hC s6) (hC s7) (hC s8)
