import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwelveEightFiveAssemblySieveAux12 : ∀ A B C D : ℤ, (D - B) ^ 2 + (C - A) ^ 2 = 1 → ((A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 1 ∨ (A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 4 ∨ (A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 25) → ((D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 1 ∨ (D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 4 ∨ (D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 25) → ((B = 0 ∧ 2 * A + C = 0) ∨ (A = 0 ∧ D = B) ∨ (A = C ∧ D = 0) ∨ (C = 0 ∧ 2 * D + B = 0) ∨ (A = (-2) * C ∧ D = (-B)) ∨ (A = (-C) ∧ D = (-2) * B)) → ((((B = 0 ∧ 2 * A + C = 0) ∧ ((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 1) ∨ (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = (-1)))) ∨ ((A = 0 ∧ D = B) ∧ ((A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 0) ∨ (A = 0 ∧ B = 0 ∧ C = (-1) ∧ D = 0))) ∨ ((A = C ∧ D = 0) ∧ ((A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 0) ∨ (A = 0 ∧ B = (-1) ∧ C = 0 ∧ D = 0))) ∨ ((C = 0 ∧ 2 * D + B = 0) ∧ ((A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0) ∨ (A = (-1) ∧ B = 0 ∧ C = 0 ∧ D = 0)))) ∧ (-A + B - C + D = 1 ∨ -A + B - C + D = (-1)) ∧ (A + B + C + D = 1 ∨ A + B + C + D = (-1))) := by
  intro A B C D h4 h3 h6 hrec12
  obtain ⟨p, hp⟩ : ∃ p : ℤ, C = A + p := ⟨C - A, by ring⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, D = B + q := ⟨D - B, by ring⟩
  subst hp
  subst hq
  have h3le : (A - B + (B + q)) ^ 2 - (A - B + (B + q)) * (A + p - B) + (A + p - B) ^ 2 ≤ 25 := by
    rcases h3 with h | h | h <;> omega
  have h6le : (B + q - A - B) ^ 2 + (B + q - A - B) * (B + (A + p)) + (B + (A + p)) ^ 2 ≤ 25 := by
    rcases h6 with h | h | h <;> omega
  have hp1 : -1 ≤ p := by nlinarith [sq_nonneg (p + 1), sq_nonneg q, h4]
  have hp2 : p ≤ 1 := by nlinarith [sq_nonneg (p - 1), sq_nonneg q, h4]
  have hq1 : -1 ≤ q := by nlinarith [sq_nonneg (q + 1), sq_nonneg p, h4]
  have hq2 : q ≤ 1 := by nlinarith [sq_nonneg (q - 1), sq_nonneg p, h4]
  have hA2 : A ^ 2 ≤ 34 := by
    nlinarith [sq_nonneg (2 * (A + p - B) - (A + q)), sq_nonneg (2 * (B + (A + p)) + (q - A)),
      sq_nonneg q, h3le, h6le]
  have hB2 : B ^ 2 ≤ 34 := by
    nlinarith [sq_nonneg (2 * (A + q) - (A + p - B)), sq_nonneg (2 * (q - A) + (B + (A + p))),
      sq_nonneg (A + p), h3le, h6le]
  have hA1 : -5 ≤ A := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (A + 6), h, hA2]
  have hA2' : A ≤ 5 := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (A - 6), h, hA2]
  have hB1 : -5 ≤ B := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (B + 6), h, hB2]
  have hB2' : B ≤ 5 := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (B - 6), h, hB2]
  interval_cases p <;> interval_cases q <;> norm_num at h4 <;> interval_cases A <;>
    interval_cases B <;> norm_num at h3 <;> norm_num at h6 <;> norm_num at hrec12 <;> decide

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwelveEightFiveAssemblySieveAux5 : ∀ E F G H s t : ℤ, (((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = 1 ∨ ((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = 4 ∨ ((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = 25) → ((G = 0 ∧ E = F) ∨ (E = 0 ∧ H = F) ∨ (H = 0 ∧ E = G) ∨ (F = 0 ∧ H = G) ∨ (H = E ∧ G = F)) → (-E + F - G + H = s) → (s = 1 ∨ s = (-1)) → (∃ K : ℤ, E + F + G + H = t + 5 * K) → (t = 1 ∨ t = (-1)) → (((G = 0 ∧ E = F) ∧ ((E = (-1) ∧ F = (-1) ∧ G = 0 ∧ H = 1) ∨ (E = 0 ∧ F = 0 ∧ G = 0 ∧ H = (-1)) ∨ (E = 0 ∧ F = 0 ∧ G = 0 ∧ H = 1) ∨ (E = 1 ∧ F = 1 ∧ G = 0 ∧ H = (-1)))) ∨ ((E = 0 ∧ H = F) ∧ ((E = 0 ∧ F = (-3) ∧ G = (-5) ∧ H = (-3)) ∨ (E = 0 ∧ F = 0 ∧ G = (-1) ∧ H = 0) ∨ (E = 0 ∧ F = 0 ∧ G = 1 ∧ H = 0) ∨ (E = 0 ∧ F = 3 ∧ G = 5 ∧ H = 3))) ∨ ((H = 0 ∧ E = G) ∧ ((E = (-3) ∧ F = (-5) ∧ G = (-3) ∧ H = 0) ∨ (E = 0 ∧ F = (-1) ∧ G = 0 ∧ H = 0) ∨ (E = 0 ∧ F = 1 ∧ G = 0 ∧ H = 0) ∨ (E = 3 ∧ F = 5 ∧ G = 3 ∧ H = 0))) ∨ ((F = 0 ∧ H = G) ∧ ((E = (-1) ∧ F = 0 ∧ G = 0 ∧ H = 0) ∨ (E = (-1) ∧ F = 0 ∧ G = 1 ∧ H = 1) ∨ (E = 1 ∧ F = 0 ∧ G = (-1) ∧ H = (-1)) ∨ (E = 1 ∧ F = 0 ∧ G = 0 ∧ H = 0)))) := by
  intro E F G H s t h5 hrec5 hsu hs1 hsum ht1
  obtain ⟨K, hK⟩ := hsum
  have hs2 : s ^ 2 = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
  have hmod : ∀ x y : ℤ, x ^ 2 + x * y - y ^ 2 ≠ 2 ∧ x ^ 2 + x * y - y ^ 2 ≠ (-2) := by
    intro x y
    constructor
    · intro h
      have h5' : (x : ZMod 5) ^ 2 + (x : ZMod 5) * (y : ZMod 5) - (y : ZMod 5) ^ 2 = 2 := by
        have hc := congrArg (fun u : ℤ => (u : ZMod 5)) h
        push_cast at hc
        exact hc
      have hall : ∀ a b : ZMod 5, a ^ 2 + a * b - b ^ 2 ≠ 2 := by decide
      exact hall _ _ h5'
    · intro h
      have h5' : (x : ZMod 5) ^ 2 + (x : ZMod 5) * (y : ZMod 5) - (y : ZMod 5) ^ 2 = (-2) := by
        have hc := congrArg (fun u : ℤ => (u : ZMod 5)) h
        push_cast at hc
        exact hc
      have hall : ∀ a b : ZMod 5, a ^ 2 + a * b - b ^ 2 ≠ (-2) := by decide
      exact hall _ _ h5'
  have key : ∀ T : ℤ, (T ^ 2 = 1 ∨ T ^ 2 = 4 ∨ T ^ 2 = 25) → T ≠ 2 → T ≠ (-2) → (T = 1 ∨ T = (-1) ∨ T = 5 ∨ T = (-5)) := by
    intro T hT h2 hm2
    have hle : T ^ 2 ≤ 25 := by rcases hT with h | h | h <;> omega
    have hb1 : -5 ≤ T := by nlinarith [sq_nonneg (T + 5), hle]
    have hb2 : T ≤ 5 := by nlinarith [sq_nonneg (T - 5), hle]
    interval_cases T <;> try norm_num at hT <;> try norm_num at h2 <;> try norm_num at hm2 <;> norm_num
  have hbound : ∀ x : ℤ, x ^ 2 ≤ 25 → -5 ≤ x ∧ x ≤ 5 := by
    intro x hx
    constructor
    · nlinarith [sq_nonneg (x + 5), hx]
    · nlinarith [sq_nonneg (x - 5), hx]
  rcases hrec5 with ⟨hG, hEF⟩ | ⟨hE, hHF⟩ | ⟨hH, hEG⟩ | ⟨hF, hHG⟩ | ⟨hH, hG⟩

  · have hid : ((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = (E ^ 2 + E * H - H ^ 2) ^ 2 := by rw [hG, hEF]; ring
    have hT2 : (E ^ 2 + E * H - H ^ 2) ^ 2 = 1 ∨ (E ^ 2 + E * H - H ^ 2) ^ 2 = 4 ∨ (E ^ 2 + E * H - H ^ 2) ^ 2 = 25 := by
      rcases h5 with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hT := key _ hT2 (hmod E H).1 (hmod E H).2
    subst hG
    subst hEF
    have hHexpr : s = H := by omega
    subst hHexpr
    have hid2 : (2 * E + s) ^ 2 = 4 * (E ^ 2 + E * s - s ^ 2) + 5 * s ^ 2 := by ring
    have hsq : (2 * E + s) ^ 2 ≤ 25 := by omega
    obtain ⟨hb1, hb2⟩ := hbound _ hsq
    have hmain1 : -3 ≤ E := by omega
    have hmain2 : E ≤ 3 := by omega
    refine Or.inl ⟨⟨rfl, rfl⟩, ?_⟩
    clear h5 hid hT2 hid2 hsq hs2 hbound hmod key
    interval_cases E <;> rcases hs1 with rfl | rfl <;> try norm_num at hT <;> first | decide | omega

  · have hid : ((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = (F ^ 2 + F * G - G ^ 2) ^ 2 := by rw [hE, hHF]; ring
    have hT2 : (F ^ 2 + F * G - G ^ 2) ^ 2 = 1 ∨ (F ^ 2 + F * G - G ^ 2) ^ 2 = 4 ∨ (F ^ 2 + F * G - G ^ 2) ^ 2 = 25 := by
      rcases h5 with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hT := key _ hT2 (hmod F G).1 (hmod F G).2
    subst hE
    have hHF2 : F = H := hHF.symm
    subst hHF2
    have hGexpr : G = 2 * F - s := by omega
    subst hGexpr
    have hid2 : (2 * F - 3 * s) ^ 2 = (-4) * (F ^ 2 + F * (2 * F - s) - (2 * F - s) ^ 2) + 5 * s ^ 2 := by ring
    have hsq : (2 * F - 3 * s) ^ 2 ≤ 25 := by omega
    obtain ⟨hb1, hb2⟩ := hbound _ hsq
    have hmain1 : -4 ≤ F := by omega
    have hmain2 : F ≤ 4 := by omega
    refine Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ?_⟩)
    clear h5 hid hT2 hid2 hsq hs2 hbound hmod key
    interval_cases F <;> rcases hs1 with rfl | rfl <;> try norm_num at hT <;> first | decide | omega

  · have hid : ((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = (E ^ 2 + E * F - F ^ 2) ^ 2 := by rw [hH, hEG]; ring
    have hT2 : (E ^ 2 + E * F - F ^ 2) ^ 2 = 1 ∨ (E ^ 2 + E * F - F ^ 2) ^ 2 = 4 ∨ (E ^ 2 + E * F - F ^ 2) ^ 2 = 25 := by
      rcases h5 with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hT := key _ hT2 (hmod E F).1 (hmod E F).2
    subst hH
    subst hEG
    have hFexpr : F = 2 * E + s := by omega
    subst hFexpr
    have hid2 : (2 * E + 3 * s) ^ 2 = (-4) * (E ^ 2 + E * (2 * E + s) - (2 * E + s) ^ 2) + 5 * s ^ 2 := by ring
    have hsq : (2 * E + 3 * s) ^ 2 ≤ 25 := by omega
    obtain ⟨hb1, hb2⟩ := hbound _ hsq
    have hmain1 : -4 ≤ E := by omega
    have hmain2 : E ≤ 4 := by omega
    refine Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ?_⟩))
    clear h5 hid hT2 hid2 hsq hs2 hbound hmod key
    interval_cases E <;> rcases hs1 with rfl | rfl <;> try norm_num at hT <;> first | decide | omega

  · have hid : ((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = (E ^ 2 - E * G - G ^ 2) ^ 2 := by rw [hF, hHG]; ring
    have hT2 : (E ^ 2 - E * G - G ^ 2) ^ 2 = 1 ∨ (E ^ 2 - E * G - G ^ 2) ^ 2 = 4 ∨ (E ^ 2 - E * G - G ^ 2) ^ 2 = 25 := by
      rcases h5 with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hne2 : E ^ 2 - E * G - G ^ 2 ≠ 2 := by
      have h := (hmod E (-G)).1
      rwa [show E ^ 2 + E * (-G) - (-G) ^ 2 = E ^ 2 - E * G - G ^ 2 from by ring] at h
    have hnem2 : E ^ 2 - E * G - G ^ 2 ≠ (-2) := by
      have h := (hmod E (-G)).2
      rwa [show E ^ 2 + E * (-G) - (-G) ^ 2 = E ^ 2 - E * G - G ^ 2 from by ring] at h
    have hT := key _ hT2 hne2 hnem2
    subst hF
    have hHG2 : G = H := hHG.symm
    subst hHG2
    have hEexpr : E = -s := by omega
    subst hEexpr
    have hid2 : (2 * G - s) ^ 2 = (-4) * ((-s) ^ 2 - (-s) * G - G ^ 2) + 5 * s ^ 2 := by ring
    have hsq : (2 * G - s) ^ 2 ≤ 25 := by omega
    obtain ⟨hb1, hb2⟩ := hbound _ hsq
    have hmain1 : -3 ≤ G := by omega
    have hmain2 : G ≤ 3 := by omega
    refine Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, ?_⟩))
    clear h5 hid hT2 hid2 hsq hs2 hbound hmod key
    interval_cases G <;> rcases hs1 with rfl | rfl <;> try norm_num at hT <;> first | decide | omega

  · exfalso
    omega

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwelveEightFiveAssemblySieveAux8 : ∀ P Q R S : ℤ, (S - Q) ^ 2 + (R - P) ^ 2 = 1 → ((P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) ^ 2 - 2 * (S * (R - P) + Q * (P + R)) ^ 2 = 1 ∨ (P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) ^ 2 - 2 * (S * (R - P) + Q * (P + R)) ^ 2 = 4 ∨ (P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) ^ 2 - 2 * (S * (R - P) + Q * (P + R)) ^ 2 = 25) → ((Q = 0 ∧ R = (-P)) ∨ (P = 0 ∧ S = Q) ∨ (S = 0 ∧ R = P) ∨ (R = 0 ∧ S = (-Q))) → ((Q = 0 ∧ R = (-P)) ∧ ((P = 0 ∧ Q = 0 ∧ R = 0 ∧ S = 1) ∨ (P = 0 ∧ Q = 0 ∧ R = 0 ∧ S = (-1)))) ∨ ((P = 0 ∧ S = Q) ∧ ((P = 0 ∧ Q = (-1) ∧ R = (-1) ∧ S = (-1)) ∨ (P = 0 ∧ Q = (-1) ∧ R = 1 ∧ S = (-1)) ∨ (P = 0 ∧ Q = 0 ∧ R = (-1) ∧ S = 0) ∨ (P = 0 ∧ Q = 0 ∧ R = 1 ∧ S = 0) ∨ (P = 0 ∧ Q = 1 ∧ R = (-1) ∧ S = 1) ∨ (P = 0 ∧ Q = 1 ∧ R = 1 ∧ S = 1))) ∨ ((S = 0 ∧ R = P) ∧ ((P = (-1) ∧ Q = (-1) ∧ R = (-1) ∧ S = 0) ∨ (P = (-1) ∧ Q = 1 ∧ R = (-1) ∧ S = 0) ∨ (P = 0 ∧ Q = (-1) ∧ R = 0 ∧ S = 0) ∨ (P = 0 ∧ Q = 1 ∧ R = 0 ∧ S = 0) ∨ (P = 1 ∧ Q = (-1) ∧ R = 1 ∧ S = 0) ∨ (P = 1 ∧ Q = 1 ∧ R = 1 ∧ S = 0))) ∨ ((R = 0 ∧ S = (-Q)) ∧ ((P = 1 ∧ Q = 0 ∧ R = 0 ∧ S = 0) ∨ (P = (-1) ∧ Q = 0 ∧ R = 0 ∧ S = 0))) := by
  intro P Q R S h4 h8 hrec
  have h8le : (P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) ^ 2 - 2 * (S * (R - P) + Q * (P + R)) ^ 2 ≤ 25 := by
    rcases h8 with h | h | h <;> omega
  rcases hrec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hA1 : -1 ≤ P := by nlinarith [sq_nonneg (P + 1), sq_nonneg S, h4]
    have hA2 : P ≤ 1 := by nlinarith [sq_nonneg (P - 1), sq_nonneg S, h4]
    have hD1 : -1 ≤ S := by nlinarith [sq_nonneg (S + 1), sq_nonneg P, h4]
    have hD2 : S ≤ 1 := by nlinarith [sq_nonneg (S - 1), sq_nonneg P, h4]
    interval_cases P <;> interval_cases S <;> norm_num at h4 <;> norm_num
  · have hC1 : -1 ≤ R := by nlinarith [sq_nonneg (R + 1), h4]
    have hC2 : R ≤ 1 := by nlinarith [sq_nonneg (R - 1), h4]
    interval_cases R <;> norm_num at h4
    · have hD1 : -1 ≤ S := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (S ^ 2 - 2), mul_pos (show (0 : ℤ) < S ^ 2 - 3 by nlinarith [sq_nonneg (S + 2), h]) (show (0 : ℤ) < S ^ 2 + 2 by positivity), h8le]
      have hD2 : S ≤ 1 := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (S ^ 2 - 2), mul_pos (show (0 : ℤ) < S ^ 2 - 3 by nlinarith [sq_nonneg (S - 2), h]) (show (0 : ℤ) < S ^ 2 + 2 by positivity), h8le]
      interval_cases S <;> norm_num
    · have hD1 : -1 ≤ S := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (S ^ 2 - 2), mul_pos (show (0 : ℤ) < S ^ 2 - 3 by nlinarith [sq_nonneg (S + 2), h]) (show (0 : ℤ) < S ^ 2 + 2 by positivity), h8le]
      have hD2 : S ≤ 1 := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (S ^ 2 - 2), mul_pos (show (0 : ℤ) < S ^ 2 - 3 by nlinarith [sq_nonneg (S - 2), h]) (show (0 : ℤ) < S ^ 2 + 2 by positivity), h8le]
      interval_cases S <;> norm_num
  · have hB1 : -1 ≤ Q := by nlinarith [sq_nonneg (Q + 1), h4]
    have hB2 : Q ≤ 1 := by nlinarith [sq_nonneg (Q - 1), h4]
    interval_cases Q <;> norm_num at h4
    · have hC1 : -1 ≤ R := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (R ^ 2 - 2), mul_pos (show (0 : ℤ) < R ^ 2 - 3 by nlinarith [sq_nonneg (R + 2), h]) (show (0 : ℤ) < R ^ 2 + 2 by positivity), h8le]
      have hC2 : R ≤ 1 := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (R ^ 2 - 2), mul_pos (show (0 : ℤ) < R ^ 2 - 3 by nlinarith [sq_nonneg (R - 2), h]) (show (0 : ℤ) < R ^ 2 + 2 by positivity), h8le]
      interval_cases R <;> norm_num
    · have hC1 : -1 ≤ R := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (R ^ 2 - 2), mul_pos (show (0 : ℤ) < R ^ 2 - 3 by nlinarith [sq_nonneg (R + 2), h]) (show (0 : ℤ) < R ^ 2 + 2 by positivity), h8le]
      have hC2 : R ≤ 1 := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (R ^ 2 - 2), mul_pos (show (0 : ℤ) < R ^ 2 - 3 by nlinarith [sq_nonneg (R - 2), h]) (show (0 : ℤ) < R ^ 2 + 2 by positivity), h8le]
      interval_cases R <;> norm_num
  · have hA1 : -1 ≤ P := by nlinarith [sq_nonneg (P + 1), sq_nonneg Q, h4]
    have hA2 : P ≤ 1 := by nlinarith [sq_nonneg (P - 1), sq_nonneg Q, h4]
    have hB1 : -1 ≤ Q := by nlinarith [sq_nonneg (Q + 1), sq_nonneg P, h4]
    have hB2 : Q ≤ 1 := by nlinarith [sq_nonneg (Q - 1), sq_nonneg P, h4]
    interval_cases P <;> interval_cases Q <;> norm_num at h4 <;> norm_num

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwelveEightFiveAssemblySieve : ∀ A B C D E F G H P Q R S : ℤ, (D - B) ^ 2 + (C - A) ^ 2 = 1 → ((A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 1 ∨ (A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 4 ∨ (A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 25) → ((D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 1 ∨ (D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 4 ∨ (D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 25) → ((B = 0 ∧ 2 * A + C = 0) ∨ (A = 0 ∧ D = B) ∨ (A = C ∧ D = 0) ∨ (C = 0 ∧ 2 * D + B = 0) ∨ (A = (-2) * C ∧ D = (-B)) ∨ (A = (-C) ∧ D = (-2) * B)) → (((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = 1 ∨ ((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = 4 ∨ ((E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) ^ 2 - (E ^ 2 - E * G - E * H + F ^ 2 - F * H + G ^ 2 + H ^ 2) * (E * F - E * G - E * H + F * G - F * H + G * H) - (E * F - E * G - E * H + F * G - F * H + G * H) ^ 2) = 25) → ((G = 0 ∧ E = F) ∨ (E = 0 ∧ H = F) ∨ (H = 0 ∧ E = G) ∨ (F = 0 ∧ H = G) ∨ (H = E ∧ G = F)) → (-E + F - G + H = -A + B - C + D) → (∃ K : ℤ, E + F + G + H = A + B + C + D + 5 * K) → (((P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) ^ 2 - 2 * (S * (R - P) + Q * (P + R)) ^ 2) = 1 ∨ ((P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) ^ 2 - 2 * (S * (R - P) + Q * (P + R)) ^ 2) = 4 ∨ ((P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) ^ 2 - 2 * (S * (R - P) + Q * (P + R)) ^ 2) = 25) → ((Q = 0 ∧ R = (-P)) ∨ (P = 0 ∧ S = Q) ∨ (S = 0 ∧ R = P) ∨ (R = 0 ∧ S = (-Q))) → (C - A = R - P) → (D - B = S - Q) → ((((B = 0 ∧ 2 * A + C = 0) ∧ (Q = 0 ∧ R = (-P)) ∧ (((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 1) ∧ (P = 0 ∧ Q = 0 ∧ R = 0 ∧ S = 1)) ∨ ((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = (-1)) ∧ (P = 0 ∧ Q = 0 ∧ R = 0 ∧ S = (-1))))) ∨ ((B = 0 ∧ 2 * A + C = 0) ∧ (S = 0 ∧ R = P) ∧ (((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 1) ∧ (P = (-1) ∧ Q = (-1) ∧ R = (-1) ∧ S = 0)) ∨ ((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 1) ∧ (P = 0 ∧ Q = (-1) ∧ R = 0 ∧ S = 0)) ∨ ((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 1) ∧ (P = 1 ∧ Q = (-1) ∧ R = 1 ∧ S = 0)) ∨ ((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = (-1)) ∧ (P = (-1) ∧ Q = 1 ∧ R = (-1) ∧ S = 0)) ∨ ((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = (-1)) ∧ (P = 0 ∧ Q = 1 ∧ R = 0 ∧ S = 0)) ∨ ((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = (-1)) ∧ (P = 1 ∧ Q = 1 ∧ R = 1 ∧ S = 0)))) ∨ ((A = 0 ∧ D = B) ∧ (P = 0 ∧ S = Q) ∧ (((A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 0) ∧ (P = 0 ∧ Q = (-1) ∧ R = 1 ∧ S = (-1))) ∨ ((A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 0) ∧ (P = 0 ∧ Q = 0 ∧ R = 1 ∧ S = 0)) ∨ ((A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 0) ∧ (P = 0 ∧ Q = 1 ∧ R = 1 ∧ S = 1)) ∨ ((A = 0 ∧ B = 0 ∧ C = (-1) ∧ D = 0) ∧ (P = 0 ∧ Q = (-1) ∧ R = (-1) ∧ S = (-1))) ∨ ((A = 0 ∧ B = 0 ∧ C = (-1) ∧ D = 0) ∧ (P = 0 ∧ Q = 0 ∧ R = (-1) ∧ S = 0)) ∨ ((A = 0 ∧ B = 0 ∧ C = (-1) ∧ D = 0) ∧ (P = 0 ∧ Q = 1 ∧ R = (-1) ∧ S = 1)))) ∨ ((A = 0 ∧ D = B) ∧ (R = 0 ∧ S = (-Q)) ∧ (((A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 0) ∧ (P = (-1) ∧ Q = 0 ∧ R = 0 ∧ S = 0)) ∨ ((A = 0 ∧ B = 0 ∧ C = (-1) ∧ D = 0) ∧ (P = 1 ∧ Q = 0 ∧ R = 0 ∧ S = 0)))) ∨ ((A = C ∧ D = 0) ∧ (Q = 0 ∧ R = (-P)) ∧ (((A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = 0 ∧ R = 0 ∧ S = (-1))) ∨ ((A = 0 ∧ B = (-1) ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = 0 ∧ R = 0 ∧ S = 1)))) ∨ ((A = C ∧ D = 0) ∧ (S = 0 ∧ R = P) ∧ (((A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 0) ∧ (P = (-1) ∧ Q = 1 ∧ R = (-1) ∧ S = 0)) ∨ ((A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = 1 ∧ R = 0 ∧ S = 0)) ∨ ((A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 0) ∧ (P = 1 ∧ Q = 1 ∧ R = 1 ∧ S = 0)) ∨ ((A = 0 ∧ B = (-1) ∧ C = 0 ∧ D = 0) ∧ (P = (-1) ∧ Q = (-1) ∧ R = (-1) ∧ S = 0)) ∨ ((A = 0 ∧ B = (-1) ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = (-1) ∧ R = 0 ∧ S = 0)) ∨ ((A = 0 ∧ B = (-1) ∧ C = 0 ∧ D = 0) ∧ (P = 1 ∧ Q = (-1) ∧ R = 1 ∧ S = 0)))) ∨ ((C = 0 ∧ 2 * D + B = 0) ∧ (P = 0 ∧ S = Q) ∧ (((A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = (-1) ∧ R = (-1) ∧ S = (-1))) ∨ ((A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = 0 ∧ R = (-1) ∧ S = 0)) ∨ ((A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = 1 ∧ R = (-1) ∧ S = 1)) ∨ ((A = (-1) ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = (-1) ∧ R = 1 ∧ S = (-1))) ∨ ((A = (-1) ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = 0 ∧ R = 1 ∧ S = 0)) ∨ ((A = (-1) ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧ (P = 0 ∧ Q = 1 ∧ R = 1 ∧ S = 1)))) ∨ ((C = 0 ∧ 2 * D + B = 0) ∧ (R = 0 ∧ S = (-Q)) ∧ (((A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧ (P = 1 ∧ Q = 0 ∧ R = 0 ∧ S = 0)) ∨ ((A = (-1) ∧ B = 0 ∧ C = 0 ∧ D = 0) ∧ (P = (-1) ∧ Q = 0 ∧ R = 0 ∧ S = 0))))) ∧ (((G = 0 ∧ E = F) ∧ ((E = (-1) ∧ F = (-1) ∧ G = 0 ∧ H = 1) ∨ (E = 0 ∧ F = 0 ∧ G = 0 ∧ H = (-1)) ∨ (E = 0 ∧ F = 0 ∧ G = 0 ∧ H = 1) ∨ (E = 1 ∧ F = 1 ∧ G = 0 ∧ H = (-1)))) ∨ ((E = 0 ∧ H = F) ∧ ((E = 0 ∧ F = (-3) ∧ G = (-5) ∧ H = (-3)) ∨ (E = 0 ∧ F = 0 ∧ G = (-1) ∧ H = 0) ∨ (E = 0 ∧ F = 0 ∧ G = 1 ∧ H = 0) ∨ (E = 0 ∧ F = 3 ∧ G = 5 ∧ H = 3))) ∨ ((H = 0 ∧ E = G) ∧ ((E = (-3) ∧ F = (-5) ∧ G = (-3) ∧ H = 0) ∨ (E = 0 ∧ F = (-1) ∧ G = 0 ∧ H = 0) ∨ (E = 0 ∧ F = 1 ∧ G = 0 ∧ H = 0) ∨ (E = 3 ∧ F = 5 ∧ G = 3 ∧ H = 0))) ∨ ((F = 0 ∧ H = G) ∧ ((E = (-1) ∧ F = 0 ∧ G = 0 ∧ H = 0) ∨ (E = (-1) ∧ F = 0 ∧ G = 1 ∧ H = 1) ∨ (E = 1 ∧ F = 0 ∧ G = (-1) ∧ H = (-1)) ∨ (E = 1 ∧ F = 0 ∧ G = 0 ∧ H = 0))))) := by
  intro A B C D E F G H P Q R S h4 h3 h6 hrec12 h5 hrec5 hlink hsum h8 hrec8 hlink4a hlink4b
  obtain ⟨hc12, hs, ht⟩ := Conjectures.ArxivProblems.CayleyFourSalemPhiTwelveEightFiveAssemblySieveAux12 A B C D h4 h3 h6 hrec12
  obtain ⟨K, hK⟩ := hsum
  obtain ⟨s, hs1, hsu⟩ : ∃ s : ℤ, (s = 1 ∨ s = (-1)) ∧ -E + F - G + H = s := by
    rcases hs with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨t, ht1, htEq⟩ : ∃ t : ℤ, (t = 1 ∨ t = (-1)) ∧ A + B + C + D = t := by
    rcases ht with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  have hc5 := Conjectures.ArxivProblems.CayleyFourSalemPhiTwelveEightFiveAssemblySieveAux5 E F G H s t h5 hrec5 hsu hs1 ⟨K, by omega⟩ ht1
  have h4p : (S - Q) ^ 2 + (R - P) ^ 2 = 1 := by
    have e1 : S - Q = D - B := by omega
    have e2 : R - P = C - A := by omega
    rw [e1, e2]
    exact h4
  have hc8 := Conjectures.ArxivProblems.CayleyFourSalemPhiTwelveEightFiveAssemblySieveAux8 P Q R S h4p h8 hrec8
  refine ⟨?_, hc5⟩
  rcases hc12 with ⟨hcond12, htup12⟩ | ⟨hcond12, htup12⟩ | ⟨hcond12, htup12⟩ | ⟨hcond12, htup12⟩ <;>
    rcases hc8 with ⟨hcond8, htup8⟩ | ⟨hcond8, htup8⟩ | ⟨hcond8, htup8⟩ | ⟨hcond8, htup8⟩
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
  · rcases htup12 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> rcases htup8 with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;> revert hlink4a hlink4b <;> norm_num
