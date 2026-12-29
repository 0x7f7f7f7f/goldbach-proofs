import Mathlib

namespace Cap123

theorem gap {r H : ℕ} (hH : 0 < H) (d : Fin r → ℕ) :
    ∃ m : ℕ, 0 < m ∧ H^2*m ≤ (H^2)^(r+1) ∧
      ∀ i, d i < m ∨ H^2*m ≤ d i := by
  by_contra! h
  have hp : 0 < H^2 := by positivity
  have hit (i : Fin (r+1)) : ∃ j, (H^2)^i.val ≤ d j ∧ d j < (H^2)^(i.val+1) := by
    rw [pow_succ' (H^2) i.val]
    refine h _ (by positivity) ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp i.isLt
  choose e he using hit
  have hne {i j : Fin (r+1)} (hij : i < j) : e i ≠ e j := by
    intro heq
    have hlt := (he i).2
    rw [heq] at hlt
    exact hlt.not_ge ((Nat.pow_le_pow_right hp hij).trans (he j).1)
  have hi : Function.Injective e := by
    intro i j heq
    exact le_antisymm (le_of_not_gt fun h => hne h heq.symm) (le_of_not_gt fun h => hne h heq)
  have hcard := Fintype.card_le_of_injective e hi
  simp at hcard

theorem block {r H L : ℕ} (hH : 0 < H) (d : Fin r → ℕ) (hL : L = (H^2)^(r+1)) :
    ∃ (m : ℕ) (B : Finset (Fin r)), 0 < m ∧ H^2*m ≤ L ∧
      (∀ i ∈ B, H^2*m ≤ min (d i) L) ∧ (∀ i ∉ B, d i ≤ m ∧ min (d i) L = d i) := by
  obtain ⟨m,hm,ht,hgap⟩ := gap hH d
  rw [← hL] at ht
  refine ⟨m, Finset.univ.filter (fun i => H^2*m ≤ d i), hm, ht, ?_, ?_⟩
  · exact fun _ hi => le_min (Finset.mem_filter.mp hi).2 ht
  · intro i hi
    have hsmall : d i < m := (hgap i).resolve_right fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hle : m ≤ L := le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < H^2)) ht
    exact ⟨hsmall.le, min_eq_left (hsmall.le.trans hle)⟩

theorem cap : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (r s : ℕ) (Γ : Type) [Fintype Γ] [DecidableEq Γ] (β : Γ → Fin r → ℕ)
      (P : Γ → MvPolynomial (Fin s ⊕ Γ) k),
      let I := Fin r
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let ht := fun g => ∑ i, β g i
      let H := 1 + Finset.univ.sup ht
      let L := (H^2)^(r+1)
      let N := H*L
      let grade := fun (d : I → ℕ) (g : Γ) => ∑ i, β g i * d i
      let eval := fun (a : Fin s → R) (x : Γ → R) (g : Γ) =>
        MvPolynomial.eval₂ PowerSeries.C (Sum.elim a x) (P g)
      let feasible := fun (a : Fin s → R) (d : I → ℕ) =>
        ∃ x : Γ → R, (∀ g, t ∣ x g) ∧ ∀ g, t ^ grade d g ∣ eval a x g
      let cap := fun d : I → ℕ => fun i => min (d i) L
      let _jet := fun (a : Fin s → R) (j : Fin s × Fin N) =>
        PowerSeries.coeff j.2.val (a j.1)
      let prior := fun (a : Fin s → R) (J : Finset I) =>
        ∀ B : Finset I, B.Nonempty →
          let out := fun g => ∃ i ∈ B, β g i ≠ 0
          let part := fun (d : I → ℕ) g => ∑ i ∈ B, β g i * d i
          let n := fun d => Finset.univ.sup (fun g => if out g then 0 else grade d g)
          (∀ d, (feasible a d → ∀ i ∈ B, i ∉ J →
            ∃ g, out g ∧ part d g < 1 + ht g)) ∧
          (B ⊆ J → ∃ W : Γ → MvPolynomial Γ R, ∀ d,
            let levi := ∃ x : Γ → R, (∀ g, t ∣ x g) ∧
              (∀ g, (¬ out g → t ^ grade d g ∣ MvPolynomial.eval x (W g)))
            (levi → feasible a d) ∧
            ((∀ g, (out g → n d * (1+ht g) < part d g + (1+ht g))) →
              (feasible a d → levi)))
      (∀ g, 0 < ht g) →
      ∀ (a : Fin s → R) (J : Finset I), prior a J →
        ∀ d, feasible a d ↔ feasible a (cap d)) := by
  classical
  intro k _ _ p _ _ r s Γ _ _ β P I R t ht H L N grade eval feasible cap jet prior _ a J hJ d
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨x, hx, fun g => dvd_trans (pow_dvd_pow t ?_) (he g)⟩
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (min_le_left _ _)
  intro hc
  have hH : 0 < H := Nat.add_pos_left Nat.one_pos _
  obtain ⟨m,B,hm,_,hlarge,hsmall⟩ := block (r := r) (L := L) hH d rfl
  by_cases hb : B.Nonempty
  case neg =>
    have he : cap d = d := funext fun i =>
      (hsmall i (fun hi => hb ⟨i,hi⟩)).2
    rw [he] at hc
    exact hc
  let out := fun g => ∃ i ∈ B, β g i ≠ 0
  let part := fun (e : I → ℕ) g => ∑ i ∈ B, β g i * e i
  let n := fun e => Finset.univ.sup (fun g => if out g then 0 else grade e g)
  have hh (g : Γ) : 1 + ht g ≤ H :=
    Nat.add_le_add_left (Finset.le_sup (f := ht) (Finset.mem_univ g)) 1
  have hpart (g : Γ) (hg : out g) : H^2*m ≤ part (cap d) g := by
    obtain ⟨i,hi,hgi⟩ := hg
    exact (hlarge i hi).trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hgi)).trans
      (Finset.single_le_sum (f := fun j => β g j * cap d j) (fun _ _ => Nat.zero_le _) hi))
  have hge : H ≤ H^2*m := by
    exact (show H ≤ H^2 from by nlinarith).trans (Nat.le_mul_of_pos_right _ hm)
  have hsub : B ⊆ J := by
    intro i hi
    by_contra hn
    obtain ⟨g,hg,hlt⟩ := (hJ B hb).1 (cap d) hc i hi hn
    exact hlt.not_ge ((hh g).trans (hge.trans (hpart g hg)))
  have hdiff (g : Γ) (hg : ¬ out g) :
      grade (cap d) g = grade d g ∧ grade d g ≤ H*m := by
    have hz (i) (hi : i ∈ B) : β g i = 0 := by
      by_contra h
      exact hg ⟨i,hi,h⟩
    constructor
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ B
      · rw [hz i hi, zero_mul, zero_mul]
      · exact congrArg (β g i * ·) (hsmall i hi).2
    · calc
        _ ≤ ∑ i, β g i * m := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i ∈ B
          · rw [hz i hi, zero_mul, zero_mul]
          · exact Nat.mul_le_mul_left _ (hsmall i hi).1
        _ = ht g * m := (Finset.sum_mul _ _ _).symm
        _ ≤ H * m := Nat.mul_le_mul_right _ ((Nat.le_add_left _ 1).trans (hh g))
  have hn : n (cap d) ≤ H*m := by
    apply Finset.sup_le
    intro g _
    by_cases hg : out g
    · rw [ite_eq_left hg]
      exact Nat.zero_le _
    · rw [ite_eq_right hg, (hdiff g hg).1]
      exact (hdiff g hg).2
  have hthr (g : Γ) (hg : out g) :
      n (cap d)*(1+ht g) < part (cap d) g + (1+ht g) := by
    calc
      _ ≤ H*m*H := Nat.mul_le_mul hn (hh g)
      _ = H^2*m := by ring
      _ ≤ part (cap d) g := hpart g hg
      _ < _ := Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.one_pos _)
  obtain ⟨W,hW⟩ := (hJ B hb).2 hsub
  obtain ⟨x,hx,he⟩ := (hW (cap d)).2 hthr hc
  apply (hW d).1
  refine ⟨x,hx,?_⟩
  intro g hg
  rw [← (hdiff g hg).1]
  exact he g hg

end Cap123

namespace Rat123

theorem rat : (by
  classical
  exact
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] (I Γ : Type)
      [Fintype I] [Fintype Γ] [DecidableEq I] [DecidableEq Γ],
      let R := PowerSeries k
      ∀ (X K : Type) [Infinite X] [Field K] [CharP K p]
        (diff : K → K) (val : X → K → k)
        (F : I → Γ → K) (e : I → ℕ)
        (v : X → I → Γ → R) (M : X → I → Matrix Γ Γ k),
        let den := fun i => p^(e i)
        let J := Finset.univ.filter (fun i => e i = 0)
        let rat := fun B : Finset I =>
          ∀ i : I, i ∉ B → ∀ g, ∃ u : K, u ^ den i = F i g
        let good := fun z : X => ∀ i : I, (i ∉ J →
          ∃ g, PowerSeries.coeff 1 (v z i g) ≠ 0)
        (∀ f, (diff f = 0 ↔ ∃ u : K, u^p = f)) →
        (∀ f, (f ≠ 0 → ∀ᶠ z in Filter.cofinite, val z f ≠ 0)) →
        (∀ i, (e i ≠ 0 → ∃ g, ¬ ∃ u : K, u^p = F i g)) →
        (∀ i, (e i ≠ 0 → ∀ᶠ z in Filter.cofinite,
          ∀ g, ((M z i).mulVec (fun h => PowerSeries.coeff 1 (v z i h)) g) ^ den i =
            val z (diff (F i g)))) →
        (∀ B : Finset I, (rat B ↔ Jᶜ ⊆ B)) ∧
        ∀ᶠ z in Filter.cofinite, good z ∧ ∀ i : I, (i ∈ J ↔
          ∀ g n, (¬ den i ∣ n → PowerSeries.coeff n (v z i g) = 0))) := by
  classical
  intro k _ p _ I Γ _ _ _ _ R X K _ _ _ diff val F e v M den J rat good hdiff hval he hM
  have hp : p.Prime := Fact.out
  have h0 (i : I) (hi : i ∈ J) : den i = 1 := by
    unfold den
    rw [(Finset.mem_filter.mp hi).2, pow_zero]
  have hn (i : I) (hi : i ∉ J) : e i ≠ 0 :=
    fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hd (i : I) (hi : i ∉ J) : p ∣ den i := dvd_pow_self p (hn i hi)
  constructor
  · intro B
    constructor
    · intro hr i hi
      have hij := Finset.mem_compl.mp hi
      by_contra hib
      obtain ⟨g,hg⟩ := he i (hn i hij)
      obtain ⟨u,hu⟩ := hr i hib g
      obtain ⟨d,hden⟩ := hd i hij
      apply hg
      refine ⟨u^d,?_⟩
      rw [← pow_mul, mul_comm, ← hden, hu]
    · intro hB i hib g
      have hij : i ∈ J := by
        by_contra hh
        exact hib (hB (Finset.mem_compl.mpr hh))
      exact ⟨F i g, by rw [h0 i hij, pow_one]⟩
  · have hgood : ∀ᶠ z in Filter.cofinite, good z := by
      unfold good
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : i ∈ J
      · exact Filter.Eventually.of_forall fun _ h => False.elim (h hi)
      obtain ⟨g,hg⟩ := he i (hn i hi)
      have hf : diff (F i g) ≠ 0 := fun hh => hg ((hdiff _).mp hh)
      filter_upwards [hval _ hf, hM i (hn i hi)] with z hz hmass
      intro _
      by_contra! hzero
      have hv : (fun j => PowerSeries.coeff 1 (v z i j)) = (0 : Γ → k) := funext hzero
      have hm := hmass g
      have hd0 : den i ≠ 0 := pow_ne_zero _ hp.ne_zero
      rw [hv, Matrix.mulVec_zero, Pi.zero_apply, zero_pow hd0] at hm
      exact hz hm.symm
    filter_upwards [hgood] with z hz
    refine ⟨hz, ?_⟩
    intro i
    constructor
    · intro hi g n h
      exact False.elim (h (by rw [h0 i hi]; exact one_dvd n))
    · intro h
      by_contra hi
      obtain ⟨g,hg⟩ := hz i hi
      exact hg (h g 1 (fun hh => hp.not_dvd_one ((hd i hi).trans hh)))

end Rat123

namespace Coeff123

theorem rep {k U V : Type} [Field k] (P : MvPolynomial (U ⊕ V) k) (N n : ℕ) (hn : n < N) :
    ∃ q : MvPolynomial ((U × Fin N) ⊕ (V × Fin N)) k,
    ∀ (a : U → PowerSeries k) (x : V → PowerSeries k),
      PowerSeries.coeff n (MvPolynomial.eval₂ PowerSeries.C (Sum.elim a x) P) =
        MvPolynomial.eval (Sum.elim (fun j : U × Fin N => PowerSeries.coeff j.2.val (a j.1))
          (fun j : V × Fin N => PowerSeries.coeff j.2.val (x j.1))) q := by
  classical
  induction P using MvPolynomial.induction_on generalizing n with
  | C c =>
    refine ⟨MvPolynomial.C (if n = 0 then c else 0), ?_⟩
    intro a x
    rw [MvPolynomial.eval₂_C, PowerSeries.coeff_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp n hn
    obtain ⟨v, hv⟩ := hq n hn
    refine ⟨u + v, ?_⟩
    intro a x
    rw [MvPolynomial.eval₂_add, map_add, hu, hv, map_add]
  | mul_X p i hp =>
    choose! q hq using hp
    let idx := fun j : Fin N =>
      Sum.map (fun u => (u,j)) (fun v => (v,j)) i
    let X : ℕ → MvPolynomial ((U × Fin N) ⊕ (V × Fin N)) k :=
      fun j => if hj : j < N then MvPolynomial.X (idx ⟨j,hj⟩) else 0
    refine ⟨∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, q z.1 * X z.2, ?_⟩
    intro a x
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, PowerSeries.coeff_mul, map_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    have h1 : z.1 < N := by omega
    have h2 : z.2 < N := by omega
    rw [hq _ h1, map_mul, show X z.2 = MvPolynomial.X (idx ⟨z.2,h2⟩) from dite_eq_left h2,
      MvPolynomial.eval_X]
    cases i <;> rfl

end Coeff123

namespace Jet123

open Filter
variable {k U Γ : Type} [Field k]

noncomputable def jet (N : ℕ) (a : U → PowerSeries k) (j : U × Fin N) :=
  PowerSeries.coeff j.2.val (a j.1)

def feasible (P : Γ → MvPolynomial (U ⊕ Γ) k) (m : Γ → ℕ) (a : U → PowerSeries k) :=
  ∃ x : Γ → PowerSeries k, (∀ g, PowerSeries.X ∣ x g) ∧ ∀ g,
    PowerSeries.X ^ m g ∣ MvPolynomial.eval₂ PowerSeries.C (Sum.elim a x) (P g)

theorem onto (N : ℕ) (b : Γ × Fin N → k) : ∃ x, jet N x = b := by
  refine ⟨fun i => PowerSeries.mk (fun n => if h : n < N then b (i,⟨n,h⟩) else 0), ?_⟩
  funext j
  simp only [jet, PowerSeries.coeff_mk, dite_eq_left j.2.isLt]

variable [Fintype Γ]

theorem project (P : Γ → MvPolynomial (U ⊕ Γ) k) (N : ℕ) (hN : 0 < N)
    (m : Γ → ℕ) (hm : ∀ g, m g ≤ N) :
    ∃ T : Finset (MvPolynomial ((U × Fin N) ⊕ (Γ × Fin N)) k),
      ∀ a, feasible P m a ↔ ∃ b : Γ × Fin N → k,
        ∀ f ∈ T, MvPolynomial.eval (Sum.elim (jet N a) b) f = 0 := by
  classical
  choose q hq using fun g (i : Fin (m g)) => Coeff123.rep (P g) N i (i.isLt.trans_le (hm g))
  let Z : Γ → MvPolynomial ((U × Fin N) ⊕ (Γ × Fin N)) k :=
    fun g => MvPolynomial.X (.inr (g, ⟨0,hN⟩))
  let T := Finset.univ.image Z ∪ Finset.univ.biUnion (fun g => Finset.univ.image (q g))
  refine ⟨T, fun a => ?_⟩
  have he (x : Γ → PowerSeries k) :
      (∀ f ∈ T, MvPolynomial.eval (Sum.elim (jet N a) (jet N x)) f = 0) ↔
      (∀ g, PowerSeries.X ∣ x g) ∧ ∀ g,
        PowerSeries.X ^ m g ∣ MvPolynomial.eval₂ PowerSeries.C (Sum.elim a x) (P g) := by
    constructor
    · intro ht
      constructor
      · intro g
        have h0 := ht (Z g) (Finset.mem_union_left _ (Finset.mem_image_of_mem Z (Finset.mem_univ g)))
        rw [PowerSeries.X_dvd_iff]
        simpa only [Z, MvPolynomial.eval_X, Sum.elim_inr, jet, PowerSeries.coeff_zero_eq_constantCoeff] using h0
      · intro g
        rw [PowerSeries.X_pow_dvd_iff]
        intro i hi
        refine (hq g ⟨i,hi⟩ a x).trans (ht _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · rintro ⟨h,h'⟩ f hf
      rcases Finset.mem_union.mp hf with h0 | h0
      · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp h0
        simpa only [Z, MvPolynomial.eval_X, Sum.elim_inr, jet, PowerSeries.coeff_zero_eq_constantCoeff]
          using PowerSeries.X_dvd_iff.mp (h g)
      · obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp h0
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
        exact (hq g i a x).symm.trans (PowerSeries.X_pow_dvd_iff.mp (h' g) i i.isLt)
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨jet N x, (he x).mpr hx⟩
  · rintro ⟨b,hb⟩
    obtain ⟨x, rfl⟩ := onto N b
    exact ⟨x, (he x).mp hb⟩
theorem stable {X : Type} (P : Γ → MvPolynomial (U ⊕ Γ) k) (N : ℕ) (hN : 0 < N)
    (A : X → U → PowerSeries k)
    (ht : ∀ T : Finset (MvPolynomial ((U × Fin N) ⊕ (Γ × Fin N)) k),
      let S := {z : X | ∃ b : Γ × Fin N → k,
        ∀ f ∈ T, MvPolynomial.eval (Sum.elim (jet N (A z)) b) f = 0}
      S.Finite ∨ Sᶜ.Finite) :
    ∃ W : Set X, W ∈ cofinite ∧ ∀ z ∈ W, ∀ w ∈ W, ∀ m : Γ → ℕ,
      (∀ g, m g ≤ N) → (feasible P m (A z) ↔ feasible P m (A w)) := by
  classical
  let test (d : Γ → Fin (N+1)) (z : X) := feasible P (fun g => (d g).val) (A z)
  have aux (d : Γ → Fin (N+1)) : ∃ b : Prop, ∀ᶠ z in cofinite, test d z ↔ b := by
    obtain ⟨T,hT⟩ := project P N hN (fun g => (d g).val) (fun g => Nat.le_of_lt_succ (d g).isLt)
    let S := {z : X | ∃ b : Γ × Fin N → k,
      ∀ f ∈ T, MvPolynomial.eval (Sum.elim (jet N (A z)) b) f = 0}
    rcases ht T with h | h
    · refine ⟨False, ?_⟩
      have hc : Sᶜ ∈ cofinite := mem_cofinite.mpr (by simpa only [compl_compl] using h)
      filter_upwards [hc] with z hz
      exact iff_false_intro (fun h => hz ((hT (A z)).mp h))
    · refine ⟨True, ?_⟩
      have hc : S ∈ cofinite := mem_cofinite.mpr h
      filter_upwards [hc] with z hz
      exact iff_true_intro ((hT (A z)).mpr hz)
  choose b hb using aux
  let W := {z | ∀ d, test d z ↔ b d}
  refine ⟨W, eventually_all.mpr hb, ?_⟩
  intro z hz w hw m hm
  let d : Γ → Fin (N+1) := fun g => ⟨m g, Nat.lt_succ_of_le (hm g)⟩
  exact (hz d).trans (hw d).symm

theorem weights {r : ℕ} (β : Γ → Fin r → ℕ) (L : ℕ) (d : Fin r → ℕ) (g : Γ) :
    (∑ i, β g i * min (d i) L) ≤ (1 + Finset.univ.sup (fun h => ∑ i, β h i)) * L := by
  calc
    _ ≤ ∑ i, β g i * L := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (min_le_right _ _)
    _ = (∑ i, β g i) * L := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ <| (Finset.le_sup (f := fun h => ∑ i, β h i)
      (Finset.mem_univ g)).trans (Nat.le_add_left _ _)

end Jet123

theorem Conjectures.LanglandsBridges.CanonicalPositionUniformJet : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (r s : ℕ) (Γ : Type) [Fintype Γ] [DecidableEq Γ] (β : Γ → Fin r → ℕ)
      (P : Γ → MvPolynomial (Fin s ⊕ Γ) k),
      let I := Fin r
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let ht := fun g => ∑ i, β g i
      let H := 1 + Finset.univ.sup ht
      let L := (H^2)^(r+1)
      let N := H*L
      let grade := fun (d : I → ℕ) (g : Γ) => ∑ i, β g i * d i
      let eval := fun (a : Fin s → R) (x : Γ → R) (g : Γ) =>
        MvPolynomial.eval₂ PowerSeries.C (Sum.elim a x) (P g)
      let feasible := fun (a : Fin s → R) (d : I → ℕ) =>
        ∃ x : Γ → R, (∀ g, t ∣ x g) ∧ ∀ g, t ^ grade d g ∣ eval a x g
      let cap := fun d : I → ℕ => fun i => min (d i) L
      let jet := fun (a : Fin s → R) (j : Fin s × Fin N) =>
        PowerSeries.coeff j.2.val (a j.1)
      let prior := fun (a : Fin s → R) (J : Finset I) =>
        ∀ B : Finset I, B.Nonempty →
          let out := fun g => ∃ i ∈ B, β g i ≠ 0
          let part := fun (d : I → ℕ) g => ∑ i ∈ B, β g i * d i
          let n := fun d => Finset.univ.sup (fun g => if out g then 0 else grade d g)
          (∀ d, (feasible a d → ∀ i ∈ B, i ∉ J →
            ∃ g, out g ∧ part d g < 1 + ht g)) ∧
          (B ⊆ J → ∃ W : Γ → MvPolynomial Γ R, ∀ d,
            let levi := ∃ x : Γ → R, (∀ g, t ∣ x g) ∧
              (∀ g, (¬ out g → t ^ grade d g ∣ MvPolynomial.eval x (W g)))
            (levi → feasible a d) ∧
            ((∀ g, (out g → n d * (1+ht g) < part d g + (1+ht g))) →
              (feasible a d → levi)))
      (∀ g, 0 < ht g) →
      ((∀ (a : Fin s → R) (J : Finset I), (prior a J →
        ∀ d, (feasible a d ↔ feasible a (cap d)) ∧
          ∀ b, (jet b = jet a → (feasible a d ↔ feasible b (cap d)))))) ∧
      ∀ (X K : Type) [Infinite X] [Field K] [CharP K p]
        (diff : K → K) (val : X → K → k)
        (F : I → Γ → K) (e : I → ℕ)
        (v : X → I → Γ → R) (M : X → I → Matrix Γ Γ k)
        (A : X → Fin s → R),
        let den := fun i => p^(e i)
        let J := Finset.univ.filter (fun i => e i = 0)
        let rat := fun B : Finset I =>
          ∀ i : I, i ∉ B → ∀ g, ∃ u : K, u ^ den i = F i g
        let good := fun z : X => ∀ i : I, (i ∉ J →
          ∃ g, PowerSeries.coeff 1 (v z i g) ≠ 0)
        (∀ f, (diff f = 0 ↔ ∃ u : K, u^p = f)) →
        (∀ f, (f ≠ 0 → ∀ᶠ z in Filter.cofinite, val z f ≠ 0)) →
        (∀ i, (e i ≠ 0 → ∃ g, ¬ ∃ u : K, u^p = F i g)) →
        (∀ i, (e i ≠ 0 → ∀ᶠ z in Filter.cofinite,
          ∀ g, ((M z i).mulVec (fun h => PowerSeries.coeff 1 (v z i h)) g) ^ den i =
            val z (diff (F i g)))) →
        (∀ z, (good z → prior (A z) J)) →
        (∀ T : Finset (MvPolynomial ((Fin s × Fin N) ⊕ (Γ × Fin N)) k),
          let S := {z : X | ∃ b : Γ × Fin N → k,
            ∀ f ∈ T, MvPolynomial.eval (Sum.elim (jet (A z)) b) f = 0}
          S.Finite ∨ Sᶜ.Finite) →
        (∀ B : Finset I, (rat B ↔ Jᶜ ⊆ B)) ∧
        ∃ U : Set X, Uᶜ.Finite ∧ U.Nonempty ∧
          (∀ z ∈ U, good z ∧ ∀ i : I, (i ∈ J ↔
            ∀ g n, (¬ den i ∣ n → PowerSeries.coeff n (v z i g) = 0))) ∧
          (∀ z ∈ U, ∀ w ∈ U, ∀ d, (feasible (A z) d ↔ feasible (A w) d))) := by
  classical
  intro k _ _ p _ _ r s Γ _ _ β P I R t ht H L N grade eval feasible cap jet prior hht
  have hH : 0 < H := by unfold H; omega
  have hN : 0 < N := by unfold N L; positivity
  have hcap : ∀ a J, prior a J → ∀ d, (feasible a d ↔ feasible a (cap d)) :=
    Cap123.cap k p r s Γ β P hht
  have hm (d : I → ℕ) : ∀ g, grade (cap d) g ≤ N := Jet123.weights β L d
  constructor
  · intro a J hJ d
    refine ⟨hcap a J hJ d, ?_⟩
    intro b hb
    obtain ⟨T,hT⟩ := Jet123.project P N hN (grade (cap d)) (hm d)
    refine (hcap a J hJ d).trans ((hT a).trans (Iff.trans ?_ (hT b).symm))
    change Jet123.jet N b = Jet123.jet N a at hb
    rw [hb]
  intro X K _ _ _ diff val F e v M A den J rat good hdiff hval he hM hprior hT
  obtain ⟨hrat, hgood⟩ := Rat123.rat k p I Γ X K diff val F e v M hdiff hval he hM
  obtain ⟨W,hW,hstable⟩ := Jet123.stable P N hN A hT
  let U := W ∩ {z : X | good z ∧ ∀ i : I, (i ∈ J ↔
    ∀ g n, (¬ den i ∣ n → PowerSeries.coeff n (v z i g) = 0))}
  have hu : U ∈ Filter.cofinite := Filter.inter_mem hW hgood
  refine ⟨hrat, U, Filter.mem_cofinite.mp hu, Filter.nonempty_of_mem hu, fun z hz => hz.2, ?_⟩
  intro z hz w hw d
  exact (hcap (A z) J (hprior z hz.2.1) d).trans
    ((hstable z hz.1 w hw.1 (grade (cap d)) (hm d)).trans
      (hcap (A w) J (hprior w hw.2.1) d).symm)
