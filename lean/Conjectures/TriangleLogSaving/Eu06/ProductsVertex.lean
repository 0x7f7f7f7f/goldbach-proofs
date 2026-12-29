import Conjectures.TriangleLogSaving.Eu06.ProductsCount

open Finset Real EK04
open scoped Classical
noncomputable section
namespace EU6.SupplyAux

variable {Y Q P j k d T v r : ℕ} {C : Color d → ℕ} {x : ZMod P}

/-- A vertex keeps the prime p, the color prime t and the short residual h.
The discarded prime r can vary along this vertex. -/
structure Label (d : ℕ) where
  color : Color d
  p : ℕ
  t : ℕ
  h : ℕ
deriving Inhabited

structure Valid (Y Q k : ℕ) (C : Color d → ℕ) (v : ℕ) (a : Label d) : Prop where
  value : v = a.p * a.t * a.h
  large : a.p.Prime ∧ Y^k < a.p ∧ a.p ≤ Y^(k+4)
  middle : a.t ∈ tips Y (C a.color)
  small : 0 < a.h ∧ a.h ≤ Y^7 ∧ Nat.Coprime Q a.h

structure Realized (Y Q k : ℕ) (C : Color d → ℕ) (x : ZMod P) (v r : ℕ) : Prop where
  value : x.val = v*r
  factor : r.Prime ∧ Y^400 < r ∧ r ≤ Y^496
  label : ∃ a, Valid Y Q k C v a

theorem realize (hy : 2 ≤ Y) (hq : 2 ≤ Q) (hc : ∀ i, 0 < C i) (hs : ∀ i, 2*C i ≤ Y)
    (l : Levels j k) {i : Color d} {D : Finset ℕ} (hD : D ⊆ allDivs Y (C i) j)
    (hx : x ∈ supp Y Q P D) :
    ∃ v r, Realized Y Q k C x v r ∧ ∃ a, Valid Y Q k C v a ∧ a.color = i := by
  obtain ⟨_,hg,m,hm,hd⟩ := mem_filter.mp hx
  obtain ⟨b,hb⟩ := hd
  have shape := shape_of_mem hy (hc i) (hs i) l (hD hm)
  obtain ⟨hb₀,hb₁⟩ := shape.residue hy hg hb
  have hcop : Nat.Coprime Q b := by
    have he : b*m ≡ 1 [MOD Q] := by
      rw [Nat.ModEq, mul_comm, ← hb, hg.2.2, Nat.mod_eq_of_lt (show 1 < Q by omega)]
    exact (Nat.coprime_of_mul_modEq_one m he).symm
  obtain ⟨u,hu,p,hp,rfl⟩ := mem_appendPrimes.mp (hD hm)
  obtain ⟨hpp,hpl,hpu,_⟩ := end_bounds hy (hc i) (hs i) l hu hp
  obtain ⟨t,ht,r,hr,rfl⟩ := mem_addBand.mp hu
  let a : Label d := ⟨i,p,t,b⟩
  have hv : Valid Y Q k C (p*t*b) a := ⟨rfl,⟨hpp,hpl,hpu⟩,ht,⟨hb₀,hb₁.le,hcop⟩⟩
  obtain ⟨hrp,hrl,hru⟩ := mem_band.mp hr
  have hy₀ : 0 < Y := by omega
  refine ⟨p*t*b,r,⟨?_,⟨hrp,(Nat.pow_le_pow_right hy₀ l.jlo).trans_lt hrl,
    hru.trans (Nat.pow_le_pow_right hy₀ l.jhi)⟩,a,hv⟩,a,hv,rfl⟩
  rw [hb]
  ac_rfl

theorem vertex_size (hy : 2 ≤ Y) (hc : ∀ i, 0 < C i) (hs : ∀ i, 2*C i ≤ Y)
    (l : Levels j k) {a : Label d} (hv : Valid Y Q k C v a) : 0 < v ∧ v ≤ Y^1650 := by
  have ht := tip_bounds hy (hc a.color) (hs a.color) hv.middle
  rw [hv.value]
  refine ⟨Nat.mul_pos (Nat.mul_pos hv.large.1.pos (tip_mem.mp hv.middle).1.pos) hv.small.1,?_⟩
  refine (Nat.mul_le_mul (Nat.mul_le_mul hv.large.2.2 ht.2) hv.small.2.1).trans ?_
  rw [← pow_add, ← pow_add]
  have := l.khi
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem middle_det (hy : 2 ≤ Y) (hc : ∀ i, 0 < C i) (hs : ∀ i, 2*C i ≤ Y)
    (l : Levels j k) {a b : Label d} {w s : ℕ}
    (ha : Valid Y Q k C v a) (hb : Valid Y Q k C w b)
    (hv : Realized Y Q k C x v r) (hw : Realized Y Q k C x w s) : a.t = b.t := by
  have hat := (tip_mem.mp ha.middle).1
  have habt := tip_bounds hy (hc a.color) (hs a.color) ha.middle
  have hy₀ : 0 < Y := by omega
  have hd : a.t ∣ x.val := by
    rw [hv.value,ha.value]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  rw [hw.value, hb.value] at hd
  rcases hat.dvd_mul.mp hd with hd|hd
  · rcases hat.dvd_mul.mp hd with hd|hd
    · rcases hat.dvd_mul.mp hd with hd|hd
      · have he := (Nat.prime_dvd_prime_iff_eq hat hb.large.1).mp hd
        have := l.klo
        exact ((habt.2.trans (Nat.pow_le_pow_right hy₀ (by omega : 126 ≤ k))).trans_lt
          hb.large.2.1).ne he |>.elim
      · exact (Nat.prime_dvd_prime_iff_eq hat (tip_mem.mp hb.middle).1).mp hd
    · exact (habt.1.not_ge (((Nat.le_of_dvd hb.small.1 hd).trans hb.small.2.1).trans
        (Nat.pow_le_pow_right hy₀ (by decide)))).elim
  · have he := (Nat.prime_dvd_prime_iff_eq hat hw.factor.1).mp hd
    exact ((habt.2.trans (Nat.pow_le_pow_right hy₀ (by decide : 126 ≤ 400))).trans_lt
      hw.factor.2.1).ne he |>.elim

theorem color_det (hy : 2 ≤ Y) (hc : ∀ i, 0 < C i) (hs : ∀ i, 2*C i ≤ Y)
    (hsep : ∀ i j, i ≠ j → 4*C i < C j ∨ 4*C j < C i)
    (l : Levels j k) {a b : Label d} {w s : ℕ}
    (ha : Valid Y Q k C v a) (hb : Valid Y Q k C w b)
    (hv : Realized Y Q k C x v r) (hw : Realized Y Q k C x w s) : a.color = b.color := by
  have ht := middle_det hy hc hs l ha hb hv hw
  obtain ⟨_,hal,hau⟩ := tip_mem.mp ha.middle
  obtain ⟨_,hbl,hbu⟩ := tip_mem.mp hb.middle
  by_contra h
  rcases hsep _ _ h with hh|hh
  · have hh' := Nat.mul_le_mul_right (Y^125) (show 2*C a.color ≤ C b.color by omega)
    exact hbl.not_ge (ht ▸ hau.trans hh')
  · have hh' := Nat.mul_le_mul_right (Y^125) (show 2*C b.color ≤ C a.color by omega)
    exact hal.not_ge (ht.symm ▸ hbu.trans hh')

private theorem pick {α β : Type} [Inhabited β] (R : α → β → Prop) :
    ∃ f : α → β, ∀ x, (∃ y, R x y) → R x (f x) := by
  have h (x : α) : ∃ y, (∃ z, R x z) → R x y := by
    by_cases h : ∃ z, R x z
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨default, fun hh => (h hh).elim⟩
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

theorem assemble (hy : 2 ≤ Y) (hq : 2 ≤ Q) (hc : ∀ i, 0 < C i) (hs : ∀ i, 2*C i ≤ Y)
    (hsep : ∀ i j, i ≠ j → 4*C i < C j ∨ 4*C j < C i)
    (l : Levels j k) (D : Color d → Finset ℕ) (hD : ∀ i, D i ⊆ allDivs Y (C i) j)
    (hsize : ∀ i, T ≤ (supp Y Q P (D i)).card ∧ (supp Y Q P (D i)).card ≤ T+Y^7) :
    Nonempty (Product Y Q P d T C k) := by
  obtain ⟨z,hz⟩ := pick (fun (x : ZMod P) (w : ℕ × ℕ) => Realized Y Q k C x w.1 w.2)
  obtain ⟨a,ha⟩ := pick (Valid Y Q k C)
  have hw (i : Color d) (x : ZMod P) (hx : x ∈ supp Y Q P (D i)) :
      Realized Y Q k C x (z x).1 (z x).2 ∧
      Valid Y Q k C (z x).1 (a (z x).1) ∧ (a (z x).1).color = i := by
    obtain ⟨v,r,hv,b,hb,hbi⟩ := realize hy hq hc hs l (hD i) hx
    have hz' := hz x ⟨(v,r),hv⟩
    have ha' := ha _ hz'.label
    exact ⟨hz',ha',(color_det hy hc hs hsep l ha' hb hz' hv).trans hbi⟩
  have vert (i : Color d) (x : ZMod P) (hx : x ∈ supp Y Q P (D i)) :
      0 < (z x).1 ∧ (z x).1 ≤ Y^1650 ∧ (z x).1 ∣ x.val ∧ (a (z x).1).color = i := by
    obtain ⟨hr,hv,hc'⟩ := hw i x hx
    obtain ⟨hp,hu⟩ := vertex_size hy hc hs l hv
    exact ⟨hp,hu,⟨(z x).2,hr.value⟩,hc'⟩
  let B : Side Y Q P d T := ⟨D, fun x => (z x).1, fun v => (a v).color,
    fun i _ hm => shape_of_mem hy (hc i) (hs i) l (hD i hm), hsize, vert⟩
  refine ⟨⟨B,fun v => (a v).p,fun v => (a v).t,fun v => (a v).h,fun x => (z x).2,?_⟩⟩
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨hr,hv,_⟩ := hw i x hi
  obtain ⟨hpp,hpl,hpu⟩ := hv.large
  obtain ⟨htp,htl,htu⟩ := tip_mem.mp hv.middle
  obtain ⟨hrp,hrl,hru⟩ := hr.factor
  refine ⟨?_,hpp,hpl,hpu,htp,htl,htu,hrp,hrl,hru,hv.small⟩
  exact hr.value.trans ((congrArg (· * (z x).2) hv.value).trans (mul_right_comm _ _ _))

end EU6.SupplyAux
