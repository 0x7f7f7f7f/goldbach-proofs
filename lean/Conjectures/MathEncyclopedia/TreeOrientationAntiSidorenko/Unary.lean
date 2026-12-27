import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Even
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Spectral
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.BernsteinCert
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Three
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Frame
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Selection

section
noncomputable section
namespace Arbor.EvenRow
open GlobalTree Fund Finset

variable {n : ℕ} {s t : Fin n → Bool} {k : Fin n → Chart} {v : Entry}

def onlyFee (v w : Entry) (θ z : ℝ) : ℝ :=
  (1/6 + 2*θ*z/3)*(v.b z)^2 - θ*v.b z +
  (1/6 + 2*θ*z/3)*z*(w.b z)^2

def onlyYield (v w : Entry) (χ ω θ z : ℝ) : ℝ :=
  v.M z + K z*(χ*(v.e z)^2+ω*(z^2*(w.b z - w.b q)^2)) +
    w.G z + 3/10*w.x z - onlyFee v w θ z

theorem only_A (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (i : Fin n) (hb : ∀ j, j ≠ i → (k j).entry.b = (fun _ => 0)) (z : ℝ) :
    v.a z = -bandSign (s i) * z * (k i).entry.b z := by
  have h0 := ha
  rw [hv.2.2.1,Chart.row] at h0 ⊢
  simp only [zero_mul,sub_zero,mul_one] at h0
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,h0,zero_sub]
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hj
    rw [hb j hj,mul_zero,mul_zero]
  · simp

theorem only_squares (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (i : Fin n) (hb : ∀ j, j ≠ i → (k j).entry.b = (fun _ => 0)) (z : ℝ) :
    (v.a z)^2 = z^2 * (k i).entry.b z ^ 2 ∧
    v.F z ^ 2 = z^2 * ((k i).entry.b z - (k i).entry.b q)^2 := by
  have he : Jet.slope v.a = -bandSign (s i) * (k i).entry.b q := by
    rw [Jet.slope,ha,sub_zero,only_A hv ha i hb Jet.q,div_eq_iff Jet.q_pos.ne']
    change -bandSign (s i) * q * (k i).entry.b q = -bandSign (s i) * (k i).entry.b q * q
    ring
  rw [Entry.F,Jet.line,ha,he,only_A hv ha i hb z]
  cases h : s i <;> norm_num [bandSign] <;> constructor <;> ring

theorem only_fee (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (i : Fin n) (hb : ∀ j, j ≠ i → (k j).entry.b = (fun _ => 0)) (θ : ℝ)
    {z : ℝ} (_hz : 0 < z) :
    rowFee θ z (v.a z) (v.b z) = onlyFee v (k i).entry θ z := by
  rw [rowFee, (only_squares hv ha i hb z).1]
  unfold c onlyFee
  field_simp
  ring

theorem only_raw (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (i : Fin n) (hi : (k i).shape.Active)
    (hb : ∀ j, j ≠ i → (k j).entry.b = (fun _ => 0))
    (hn : ∀ j, j ≠ i → ¬(k j).shape.Active)
    (χ ω θ : ℝ) {z : ℝ} (hz : 0 < z) :
    raw (.node n s t k v) χ ω θ z = onlyYield v (k i).entry χ ω θ z := by
  have har : (Chart.node n s t k v).shape.Active :=
    Shape.active_node.mpr (Or.inr ⟨i,hi⟩)
  have hm : (∑ j, (k j).act) = 1 := by
    rw [Finset.sum_eq_single i]
    · rw [Chart.act,ite_eq_left hi]
    · intro j _ hj
      rw [Chart.act,ite_eq_right (hn j hj)]
    · simp
  have hg : (∑ j, (k j).entry.G z) = (k i).entry.G z := by
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      simp [Entry.G,G,Entry.e,Entry.x,Jet.line,Jet.slope,hb j hj]
    · simp
  have hX : (∑ j, 3/10*(k j).entry.x z) = 3/10*(k i).entry.x z := by
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      simp [Entry.x,Jet.line,Jet.slope,hb j hj]
    · simp
  rw [raw,Chart.charge,childCenter,Chart.entry,hm,hg]
  have hz1 : (Chart.node n s t k v).act = 1 := ite_eq_left har
  simp only [hX,hz1,sub_self,mul_zero,add_zero,(only_squares hv ha i hb z).2,
    only_fee hv ha i hb θ hz,onlyYield]

theorem single_raw (x : Chart.Stage) (hs : Seed x)
    (d : Fin x.n → Bool) {g ω : ℝ} (hc : Seal x d g ω) (he : Even x.n)
    (i : Fin x.n) (hi : (x.kid i).shape.Active)
    (hn : ∀ j, j ≠ i → ¬(x.kid j).shape.Active) (χ θ : ℝ)
    {z : ℝ} (hz : 0 < z) :
    raw (x.close d g) χ ω θ z = onlyYield (x.close d g).entry (x.kid i).entry χ ω θ z := by
  have hv : (Chart.node x.n d x.e x.kid (x.close d g).entry).ValidTree := hs.close_valid hc.inside
  have ha : (x.close d g).entry.a 0 = 0 :=
    hc.inside.1.trans (ite_eq_right (Nat.not_odd_iff_even.mpr he))
  exact only_raw hv ha i hi (fun j hj => (hs.zero j (hn j hj)).1) hn χ ω θ hz

theorem single_combo {m l θ : ℝ}
    (ht : (0 ≤ l ∧ θ = 1/2) ∨ (l ≤ 0 ∧ θ = 33/20)) :
    m-l + max 0 l/2 = m-θ*l - 13/10 * (max 0 (-l) / 2) := by
  rcases ht with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]; ring
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]; ring

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open GlobalTree Fund

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {p : Chart} {cap ω : ℝ} {x : Chart.Stage} {d : Fin x.n → Bool} {g : ℝ}

theorem u_from (h : Serves request sp p ω cap) (hv : p.ValidTree) (ha : p.entry.a 0 = 0)
    (hp : p.shape.Active) (hn : ¬LiveLeaf p) (hω : 2 ≤ ω) :
    Offers sp p cap (uMenu p.entry) := by
  apply h.raw ha hp hn
  cases p with
  | node n s t k v => exact fits_u hv ha (act_le_sum hp hn) le_rfl hω

theorem r_from (h : Serves request sp p ω cap) (hv : p.ValidTree) (ha : p.entry.a 0 = 0)
    (hp : p.shape.Active) (hn : ¬LiveLeaf p) (hω : 2 ≤ ω) :
    Offers sp p cap (rMenu p.entry) := by
  apply h.raw ha hp hn
  cases p with
  | node n s t k v => exact fits_r hv ha (act_le_sum hp hn) le_rfl hω

theorem yield_from (h : Serves request sp p ω cap) (hv : p.ValidTree)
    (ha : p.entry.a 0 = 0) (hp : p.shape.Active) (hn : ¬LiveLeaf p) :
    ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
      ∀ θ : ℝ, Pay sp m l cap θ (fun z => yieldAt p.entry 1 ω θ z + surplus p z) := by
  obtain ⟨m,l,hd,hl,hraw⟩ := take_raw (h.universal ha hp hn)
  refine ⟨m,l,hd,hl,fun θ => (hraw θ).weaken ?_⟩
  cases p with
  | node n s t k v => exact fun _ hz hu => signed_yield hv ha 1 ω θ hz hu

theorem single_from (h : Serves request sp (x.close d g) ω cap) (hs : Seed x)
    (hc : Seal x d g ω) (he : Even x.n) (i : Fin x.n) (hi : (x.kid i).shape.Active)
    (hn : ∀ j, j ≠ i → ¬(x.kid j).shape.Active) :
    ∃ m l, Duo sp (x.close d g) m l ∧ l ≤ sp.moment (x.close d g).entry.b ∧
      ∀ θ : ℝ, Pay sp m l cap θ (onlyYield (x.close d g).entry (x.kid i).entry 1 ω θ) := by
  have ha : (x.close d g).entry.a 0 = 0 :=
    hc.inside.1.trans (ite_eq_right (Nat.not_odd_iff_even.mpr he))
  have hp : (x.close d g).shape.Active := Shape.active_node.mpr (Or.inr ⟨i,hi⟩)
  have hn' : ¬LiveLeaf (x.close d g) := fun hh => hh.2 i hi
  obtain ⟨m,l,hd,hl,hraw⟩ := take_raw (h.universal ha hp hn')
  exact ⟨m,l,hd,hl,fun θ => (hraw θ).weaken
    (fun _ hz _ => (single_raw x hs d hc he i hi hn 1 θ hz).ge)⟩

theorem single_values (hs : Seed x) (hc : Seal x d g ω) (he : Even x.n) (i : Fin x.n)
    (hn : ∀ j, j ≠ i → ¬(x.kid j).shape.Active) (z : ℝ) :
    (x.close d g).entry.a z = -bandSign (d i) * z * (x.kid i).entry.b z ∧
    (x.close d g).entry.F z ^ 2 = z^2 * ((x.kid i).entry.b z - (x.kid i).entry.b q)^2 := by
  have hv : (Chart.node x.n d x.e x.kid (x.close d g).entry).ValidTree := hs.close_valid hc.inside
  have ha : (x.close d g).entry.a 0 = 0 :=
    hc.inside.1.trans (ite_eq_right (Nat.not_odd_iff_even.mpr he))
  have hb := fun j hj => (hs.zero j (hn j hj)).1
  exact ⟨only_A hv ha i hb z,(only_squares hv ha i hb z).2⟩

theorem pay_single {v w : Entry} {m l θ : ℝ} (ht : (0 ≤ l ∧ θ=1/2) ∨ (l ≤ 0 ∧ θ=33/20))
    (h : Pay sp m l cap θ (onlyYield v w 1 ω θ)) :
    m - l + max 0 l/2 ≤ cap - 13/10*(max 0 (-l) / 2) +
      sp.moment (fun z => onlyFee v w θ z -
        (v.M z + K z*(1*(v.e z)^2+ω*(z^2*(w.b z-w.b q)^2)) + w.G z + 3/10*w.x z)) := by
  unfold Pay onlyYield at h
  rw [sp.moment_sub] at h
  rw [single_combo ht,sp.moment_sub]
  linarith only [h]

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {p : Chart} {ω cap : ℝ}

theorem Offers.minus_zero (h : Offers sp p cap (minusMenu p.entry)) (hd : p.entry.d = 0) :
    Offers sp p cap (extraMenu p.entry) := by
  refine h.restrict (fun _ _ _ => True.intro) ?_
  rintro _ _ ⟨_,⟨rfl,rfl⟩,rfl⟩
  refine ⟨_,⟨9/20,⟨Or.inr rfl,rfl⟩,rfl⟩,?_⟩
  intro z _ _
  simp [extraPay,hd]

theorem Offers.minus_center (h : Offers sp p cap (minusMenu p.entry)) :
    Offers sp p cap (centerMenu p) := by
  refine h.restrict (fun _ _ _ => True.intro) ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨_, ⟨9/20,⟨Or.inr rfl,rfl⟩,rfl⟩, ?_⟩
  intro z _ _
  unfold rates Entry.J outNeg
  linarith only [sq_nonneg (p.entry.a z - p.entry.a 0), sq_nonneg (p.entry.e z),
    le_max_left 0 (p.entry.e z), sq_nonneg (p.entry.F z)]

theorem leaf_cost {z θ : ℝ} (ht : 3/4 ≤ θ) :
    3/10 * θ ≤ leafCap z + θ * 1 := by
  unfold leafCap BridgeLemmas.muStar
  split_ifs <;> linarith only [sq_nonneg z,ht]

theorem Offers.high_rates (h : Offers sp p cap (highLeaf sp.moment))
    (hA : p.entry.a = fun _ => 1) (hB : p.entry.b = fun _ => 1)
    {tiers : ℝ → ℝ → Prop} {extra : ℝ → ℝ}
    (ht : ∀ θ j, tiers θ j → 3/4 ≤ θ) (he : ∀ z, extra z = 0) :
    Offers sp p cap (standardMenu p.entry tiers extra) := by
  have hd := Offers.live h
  refine Offers.of_rates hd.1 (by rw [hB]) ?_
  intro θ j hh
  have hf : sp.moment (fun z => rates p.entry θ j z + extra z) ≤
      sp.moment (fun z => leafCap z + θ * 1) := by
    apply Fund.moment_mono_pos
    intro z _ _
    simpa [rates,Entry.J,Entry.x,Entry.e,Jet.line,Jet.slope,hA,hB,he] using
      leaf_cost (z := z) (ht θ j hh)
  rw [sp.moment_add leafCap (fun _ => θ * 1),sp.moment_smul θ (fun _ => 1)] at hf
  unfold Pay
  linarith only [hf,hd.2]

theorem Serves.of_high_leaf (hv : p.ValidTree) (hpr : p.shape.Pruned)
    (ha : p.entry.a 0 = 1) (hl : LiveLeaf p)
    (h : Offers sp p cap (highLeaf sp.moment)) : Serves request sp p ω cap := by
  obtain ⟨hA,hB⟩ := live_high_data hv hpr ha hl
  have hp : Offers sp p cap (standardMenu p.entry plainTiers (fun _ => 0)) := by
    refine h.high_rates hA hB ?_ (fun _ => rfl)
    rintro _ _ ⟨rfl|rfl,rfl⟩ <;> norm_num
  have hn : Offers sp p cap (minusMenu p.entry) := by
    refine h.high_rates hA hB ?_ ?_
    · rintro _ _ ⟨rfl|rfl,rfl⟩ <;> norm_num
    intro z
    simp [outNeg,Entry.e,Entry.F,Entry.x,Jet.line,Jet.slope,hA,hB]
  intro menu hm
  change Ask p ω sp.moment menu at hm
  cases hm with
  | center => exact hn.minus_center
  | dead ht => exact (ht hl.1).elim
  | high => exact h
  | plain => exact hp
  | minus => exact hn
  | extra => exact hn.minus_zero (by simp [Entry.d,Jet.slope,hB])
  | plus _ h0 => exact (h0 hl).elim
  | even h0 | flex h0 | raw h0 => exact (zero_ne_one (h0.symm.trans ha)).elim

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.GlobalTree

open Chart Finset

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {p : Chart} {ω cap : ℝ}

theorem Offers.dead_rates (h : Offers sp p cap deadMenu)
    (ha : p.entry.a = fun _ => p.entry.a 0) (hb : p.entry.b = fun _ => 0)
    (tiers : ℝ → ℝ → Prop) {extra : ℝ → ℝ} (he : ∀ z, extra z = 0) :
    Offers sp p cap (standardMenu p.entry tiers extra) := by
  obtain ⟨hd,hc⟩ := h.dead
  refine Offers.of_rates hd (by simp [hb,sp.moment_const]) ?_
  intro θ j _
  refine Pay.weaken (f := fun _ => 0) (by simpa [Pay,sp.moment_const] using hc) ?_
  intro z _ _
  unfold rates Entry.J
  have h1 : p.entry.a z = p.entry.a 0 := congrFun ha z
  simp [Entry.x,Entry.e,Jet.line,Jet.slope,h1,hb,he]

theorem Offers.dead_flex (h : Offers sp p cap deadMenu)
    (ha : p.entry.a = fun _ => 0) (hb : p.entry.b = fun _ => 0)
    {menu : Menu} (hf : EvenRow.Flexible p.entry menu) : Offers sp p cap menu := by
  obtain ⟨hd,hc⟩ := h.dead
  refine ⟨0,0,hd,by simp [hb,sp.moment_const],hf.1 _ _,?_⟩
  intro θ f htf
  refine Pay.weaken (f := fun _ => 0) (by simpa [Pay,sp.moment_const] using hc) ?_
  intro z hz hu
  rcases hf.2 θ f htf with ⟨_,h1⟩|⟨_,_,h1⟩
  · simpa [EvenRow.small,Entry.x,Entry.e,Entry.F,Jet.line,Jet.slope,ha,hb] using h1 z hz hu
  simpa [EvenRow.normal,rates,Entry.J,Entry.e,Entry.x,Entry.F,Jet.line,Jet.slope,ha,hb]
    using h1 z hz hu

theorem Serves.of_dead (hp : p.ValidTree) (hpr : p.shape.Pruned) (hn : ¬p.shape.Active)
    (h : Offers sp p cap deadMenu) : Serves request sp p ω cap := by
  obtain ⟨ha,hb⟩ := dead_data hp hpr hn
  have h0 : ∀ z, outNeg p.entry z = 0 := by
    intro z
    have h1 : p.entry.a z = p.entry.a 0 := congrFun ha z
    have h2 : p.entry.a Jet.q = p.entry.a 0 := congrFun ha Jet.q
    simp [outNeg,Entry.x,Entry.e,Entry.F,Jet.line,Jet.slope,h1,h2,hb]
  have hm : Offers sp p cap (minusMenu p.entry) := h.dead_rates ha hb negativeTiers h0
  intro menu hq
  change Ask p ω sp.moment menu at hq
  cases hq with
  | center => exact h.dead_center hb
  | dead => exact h
  | high _ hl | even _ hl => exact (hn hl.1).elim
  | plain => exact h.dead_rates ha hb plainTiers (fun _ => rfl)
  | minus => exact hm
  | plus => exact h.dead_rates ha hb strongTiers (fun _ => rfl)
  | extra => exact hm.minus_low (congrFun hb 0)
  | flex hA hF =>
    rw [hA] at ha
    exact h.dead_flex ha hb hF
  | raw _ h0 => exact (hn h0).elim

variable {n : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}

theorem bound_small [Nonempty W] (hp : (Chart.node n d t c v).ValidTree)
    (hn : n ≤ 1) (hb : v.b = fun _ => 0)
    (hk : ∀ i, Duo sp (c i) 0 0) :
    Bound A (msg (skew A) (Chart.node n d t c v).signed) 0 (sp.pair v.a v.b) 0 := by
  let L := sp.pair v.a v.b
  have ha : -avg L - 2 * avg (fun _ : W => (0:ℝ)) = 0 := by
    rw [show avg L = -sp.moment v.b from sp.avg_pair v.a v.b,hb,sp.moment_const,spe_avg_const]
    ring
  nth_rw 2 [← ha]
  refine affine_bound (A := A) (L := L) (E := fun _ => 0) (fun _ => le_rfl) ?_
  intro x
  rw [Chart.input_prod,Real.exp_zero,one_mul,add_zero]
  have he : L x = ∑ i, (c i).outFun sp (d i) (t i) x := by
    unfold L
    rw [hp.2.2.1,hp.2.2.2]
    exact (Chart.outFun_sum d t c x).symm
  rw [he]
  rcases (show n = 0 ∨ n = 1 by omega) with he|he
  · subst n
    simp
  subst n
  rw [Fin.sum_univ_one,Fin.prod_univ_one]
  simpa only [Real.exp_zero,sub_zero,one_mul] using ((hk 0).out (d 0) (t 0) x).2.1

theorem duo_small [Nonempty W] (hp : (Chart.node n d t c v).ValidTree)
    (hn : n ≤ 1) (hb : v.b = fun _ => 0)
    (hk : ∀ i, Duo sp (c i) 0 0) :
    Duo sp (Chart.node n d t c v) 0 0 :=
  ⟨bound_small hp hn hb hk,bound_small hp hn hb fun i => (hk i).swap⟩

theorem charge_dead (hp : (Chart.node n d t c v).ValidTree)
    (hpr : (Chart.node n d t c v).shape.Pruned)
    (hn : ¬(Chart.node n d t c v).shape.Active) (χ ω z : ℝ) :
    (Chart.node n d t c v).charge χ ω z = 0 := by
  obtain ⟨ha,hb⟩ := dead_data hp hpr hn
  have ha1 : v.a z = v.a 0 := congrFun ha z
  have ha2 : v.a Jet.q = v.a 0 := congrFun ha Jet.q
  change v.b = _ at hb
  have hi (i : Fin n) : ¬(c i).shape.Active := fun h =>
    hn (Shape.active_node.mpr (.inr ⟨i,h⟩))
  have hg (i : Fin n) : (c i).entry.G z = 0 := by
    have hzi := (dead_data (hp.1 i) (hpr.child i) (hi i)).2
    simp [Entry.G,Fund.G,Entry.e,Entry.x,Jet.line,Jet.slope,hzi]
  have hact (i : Fin n) : (c i).act = 0 := ite_eq_right (hi i)
  have hn0 : (Chart.node n d t c v).act = 0 := ite_eq_right hn
  rw [Chart.charge]
  simp [hact,hn0,hg,Entry.M,Fund.M,Fund.templ,Entry.e,Entry.F,Entry.x,Jet.line,Jet.slope,
    ha1,ha2,hb]

theorem inactive_frame [Nonempty W] {r : Frame n} {g : ℝ} {K : Fin n → ℝ}
    (hr : r.Legal) (hs : Seal r.stage d g ω)
    (hn : ¬r.stage.shape.Active)
    (hk : ∀ i, Serves request sp (r.kids i) (r.ω i) (K i)) :
    Serves request sp (r.tree d g) ω
      ((∑ i, K i) + sp.moment ((r.tree d g).charge r.χ ω)) := by
  have hv : (r.tree d g).ValidTree := hr.seed.close_valid hs.inside
  have hi (i : Fin n) : ¬(r.kids i).shape.Active :=
    fun h => hn (Shape.active_node.mpr (.inr ⟨i,h⟩))
  have h1 : n ≤ 1 := by
    rcases hr.pruned.inactive hn with h|h
    · exact le_trans (show n = 0 from congrArg Shape.arity h).le (by decide)
    exact (show n = 1 from congrArg Shape.arity h).le
  have hD : ∀ i, Duo sp (r.kids i) 0 0 := fun i => ((hk i).dead (hi i)).dead.1
  have hb : (r.tree d g).entry.b = fun _ => 0 := (hr.dead hn).1
  apply Serves.of_dead hv hr.pruned hn
  refine Offers.of_dead (duo_small (v := (r.tree d g).entry) (d := d) (t := r.t)
    (c := r.kids) hv h1 hb hD) (by rw [hb,sp.moment_const,zero_mul]) ?_
  have hz : (r.tree d g).charge r.χ ω = fun _ => 0 :=
    funext fun z => charge_dead (v := (r.tree d g).entry) (d := d) (t := r.t)
      (c := r.kids) hv hr.pruned hn _ _ z
  rw [hz,sp.moment_const,zero_mul,add_zero]
  exact sum_nonneg fun i _ => ((hk i).dead (hi i)).dead.2

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.Reflect

variable {W : Type*} [Fintype W] (A : W → W → Prop) (b : Bool)

def T (A : W → W → Prop) (y : W) : ℝ := 1 + bias A y
def D (A : W → W → Prop) (y : W) : ℝ := 1 - bias A y
def wgt (A : W → W → Prop) (b : Bool) (x y : W) : ℝ :=
  1 + if b then skew A x y else skew A y x
def mass (A : W → W → Prop) (b : Bool) (x : W) : ℝ := avg (wgt A b x)

theorem row_add (f g : W → ℝ) (x : W) :
    step (skew A) b (fun y => f y + g y) x =
      step (skew A) b f x + step (skew A) b g x := by
  simp only [step, mul_add, spe_avg_add]

theorem row_sub (f g : W → ℝ) (x : W) :
    step (skew A) b (fun y => f y - g y) x =
      step (skew A) b f x - step (skew A) b g x := by
  simp only [step, mul_sub, spe_avg_sub]

theorem row_mul (d : ℝ) (f : W → ℝ) (x : W) :
    step (skew A) b (fun y => d * f y) x = d * step (skew A) b f x := by
  unfold step
  rw [← spe_avg_smul]
  exact spe_avg_congr fun _ => mul_left_comm ..

theorem row_const (d : ℝ) (x : W) :
    step (skew A) b (fun _ => d) x = d * mass A b x := by
  unfold step
  rw [spe_avg_mul, mul_comm]
  rfl

theorem mass_nn (x : W) : 0 ≤ mass A b x :=
  spe_avg_nn fun y => (kernel_range A b x y).1

theorem row_le {f : W → ℝ} (hf : ∀ y, 0 ≤ f y) (x : W) :
    step (skew A) b f x ≤ 2 * avg f := by
  rw [← spe_avg_smul]
  exact spe_avg_mono fun y => mul_le_mul_of_nonneg_right (kernel_range A b x y).2 (hf y)

theorem bias_avg : avg (bias A) = 0 := by
  rw [bias, ← dot_one, dot_comm]
  exact dot_act_self_zero A _

theorem T_nn (y : W) : 0 ≤ T A y := by
  rw [T, bias, act]
  simp only [mul_one]
  exact le_trans (by simp) (add_le_add_right (show -1 ≤ avg (skew A y) by
    by_cases h : Nonempty W
    · rw [← spe_avg_const (W := W) (-1)]
      exact spe_avg_mono fun z => (abs_le.mp (skew_abs_le A y z)).1
    · have : IsEmpty W := not_nonempty_iff.mp h
      exact isEmptyElim y) 1)

variable [Nonempty W]

theorem T_one (x : W) : step (skew A) true (fun _ => 1) x = T A x := by
  rw [step_true, spe_avg_const]
  rfl

theorem D_one (x : W) : step (skew A) false (fun _ => 1) x = D A x := by
  rw [step_false_skew, spe_avg_const]
  rfl

theorem D_nn (x : W) : 0 ≤ D A x := by
  rw [← D_one]
  exact step_positive A _ (fun _ => zero_le_one) _

theorem T_le (x : W) : T A x ≤ 2 := by
  have h := D_nn A x
  unfold T D at *
  linarith only [h]

theorem act_L2 (g : W → ℝ) :
    dot (act (skew A) g) (act (skew A) g) ≤ (49 / 120 : ℝ) * dot g g := by
  let sp := speSplit A g
  have h := sp.dot_act_mix_act (fun _ => 1) (fun _ => 1)
  simp only [sp.mix_one, mul_one] at h
  rw [h, ← sp.moment_const]
  exact sp.moment_mono fun _ hz => hz.2

theorem avg_T_lower {f : W → ℝ} {k : ℝ} (hs : ∀ y, 0 ≤ f y ∧ f y ≤ k) :
    avg f ^ 2 ≤ k * avg (fun y => f y * T A y) := by
  have hl (y : W) : avg f + act (skew A) f y ≤ k * T A y := by
    rw [← step_true, ← T_one]
    refine (step_order A true (g := fun _ => k) (fun i => (hs i).2) y).trans ?_
    rw [row_const, row_const, one_mul]
  have hc : avg (fun y => f y * (avg f + act (skew A) f y)) ≤
      avg (fun y => k * (f y * T A y)) := by
    apply spe_avg_mono
    intro y
    rw [mul_left_comm k]
    exact mul_le_mul_of_nonneg_left (hl y) (hs y).1
  rw [spe_avg_smul] at hc
  simp only [mul_add, spe_avg_add, spe_avg_mul] at hc
  change avg f * avg f + dot f (act (skew A) f) ≤ _ at hc
  simpa only [dot_act_self_zero, add_zero, sq] using hc

theorem hinge_avg (d : ℝ) :
    avg (fun y => max 0 (d - T A y)) ≤ d^2 / 4 := by
  let f : W → ℝ := fun y => if T A y < d then 1 else 0
  have hw : ∀ y, 0 ≤ f y ∧ f y ≤ 1 := by
    intro y
    unfold f
    split <;> norm_num
  have he (y : W) : max 0 (d - T A y) = f y * d - f y * T A y := by
    unfold f
    split
    · rw [max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith)]
      ring
  simp only [he, spe_avg_sub, spe_avg_mul]
  nlinarith only [avg_T_lower A hw, sq_nonneg (d - 2 * avg f)]

theorem hinge_row (d : ℝ) (x : W) :
    step (skew A) b (fun y => max 0 (d - T A y)) x ≤ d^2 / 2 :=
  (row_le A b (fun _ => le_max_left _ _) x).trans
    (by linarith only [hinge_avg A d])

theorem mass_upper (x : W) : mass A b x ≤ 2 := by
  rw [mass, ← spe_avg_const (W := W) 2]
  exact spe_avg_mono fun y => (kernel_range A b x y).2

theorem mass_T (x : W) :
    mass A b x ^ 2 ≤ 2 * step (skew A) b (T A) x :=
  avg_T_lower A (fun y => kernel_range A b x y)

omit [Nonempty W] in
theorem row_T (x : W) :
    step (skew A) b (T A) x = mass A b x + step (skew A) b (bias A) x := by
  unfold T
  rw [row_add, row_const, one_mul]

omit [Nonempty W] in
theorem row_D (x : W) :
    step (skew A) b (D A) x = mass A b x - step (skew A) b (bias A) x := by
  unfold D
  rw [row_sub, row_const, one_mul]

theorem row_D_le (x : W) : step (skew A) b (D A) x ≤ 2 := by
  rw [row_D]
  have h := mass_T A b x
  rw [row_T] at h
  nlinarith only [h, sq_nonneg (mass A b x - 2)]

theorem row_h_ge (x : W) : -(1/2 : ℝ) ≤ step (skew A) b (bias A) x := by
  have h := mass_T A b x
  rw [row_T] at h
  nlinarith only [h, sq_nonneg (mass A b x - 1)]

theorem row_h_le (x : W) : step (skew A) b (bias A) x ≤ (1/2 : ℝ) := by
  have h := row_h_ge A (!b) x
  cases b <;> simp only [Bool.not_false, Bool.not_true, step_true, step_false_skew, bias_avg] at * <;>
    linarith only [h]

theorem row_hT (x : W) :
    step (skew A) b (fun y => -bias A y * T A y) x ≤ 8 / 27 := by
  have hp (y : W) : -bias A y * T A y ≤ (1/9:ℝ) - 1/3*bias A y := by
    unfold T
    nlinarith only [sq_nonneg (bias A y + 1/3)]
  have h := mass_T A b x
  rw [row_T] at h
  refine (step_order A b hp x).trans ?_
  rw [row_sub, row_const, row_mul]
  nlinarith only [h, sq_nonneg (mass A b x - 4/3)]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

variable {W : Type*} [Fintype W] [Nonempty W] (A : W → W → Prop) (b : Bool)

def resid (A : W → W → Prop) (g : W → ℝ) (a : ℝ) (y : W) : ℝ :=
  Real.exp (-a) * (D A y) * (T A y + (act (skew A) g y + a)/2)^2 -
  (T A y + act (skew A) g y)

omit [Nonempty W] in
theorem resid_zero_id (g : W → ℝ) (y : W) :
    resid A g 0 y =
    D A y * act (skew A) g y ^ 2 / 4 - bias A y ^ 2 * (T A y + act (skew A) g y) := by
  simp only [resid, neg_zero, Real.exp_zero, D, T]
  ring

omit [Nonempty W] in
theorem resid_zero_id' (g : W → ℝ) (y : W) :
    resid A g 0 y =
    act (skew A) g y ^ 2 / 2 + bias A y * act (skew A) g y -
      T A y * (bias A y + act (skew A) g y / 2) ^ 2 := by
  rw [resid_zero_id, D, T]
  ring

theorem resid_zero_majorant (g : W → ℝ) (y : W) :
    resid A g 0 y ≤
    (1/4:ℝ) * (act (skew A) g y ^ 2) +
    (dot g g / 4) * max 0 (1-T A y) + max 0 (Real.sqrt (dot g g)-T A y) := by
  have hg := act_point_sq_le A g y
  have hr : -Real.sqrt (dot g g) ≤ act (skew A) g y :=
    (abs_le.mp (Real.abs_le_sqrt hg)).1
  have hh : bias A y ^ 2 ≤ 1 := by
    have hn := T_nn A y
    have hp := D_nn A y
    unfold T at hn
    unfold D at hp
    nlinarith only [mul_nonneg hn hp]
  have h1 := le_max_left (0:ℝ) (Real.sqrt (dot g g)-T A y)
  have h2 := le_max_right (0:ℝ) (Real.sqrt (dot g g)-T A y)
  have h3 := le_max_right (0:ℝ) (1-T A y)
  have h4 := le_max_left (0:ℝ) (1-T A y)
  rw [resid_zero_id]
  have hl : -(T A y + act (skew A) g y) ≤ max 0 (Real.sqrt (dot g g)-T A y) := by
    linarith only [hr, h2]
  have ht : D A y ≤ 1 + max 0 (1-T A y) := by
    unfold D T at *
    linarith only [h3]
  have ha := mul_le_mul_of_nonneg_left hl (sq_nonneg (bias A y))
  have hb := mul_le_mul_of_nonneg_right hh h1
  have hc := mul_le_mul_of_nonneg_right ht (sq_nonneg (act (skew A) g y))
  have hd := mul_le_mul_of_nonneg_left hg h4
  linarith only [ha,hb,hc,hd]

theorem resid_zero_coarse (g : W → ℝ) (x : W) :
    step (skew A) b (resid A g 0) x ≤ (199/240:ℝ) * dot g g := by
  refine (step_order A b (resid_zero_majorant A g) x).trans ?_
  rw [row_add, row_add, row_mul, row_mul]
  have h0 := row_le A b (fun y => sq_nonneg (act (skew A) g y)) x
  rw [← dot_self] at h0
  have h1 := mul_le_mul_of_nonneg_left (hinge_row A b 1 x) (div_nonneg (dot_nn g) (by norm_num : (0:ℝ) ≤ 4))
  have h2 := hinge_row A b (Real.sqrt (dot g g)) x
  rw [Real.sq_sqrt (dot_nn g)] at h2
  linarith only [h0, h1, h2, act_L2 A g]

theorem avg_dot_sq (f : W → ℝ) : avg f ^ 2 ≤ dot f f := by
  have h := dot_cauchy f (fun _ => 1)
  rw [dot_one, dot_one] at h
  simp only [mul_one, spe_avg_const] at h
  exact h

theorem center_cauchy (f g : W → ℝ) :
    (dot f g - avg f * avg g)^2 ≤
      (dot f f - avg f ^ 2) * (dot g g - avg g ^ 2) := by
  have h := dot_cauchy (fun y => f y - avg f*1) (fun y => g y - avg g*1)
  simp only [dot_sub, dot_sub_right, dot_smul, dot_smul_right,
    dot_one, dot_comm (fun _ => (1:ℝ)), spe_avg_sub] at h
  simp only [mul_one, spe_avg_const] at h
  convert h using 1 <;> ring

theorem point_cov (g : W → ℝ) (x : W) :
    (act (skew A) g x - bias A x * avg g)^2 ≤
      (1 - bias A x ^ 2) * (dot g g - avg g ^ 2) := by
  have he : bias A x = avg (skew A x) := by simp only [bias, act, mul_one]
  rw [he]
  refine (center_cauchy (skew A x) g).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (avg_dot_sq _))
  exact sub_le_sub (by
    rw [dot_self, ← spe_avg_const (W := W) 1]
    apply spe_avg_mono
    intro y
    rcases skew_cases A x y with h|h|h <;> simp [h]) (le_refl _)

theorem cov_algebra {h R H μ : ℝ} (hR : R^2 ≤ H) (hc : (R+h*μ)^2 ≤ (1-h^2)*(H-μ^2)) (hT : 0 ≤ 1+h) :
    (1-h)*R^2/4 - h^2*(1+h+R) ≤ (1-h)*H/4 + h*μ := by
  rcases hT.eq_or_lt with he|hp
  · have hm : h = -1 := by linarith
    rw [hm] at hc ⊢
    have hu : R = μ := by nlinarith only [hc, sq_nonneg (R - μ)]
    subst R
    nlinarith only [hR]
  · apply (mul_le_mul_iff_right₀ (show 0 < 4*(1+h) by positivity)).mp
    linarith only [hc, sq_nonneg (h*R+μ+2*h*(1+h))]

theorem resid_zero_cov (g : W → ℝ) (x : W) :
    step (skew A) b (resid A g 0) x ≤
      (dot g g / 4) * step (skew A) b (D A) x + (-avg g) * step (skew A) b (bias A) x := by
  have hc (y : W) : resid A g 0 y ≤ (dot g g / 4) * D A y + (-avg g) * bias A y := by
    have h := point_cov A g y
    have h1 : (act (skew A) g y + bias A y * (-avg g))^2 ≤
        (1 - bias A y ^ 2)*(dot g g - (-avg g)^2) := by
      simpa only [mul_neg, ← sub_eq_add_neg, neg_sq] using h
    have h2 := cov_algebra (act_point_sq_le A g y) h1 (T_nn A y)
    rw [resid_zero_id, D, T]
    linarith only [h2]
  refine (step_order A b hc x).trans ?_
  rw [row_add, row_mul, row_mul]

theorem row_T_le (x : W) : step (skew A) b (T A) x ≤ 2 := by
  have h := row_le A b (T_nn A) x
  have ha : avg (T A) = 1 := by
    unfold T
    rw [spe_avg_add, spe_avg_const, bias_avg, add_zero]
  simpa only [ha, mul_one] using h

theorem dom_of_mean {g : W → ℝ} (h : dot g g ≤ 2*(-avg g)) (y : W) :
    0 ≤ T A y + act (skew A) g y := by
  have hp := act_point_sq_le A (fun z => 1 + g z) y
  rw [act_add, dot_add, dot_add_right, dot_add_right,
    dot_comm (fun _ => 1) g, dot_one, dot_one, spe_avg_const] at hp
  change 0 ≤ 1 + act (skew A) (fun _ => 1) y + act (skew A) g y
  nlinarith only [hp,h, sq_nonneg (1 + act (skew A) (fun _ => 1) y + act (skew A) g y)]

theorem resid_zero_of_mean {g : W → ℝ} (h : dot g g ≤ 2*(-avg g)) (x : W) :
    step (skew A) b (resid A g 0) x ≤ dot g g / 2 := by
  have hu (y : W) : resid A g 0 y ≤ (dot g g / 4) * D A y := by
    rw [resid_zero_id]
    linarith only [mul_nonneg (sq_nonneg (bias A y)) (dom_of_mean A h y),
      mul_le_mul_of_nonneg_left (act_point_sq_le A g y) (D_nn A y)]
  refine (step_order A b hu x).trans ?_
  rw [row_mul]
  linarith only [mul_le_mul_of_nonneg_left (row_D_le A b x) (dot_nn g)]

theorem resid_shift_of_mean {g : W → ℝ} (h : dot g g ≤ 2*(-avg g)) (x : W) :
    step (skew A) b (resid A g 0) x ≤
      avg (fun y => (act (skew A) g y + (1/5:ℝ) * bias A y)^2) := by
  have hp (y : W) : resid A g 0 y ≤ (1/2:ℝ)*(act (skew A) g y + (1/5:ℝ)*bias A y)^2 := by
    have hr : resid A g 0 y ≤ (act (skew A) g y)^2/2 := by
      rw [resid_zero_id]
      linarith only [mul_nonneg (sq_nonneg (bias A y)) (dom_of_mean A h y),
        mul_nonneg (T_nn A y) (sq_nonneg (act (skew A) g y)),
        show (T A y + D A y) * act (skew A) g y ^ 2 = 2 * act (skew A) g y ^ 2 by unfold T D; ring]
    have hv := resid_zero_id' A g y
    linarith only [hr,hv, sq_nonneg (bias A y),
      mul_nonneg (T_nn A y) (sq_nonneg (bias A y + act (skew A) g y / 2))]
  refine (step_order A b hp x).trans ?_
  rw [row_mul]
  linarith only [row_le A b (fun y => sq_nonneg (act (skew A) g y + (1/5:ℝ)*bias A y)) x]

theorem resid_zero_nonpos_avg {g : W → ℝ} (h : avg g ≤ 0) (x : W) :
    step (skew A) b (resid A g 0) x ≤ dot g g / 2 := by
  by_cases h1 : dot g g ≤ 2 * (-avg g)
  · exact resid_zero_of_mean A b h1 x
  have hr := resid_zero_cov A b g x
  by_cases ht : 0 ≤ step (skew A) b (bias A) x
  · have hm := row_T_le A b x
    rw [row_T] at hm
    rw [row_D] at hr
    linarith only [hr, mul_le_mul_of_nonneg_left hm (dot_nn g),
      mul_le_mul_of_nonneg_right (not_le.mp h1).le ht]
  · linarith only [hr, mul_le_mul_of_nonneg_left (row_D_le A b x) (dot_nn g),
      mul_nonneg_of_nonpos_of_nonpos h (not_le.mp ht).le]

theorem resid_zero_half (g : W → ℝ) (x : W) :
    step (skew A) b (resid A g 0) x ≤ dot g g / 2 + max 0 (avg g) / 2 := by
  rcases le_total (avg g) 0 with h|h
  · linarith only [resid_zero_nonpos_avg A b h x, le_max_left (0:ℝ) (avg g)]
  · linarith only [resid_zero_cov A b g x, le_max_right (0:ℝ) (avg g),
      mul_le_mul_of_nonneg_left (row_D_le A b x) (dot_nn g),
      mul_le_mul_of_nonneg_left (row_h_ge A b x) h]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

variable {W : Type*} [Fintype W] [Nonempty W] (A : W → W → Prop) (b : Bool)

theorem act_wgt_sq (x : W) :
    dot (act (skew A) (wgt A b x)) (act (skew A) (wgt A b x)) ≤ mass A b x ^ 2 := by
  have hn (z : W) : 0 ≤ wgt A b x z := (kernel_range A b x z).1
  rw [dot_self, ← spe_avg_const (W := W) (mass A b x ^ 2)]
  apply spe_avg_mono
  intro y
  have h0 : -mass A b x ≤ act (skew A) (wgt A b x) y := by
    unfold mass act
    rw [← spe_avg_neg]
    apply spe_avg_mono
    intro z
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (skew_abs_le A y z)).1 (hn z)]
  have h1 : act (skew A) (wgt A b x) y ≤ mass A b x := by
    apply spe_avg_mono
    intro z
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (skew_abs_le A y z)).2 (hn z)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)]

theorem row_center {g : W → ℝ} (hg : avg g = 0) (x : W) :
    (step (skew A) b (act (skew A) g) x)^2 ≤
    (mass A b x - step (skew A) b (bias A) x) *
    (mass A b x + step (skew A) b (bias A) x) * dot g g := by
  change dot (wgt A b x) (act (skew A) g) ^ 2 ≤
    (mass A b x - dot (wgt A b x) (bias A)) *
    (mass A b x + dot (wgt A b x) (bias A)) * dot g g
  have h := center_cauchy (act (skew A) (wgt A b x)) g
  rw [hg, mul_zero, sub_zero, dot_act_skew, neg_sq, avg_act_skew, neg_sq, zero_pow (by decide), sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (dot_nn g))
  linarith only [act_wgt_sq A b x]

theorem disc {t y d : ℝ} (hd : 0 ≤ d) (hy : t^2 ≤ 2*(t-y)) :
    d*(t+y)*(t-y) ≤ ((2+d)^2-2*(t+y))*(d+1-2*y) := by
  have hj : (t-1)^2 ≤ 1-2*y := by linarith only [hy]
  have hl : (2-t)^2 ≤ 4-2*(t+y) := by linarith only [hy]
  have hp : 0 ≤ 1-2*y := (sq_nonneg _).trans hj
  have he : 0 ≤ 2-(t+y) := by linarith only [sq_nonneg (2-t), hl]
  have hm : 0 ≤ t-y := by linarith only [sq_nonneg t, hy]
  have h1 := mul_le_mul hl hj (sq_nonneg _) ((sq_nonneg _).trans hl)
  have h2 := sq_nonneg (2*d-(2-t)*(t-1))
  have h3 := mul_nonneg hd (mul_nonneg he hm)
  have h4 := mul_le_mul_of_nonneg_left hj hd
  have h5 := mul_nonneg (sq_nonneg d) (add_nonneg hd hp)
  linarith only [h1,h2,h3,h4,h5]

theorem quad_cross {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a^2 ≤ x*y) :
    0 ≤ x + 2*a + y := by
  have hh : (2*a)^2 ≤ (x+y)^2 := by nlinarith only [ha, sq_nonneg (x-y)]
  have hl := (sq_le_sq.mp hh)
  rw [abs_of_nonneg (add_nonneg hx hy)] at hl
  linarith only [(abs_le.mp hl).1]

theorem centered_numeric {t y d N u : ℝ} (hd : 0 ≤ d) (hy : t^2 ≤ 2*(t-y))
    (hN : 0 ≤ N) (hu : u^2 ≤ (t+y)*(t-y)*N) :
    (2/(2+d))^2*N/4*(t+y) + d*y + (2/(2+d)-1)*u ≤ (N+d^2)/2 + d/2 := by
  let k := (2+d)^2 - 2*(t+y)
  have hk : 0 ≤ k := by
    unfold k
    nlinarith only [hy, hd, sq_nonneg d, sq_nonneg (2-t)]
  have hj : 0 ≤ d+1-2*y := by nlinarith only [hy, hd, sq_nonneg (t-1)]
  have hcross : (d*(2+d)*u)^2 ≤ (k*N)*((2+d)^2*d*(d+1-2*y)) := by
    have h0 := mul_le_mul_of_nonneg_left hu hd
    have h1 := mul_le_mul_of_nonneg_right (disc hd hy) hN
    have hv : d*u^2 ≤ k*N*(d+1-2*y) := by
      unfold k
      linarith only [h0,h1]
    linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hd (sq_nonneg (2+d)))]
  have h := quad_cross (mul_nonneg hk hN) (mul_nonneg (mul_nonneg (sq_nonneg _) hd) hj) hcross
  unfold k at h
  have h2 : 0 < 2+d := by linarith
  field_simp
  linarith only [h]

theorem centered_point {d r h : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ 1-h) :
    Real.exp (-d)*(1-h)*(1+h+(d*h+r+d)/2)^2-(1+h+(d*h+r)) ≤
    (1-h)*(1+h+(2/(2+d)*r)/2)^2 - (1+h+(2/(2+d)*r)) +
      (-d)*h + (2/(2+d)-1)*r := by
  have h2 : 0 < 2+d := by linarith
  have h0 : 1+h+(d*h+r+d)/2 = (1+d/2)*(1+h+(2/(2+d)*r)/2) := by
    field_simp
    ring
  have h1 : Real.exp (-d) * (1+d/2)^2 ≤ 1 := by
    have hb := Real.add_one_le_exp (d/2)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos d), mul_one]
    rw [show Real.exp d = Real.exp (d/2+d/2) by congr 1; ring]
    have he : Real.exp (d/2+d/2) = Real.exp (d/2)^2 := by rw [Real.exp_add, sq]
    rw [he]
    nlinarith only [hb,hd,Real.exp_pos (d/2)]
  rw [h0,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hh (sq_nonneg (1+h+(2/(2+d)*r)/2)))]

omit [Nonempty W] in
theorem scale_sq (a : ℝ) (f : W → ℝ) :
    dot (fun y => a * f y) (fun y => a * f y) = a^2 * dot f f := by
  rw [dot_smul,dot_smul_right]
  ring

theorem mean_square {d : ℝ} {g : W → ℝ} (ha : avg g = d) :
    dot g g = dot (fun y => g y - d) (fun y => g y - d) + d^2 := by
  rw [dot_sub, dot_sub_right,dot_sub_right]
  simp only [dot, spe_avg_mul, spe_avg_smul, spe_avg_const, ha]
  ring

theorem resid_mean {d : ℝ} {g : W → ℝ} (hg : avg g = d) (hd : 0 ≤ d) (x : W) :
    step (skew A) b (resid A g d) x ≤ dot g g / 2 + d / 2 := by
  let c := 2/(2+d)
  let f := fun y => g y - d
  let r := fun y => c * f y
  have he : avg f = 0 := by unfold f; rw [spe_avg_sub, spe_avg_const, hg, sub_self]
  have hz : avg r = 0 := by unfold r; rw [spe_avg_smul, he, mul_zero]
  have hg' (y : W) : act (skew A) g y = d * bias A y + act (skew A) f y := by
    have ha : g = fun z => d * 1 + f z := by funext z; unfold f; ring
    rw [ha,act_add,act_smul]
    rfl
  have hp (y : W) : resid A g d y ≤ resid A r 0 y + (-d)*bias A y +
      (c-1)*act (skew A) f y := by
    simp only [resid,neg_zero,Real.exp_zero,one_mul,add_zero,r,act_smul,hg']
    exact centered_point hd (D_nn A y)
  refine (step_order A b hp x).trans ?_
  rw [row_add,row_add,row_mul,row_mul]
  have h0 := resid_zero_cov A b r x
  rw [hz,neg_zero,zero_mul,add_zero,row_D] at h0
  have hs : dot r r = c^2 * dot f f := scale_sq c f
  rw [hs] at h0
  have hmass := mass_T A b x
  rw [row_T] at hmass
  have hcent := row_center A b he x
  have hbound := centered_numeric (t := mass A b x) (y := -step (skew A) b (bias A) x)
      (u := step (skew A) b (act (skew A) f) x) hd (by linarith only [hmass]) (dot_nn f)
      (by linarith only [hcent])
  have hh : dot g g = dot f f + d^2 := mean_square hg
  rw [hh]
  unfold c at *
  linarith only [hbound,h0]

theorem shift_sq {j X : ℝ} (hj : 0 ≤ j) :
    Real.exp (-j) * (X+j/2)^2 ≤ X^2+j/4 := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have h0 : 0 ≤ X^2+j/4 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp j) h0)
  linarith only [mul_nonneg hj (sq_nonneg (X-1/2))]

theorem resid_add {a j : ℝ} (g : W → ℝ) (ha : 0 ≤ a) (hj : 0 ≤ j) (x : W) :
    step (skew A) b (resid A g (a+j)) x ≤ step (skew A) b (resid A g a) x + j/2 := by
  have hp (y : W) : resid A g (a+j) y ≤ resid A g a y + (j/4)*D A y := by
    let R := act (skew A) g y
    let X := T A y + (R+a)/2
    have hu : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hv := mul_le_mul_of_nonneg_left (shift_sq (X := X) hj)
      (mul_nonneg (Real.exp_pos (-a)).le (D_nn A y))
    have hw := mul_le_mul_of_nonneg_right hu (mul_nonneg hj (D_nn A y))
    unfold resid
    rw [neg_add, Real.exp_add, show T A y + (act (skew A) g y + (a+j))/2 = X + j/2 by
      unfold X R; ring]
    change _ ≤ Real.exp (-a) * D A y * X^2 - _ + _
    linarith only [hv,hw]
  have h := step_order A b hp x
  rw [row_add,row_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left (row_D_le A b x) hj]

theorem resid_half {a : ℝ} {g : W → ℝ} (ha : 0 ≤ a) (hg : avg g ≤ a) (x : W) :
    step (skew A) b (resid A g a) x ≤ dot g g/2 + a/2 := by
  rcases le_total (avg g) 0 with h0|h0
  · have h := resid_add A b g le_rfl ha x
    rw [zero_add] at h
    linarith only [h,resid_zero_nonpos_avg A b h0 x]
  · have h := resid_add A b g h0 (sub_nonneg.mpr hg) x
    rw [add_sub_cancel] at h
    linarith only [h,resid_mean A b rfl h0 x]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

structure ExData (a u G : ℝ) : Prop where
  a0 : 0 ≤ a
  u0 : 0 ≤ u
  u1 : u ≤ 1
  u2 : (1+a+a^2/2)*u ≤ 1
  gu : G = 1 - (1+a)*u
  lo : (1-u)^2 ≤ 2*G
  hi : 2*G ≤ a*(1-u)

theorem exp0_bound (x : ℝ) : (1+x)*Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x), one_mul,add_comm]
  exact Real.add_one_le_exp _

theorem exp0_lower {a : ℝ} (ha : 0 ≤ a) :
    (1-Real.exp (-a))^2 ≤ 2*(1-(1+a)*Real.exp (-a)) := by
  let f : ℝ → ℝ := fun x => 2*(1-(1+x)*Real.exp (-x))-(1-Real.exp (-x))^2
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply BernsteinCert.monotoneOn_Ici_of_hasDerivAt_nonneg
      (f' := fun t => 2*Real.exp (-t)*(t+Real.exp (-t)-1))
    · intro t _
      have hc := hasDerivAt_const t (1:ℝ)
      have h1 : HasDerivAt (fun z : ℝ => 1+z) 1 t := by
        simpa using hc.fun_add (hasDerivAt_id t)
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).fun_neg.exp
      convert ((hc.fun_sub (h1.fun_mul he)).const_mul (2:ℝ)).fun_sub
        ((hc.fun_sub he).pow 2) using 1
      ring
    · intro t _
      exact mul_nonneg (by positivity) (by linarith only [Real.add_one_le_exp (-t)])
  have hx := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  simp only [f, neg_zero, Real.exp_zero] at hx
  linarith only [hx]

theorem exp0_upper {a : ℝ} (ha : 0 ≤ a) :
    2*(1-(1+a)*Real.exp (-a)) ≤ a*(1-Real.exp (-a)) := by
  let f : ℝ → ℝ := fun x => x*(1-Real.exp (-x))-2*(1-(1+x)*Real.exp (-x))
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply BernsteinCert.monotoneOn_Ici_of_hasDerivAt_nonneg
      (f' := fun t => 1-(1+t)*Real.exp (-t))
    · intro t _
      have hc := hasDerivAt_const t (1:ℝ)
      have h1 : HasDerivAt (fun z : ℝ => 1+z) 1 t := by
        simpa using hc.fun_add (hasDerivAt_id t)
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).fun_neg.exp
      convert ((hasDerivAt_id' t).fun_mul (hc.fun_sub he)).fun_sub
        ((hc.fun_sub (h1.fun_mul he)).const_mul (2:ℝ)) using 1
      ring
    · intro t _
      exact sub_nonneg.mpr (exp0_bound t)
  have hx := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  simp only [f,neg_zero, Real.exp_zero] at hx
  linarith only [hx]

theorem exp_data {a : ℝ} (ha : 0 ≤ a) :
    ExData a (Real.exp (-a)) (1-(1+a)*Real.exp (-a)) := by
  refine ⟨ha,(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha),
    ?_,rfl,exp0_lower ha,exp0_upper ha⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos a), one_mul]
  exact BernsteinCert.exp_ge_D2 ha

variable {a u G : ℝ}

theorem ExData.nonneg (h : ExData a u G) : 0 ≤ G := by
  linarith only [h.lo, sq_nonneg (1-u)]

theorem ExData.top (h : ExData a u G) : G ≤ 1-u := by
  linarith only [h.gu, mul_nonneg h.a0 h.u0]

theorem ExData.third (h : ExData a u G) (hu : u = Real.exp (-a)) : 3 * G ≤ a := by
  let f : ℝ → ℝ := fun x => 3 * (1+x) - (3-x)*Real.exp x
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply BernsteinCert.monotoneOn_Ici_of_hasDerivAt_nonneg
      (f' := fun t => 3-(2-t)*Real.exp t)
    · intro t _
      have h1 : HasDerivAt (fun z : ℝ => 1+z) 1 t := by
        simpa using (hasDerivAt_const t (1:ℝ)).fun_add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun z : ℝ => 3-z) (-1) t := by
        simpa using (hasDerivAt_const t (3:ℝ)).fun_sub (hasDerivAt_id t)
      convert (h1.const_mul (3:ℝ)).fun_sub (h2.fun_mul (Real.hasDerivAt_exp t)) using 1
      ring
    · intro t _
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1-t)) (Real.exp_pos t).le
      rw [← Real.exp_add,sub_add_cancel] at h1
      linarith only [h1,Real.exp_one_lt_d9]
  have hx := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.a0) h.a0
  simp only [f,Real.exp_zero] at hx
  rw [h.gu,hu,Real.exp_neg]
  field_simp
  linarith only [hx]

theorem ExData.low_cost (h : ExData a u G) :
    1/3 + u*(8/27-1/3+a/6) + 7/19 * max 0 (199*u/240+49/240-26/33) ≤ 13/33 := by
  rcases le_total (199*u/240+49/240-26/33) 0 with hl|hr
  · rw [max_eq_left hl]
    have hp : 8/27-1/3+a/6 ≤ (13/33-1/3)*(1+a+a^2/2) := by
      nlinarith only [sq_nonneg (a-7/4)]
    linarith only [h.u2,mul_le_mul_of_nonneg_left hp h.u0]
  · rw [max_eq_right hr]
    linarith only [h.u2,h.u1,mul_nonneg (sq_nonneg a) h.u0]

theorem ExData.high_cost {k : ℝ} (h : ExData a u G)
    (hk : k * (6/5-u) = 49/120) (h0 : 0 ≤ k) :
    49/240 + u*(8/27-49/240+(1/2-49/240)*a) + a*max 0 (k-1) ≤ 13/33 := by
  have ha := h.a0
  rcases le_total (k-1) 0 with hl|hr
  · rw [max_eq_left hl]
    have hp : 8/27-49/240+(1/2-49/240)*a ≤ (13/33-49/240)*(1+a+a^2/2) := by
      linarith only [sq_nonneg ((13/33-49/240)*a-(1/2-13/33))]
    linarith only [h.u2, mul_le_mul_of_nonneg_left hp h.u0]
  · rw [max_eq_right hr]
    have hu : (1+a)*u ≤ 1 := by
      linarith only [h.u2, mul_nonneg (sq_nonneg a) h.u0]
    have h1 : k*(1/5+6/5*a) ≤ 49/120*(1+a) := by
      linarith only [congrArg (fun x => x*(1+a)) hk, mul_le_mul_of_nonneg_left hu h0]
    have h2 : 0 ≤ (8/27-49/240+(1/2-49/240)*a)*(1/5+6/5*a) := by
      apply mul_nonneg <;> linarith only [ha]
    have h3 : 0 ≤ 29/1485-(89/792)*a+(301/660)*a^2+19/24*a^3 := by
      have hn : 0 ≤ a^3 := pow_nonneg ha 3
      linarith only [hn, sq_nonneg ((301/330)*a-89/792)]
    apply (mul_le_mul_iff_left₀ (show 0 < (1+a)*(1/5+6/5*a) by positivity)).mp
    linarith only [h3, mul_le_mul_of_nonneg_right hu h2,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ a*(1+a) by positivity)]

theorem ExData.tails (h : ExData a u G) (hu : u = Real.exp (-a))
    {t p : ℝ} (hp : 0 ≤ p) (ht : 2*t-p ≤ 2) :
    G^2*t + (G*a*u + a^2*u^2/2-G)*p ≤ a*G/3 := by
  have h0 : G*a*u + a^2*u^2/2-G ≤ -G^2/2 := by
    have e : G+a*u=1-u := by linarith only [h.gu]
    linarith only [congrArg (fun x : ℝ => x^2) e, h.lo]
  linarith only [mul_le_mul_of_nonneg_right (h.third hu) h.nonneg,
    mul_le_mul_of_nonneg_right h0 hp, mul_le_mul_of_nonneg_left ht (sq_nonneg G)]

theorem ExData.tails_scaled {k : ℝ} (h : ExData a u G) {t p : ℝ} (hP : 0 ≤ p)
    (hP' : p ≤ 2) (hD : 2*t-p ≤ 2)
    (hk : k * (6/5-u) = 49/120) (h0 : 0 ≤ k) :
    k*G^2*t + (k*(G*a*u+a^2*u^2/2)-G)*p ≤ 49/240*a*G+a^2*max 0 (k-1) := by
  have hq : k*(1-u) ≤ 49/120 := by linarith only [hk,h0]
  have hg : k*G^2 ≤ 49/240*a*G := by
    linarith only [mul_le_mul_of_nonneg_left h.hi (mul_nonneg h0 h.nonneg),
      mul_le_mul_of_nonneg_left hq (mul_nonneg h.a0 h.nonneg)]
  have hu : (1-u)^2 ≤ a^2 := by
    have hl := h.nonneg
    have hv : 1-u ≤ a := by
      linarith only [h.hi, h.gu, mul_le_mul_of_nonneg_left h.u1 h.a0]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.u1) hv 2
  have h1 : k*(1-u)^2-2*G ≤ a^2*max 0 (k-1) := by
    have hm := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (k-1)) (sq_nonneg (1-u))
    linarith only [hm,h.lo,mul_le_mul_of_nonneg_right hu (le_max_left (0:ℝ) (k-1))]
  have he : (G+a*u)^2=(1-u)^2 := by
    rw [show G+a*u=1-u by linarith only [h.gu]]
  linarith only [hg, mul_le_mul_of_nonneg_left hD (mul_nonneg h0 (sq_nonneg G)),
    mul_le_mul_of_nonneg_right h1 hP,congrArg (fun v => k*v*p) he,
    mul_le_mul_of_nonneg_left hP' (mul_nonneg (sq_nonneg a) (le_max_left (0:ℝ) (k-1)))]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

theorem quadratic_bilinear {u a G t r k : ℝ}
    (hk : 0 < k) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    -(G+a*u*t/2)*r ≤ (1/(4*k))*r^2 + k*G^2 + k*(G*a*u+a^2*u^2/2)*t := by
  have hy : -(G+a*u*t/2)*r ≤ (1/(4*k))*r^2 + k*(G+a*u*t/2)^2 := by
    field_simp
    linarith only [sq_nonneg (r+2*k*(G+a*u*t/2))]
  have hm := mul_nonneg (mul_nonneg hk.le (sq_nonneg (a*u))) (mul_nonneg ht (sub_nonneg.mpr ht'))
  linarith only [hy,hm]

theorem shift_algebra {h R u a G k : ℝ}
    (hk : 0 < k) (ht : 0 ≤ 1+h) (ht' : 1+h ≤ 2) (hg : G = 1-(1+a)*u) :
    u*(1-h)*(1+h+(R+a)/2)^2-(1+h+R) ≤
      u*((1-h)*(1+h+(R+0)/2)^2-(1+h+R)) +
      (a*u)*(-h*(1+h)) + (a^2*u/4)*(1-h) + (1/(4*k))*R^2 + k*G^2 +
      (k*(G*a*u+a^2*u^2/2)-G)*(1+h) := by
  subst G
  linarith only [quadratic_bilinear (u := u) (a := a) (G := 1-(1+a)*u) (r := R) hk ht ht']

variable {W : Type*} [Fintype W] [Nonempty W] (A : W → W → Prop) (b : Bool)

theorem resid_shift {a u G k : ℝ} (g : W → ℝ) (x : W) (ha : 0 ≤ a)
    (hu : u = Real.exp (-a)) (hg : G = 1-(1+a)*u) (hk : 0 < k) (c : ℝ)
    (hc : k * c = 49/240) :
    step (skew A) b (resid A g a) x ≤
      u*step (skew A) b (resid A g 0) x + c*dot g g + a*u*(8/27+a/2) +
      (k*G^2*mass A b x + (k*(G*a*u+a^2*u^2/2)-G)*step (skew A) b (T A) x) := by
  have hn : 0 ≤ u := hu.symm ▸ (Real.exp_pos _).le
  have hp (y : W) : resid A g a y ≤
      u*resid A g 0 y + (a*u)*(-bias A y*T A y) +
      (a^2*u/4)*D A y + (1/(4*k))*act (skew A) g y^2 + k*G^2 +
      (k*(G*a*u+a^2*u^2/2)-G)*T A y := by
    simp only [resid,neg_zero, Real.exp_zero, one_mul, ← hu]
    exact shift_algebra hk (T_nn A y) (T_le A y) hg
  have h0 := step_order A b hp x
  rw [row_add,row_add,row_add,row_add,row_add,row_mul,row_mul,row_mul,
    row_mul,row_const,row_mul] at h0
  have h1 := mul_le_mul_of_nonneg_left (row_hT A b x) (mul_nonneg ha hn)
  have h2 := mul_le_mul_of_nonneg_left (row_D_le A b x)
    (show 0 ≤ a^2*u/4 by positivity)
  have h3 := row_le A b (fun y => sq_nonneg (act (skew A) g y)) x
  rw [← dot_self] at h3
  have h4 : 1/(4*k) * step (skew A) b (fun y => act (skew A) g y^2) x ≤ c*dot g g := by
    field_simp
    linarith only [h3,act_L2 A g,congrArg (fun r => r * dot g g) hc]
  linarith only [h0,h1,h2,h4]

theorem resid_low {a : ℝ} {g : W → ℝ} (ha : 0 ≤ a) (hg : avg g ≤ a) (x : W) :
    step (skew A) b (resid A g a) x ≤ 26/33 * dot g g + 13/33 * a := by
  by_cases hl : 7/19*a ≤ dot g g
  · linarith only [hl,resid_half A b ha hg x]
  let u := Real.exp (-a)
  let G := 1-(1+a)*u
  have he : ExData a u G := exp_data ha
  have h0 := resid_shift (u := u) (G := G) (k := 1) A b g x ha rfl rfl
    (by norm_num) (49/240) (by ring)
  have h1 := mul_le_mul_of_nonneg_left (resid_zero_coarse A b g x) he.u0
  have h2 := he.tails rfl (step_positive A b (T_nn A) x)
    (t := mass A b x) (by linarith only [row_D_le A b x,row_D A b x,row_T A b x])
  have h3 := mul_le_mul_of_nonneg_left he.low_cost ha
  have h4 := mul_le_mul_of_nonneg_right (not_le.mp hl).le
    (le_max_left (0:ℝ) (199*u/240+49/240-26/33))
  have h5 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (199*u/240+49/240-26/33)) (dot_nn g)
  linarith only [h0,h1,h2,h3,h4,h5,congrArg (fun r => r*a) he.gu]

theorem resid_high {a : ℝ} (g : W → ℝ) (ha : 0 ≤ a) (x : W) :
    step (skew A) b (resid A g a) x ≤ 3/5 * dot g g + 13/33 * a + max 0 (avg g)/2 := by
  let u := Real.exp (-a)
  let G := 1-(1+a)*u
  let k := (49/120)/(6/5-u)
  have he : ExData a u G := exp_data ha
  have hd : 0 < 6/5-u := by linarith only [he.u1]
  have hk : k*(6/5-u)=49/120 := div_mul_cancel₀ _ hd.ne'
  have hkp : 0 < k := by unfold k; positivity
  have h0 := resid_shift (u := u) (G := G) A b g x ha rfl rfl hkp
    (3/5-u/2) (by linarith only [hk])
  have h1 := mul_le_mul_of_nonneg_left (resid_zero_half A b g x) he.u0
  have h2 := he.tails_scaled (step_positive A b (T_nn A) x) (row_T_le A b x)
    (t := mass A b x) (by linarith only [row_D_le A b x,row_D A b x,row_T A b x])
    hk hkp.le
  have h3 := mul_le_mul_of_nonneg_left (he.high_cost hk hkp.le) ha
  have h4 := mul_le_mul_of_nonneg_right he.u1 (le_max_left (0:ℝ) (avg g))
  linarith only [h0,h1,h2,h3,h4,congrArg (fun r => r*a) he.gu]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

variable {n : ℕ} {s t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {i j k : Fin n}

structure Unary (s t : Fin n → Bool) (c : Fin n → Chart) (v : Entry) (i : Fin n) : Prop where
  sole : Finset.univ = ({i} : Finset (Fin n))
  si : s i = true
  ti : t i = true
  row : v.a = Chart.row c s
  col : v.b = Chart.col c t

structure Mirror (s t : Fin n → Bool) (c : Fin n → Chart) (v : Entry) (i j k : Fin n) : Prop where
  tri : Cubic.Triple i j k
  si : s i = true
  sj : s j = true
  sk : s k = false
  ti : t i = false
  tj : t j = true
  row : v.a = Chart.row c s
  col : v.b = Chart.col c t
  oneA : (c j).entry.a = fun _ => 1
  oneB : (c j).entry.b = fun _ => 0
  tipA : (c k).entry.a = fun _ => 0
  tipB : (c k).entry.b = fun _ => 0

theorem Unary.row_eq (h : Unary s t c v i) : v.a = fun z => 1-z*(c i).entry.b z := by
  funext z
  simp only [h.row, Chart.row, h.sole, Finset.sum_singleton, h.si, bandSign, ↓reduceIte, one_mul]

theorem Unary.col_eq (h : Unary s t c v i) : v.b = (c i).entry.a := by
  funext z
  simp only [h.col,Chart.col,h.sole,Finset.sum_singleton,h.ti,bandSign,↓reduceIte,one_mul]

theorem Mirror.row_eq (h : Mirror s t c v i j k) : v.a = fun z => 1-z*(c i).entry.b z := by
  funext z
  rw [h.row,Chart.row,h.tri.sum]
  simp [h.si,h.sj,h.sk,h.oneB,h.tipB,bandSign]

theorem Mirror.col_eq (h : Mirror s t c v i j k) : v.b = fun z => 1-(c i).entry.a z := by
  funext z
  rw [h.col,Chart.col,h.tri.sum]
  simp [h.ti,h.tj,h.oneA,h.tipA,bandSign]
  ring

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)} {m l : ℝ}

theorem Unary.major (h : Unary s t c v i) (hi : Duo sp (c i) m l) (x : W) :
    msg (skew A) (Chart.node n s t c v).signed x ≤
      Real.exp m * (1 + sp.pair v.a v.b x - l) ∧
    |sp.pair v.a v.b x| ≤ 1-l := by
  have he : sp.pair v.a v.b x = (c i).outFun sp (s i) (t i) x := by
    rw [h.row,h.col,← Chart.outFun_sum,h.sole,Finset.sum_singleton]
  rw [Chart.input_prod,h.sole,Finset.prod_singleton,he]
  exact (hi.out (s i) (t i) x).2

theorem Mirror.lines (h : Mirror s t c v i j k) (sp : SpeSplit A (bias A)) (x : W) :
    (c j).outFun sp (s j) (t j) x = bias A x + act (skew A) (bias A) x ∧
    (c k).outFun sp (s k) (t k) x = -bias A x ∧
    (c i).outFun sp (s i) (t i) x + (c j).outFun sp (s j) (t j) x +
      (c k).outFun sp (s k) (t k) x = sp.pair v.a v.b x := by
  refine ⟨?_,?_,?_⟩
  · unfold Chart.outFun Entry.first Entry.second
    simp [h.oneB,h.oneA,h.sj,h.tj,bandSign,
      SpeSplit.pair,sp.mix_one]
  · unfold Chart.outFun Entry.first Entry.second
    simp [h.tipB,h.tipA,h.sk,bandSign,
      SpeSplit.pair,sp.mix_zero,sp.mix_const,act,avg]
  · rw [h.row,h.col,← Chart.outFun_sum,h.tri.sum]

theorem Mirror.major (h : Mirror s t c v i j k) (hi : Duo sp (c i) m l)
    (hj : Duo sp (c j) 0 0) (hk : Duo sp (c k) 0 0) (x : W) :
    let X := (c i).outFun sp (s i) (t i) x
    let Y := (c j).outFun sp (s j) (t j) x
    msg (skew A) (Chart.node n s t c v).signed x ≤
      Real.exp m * (1 + X - l) * (1 + Y) * D A x ∧
    |X| ≤ 1-l ∧ |Y| ≤ 1 := by
  intro X Y
  obtain ⟨ai,bi,ci⟩ := hi.out (s i) (t i) x
  obtain ⟨aj,bj,cj⟩ := hj.out (s j) (t j) x
  obtain ⟨ak,bk,ck⟩ := hk.out (s k) (t k) x
  rw [Chart.input_prod,h.tri.prod]
  simp only [Real.exp_zero,one_mul,sub_zero] at bj cj bk
  rw [(h.lines sp x).2.1,← sub_eq_add_neg] at bk
  exact ⟨Cubic.three_prod ai aj ak bi bj bk, ci, cj⟩

theorem spectral_T (sp : SpeSplit A (bias A)) {u : Entry} (ha : v.a = fun z => 1-z*u.b z)
    (x : W) :
    T A x + act (skew A) (sp.pair v.b u.b) x = 1 + sp.pair v.a v.b x := by
  rw [ha,← sp.response_pair_true]
  simp only [response,↓reduceIte,T]
  ring

theorem Mirror.rhs [Nonempty W] (h : Mirror s t c v i j k) (hi : Duo sp (c i) m l)
    (hj : Duo sp (c j) 0 0) (hk : Duo sp (c k) 0 0) (x : W) :
    let R := act (skew A) (sp.pair v.b (c i).entry.b) x
    msg (skew A) (Chart.node n s t c v).signed x ≤
      Real.exp m * D A x * (T A x + (R-l)/2)^2 ∧
    |T A x + R/2 - 1| ≤ 1-l/2 := by
  intro R
  obtain ⟨hb,hx,hy⟩ := h.major hi hj hk x
  obtain ⟨_,hd,hl⟩ := h.lines sp x
  have he : (c i).outFun sp (s i) (t i) x + (c j).outFun sp (s j) (t j) x =
      2*bias A x+R := by
    have ht := spectral_T (v := v) (u := (c i).entry) sp h.row_eq x
    unfold R
    unfold T at ht
    linarith only [ht,hd,hl]
  constructor
  · refine hb.trans ?_
    have sq : (1+(c i).outFun sp (s i) (t i) x-l) * (1+(c j).outFun sp (s j) (t j) x) ≤
        (T A x+(R-l)/2)^2 := by
      have he1 : T A x+(R-l)/2 =
          ((1+(c i).outFun sp (s i) (t i) x-l)+(1+(c j).outFun sp (s j) (t j) x))/2 := by
        unfold T
        linarith only [he]
      rw [he1]
      linarith only [sq_nonneg ((1+(c i).outFun sp (s i) (t i) x-l)-(1+(c j).outFun sp (s j) (t j) x))]
    linarith only [mul_le_mul_of_nonneg_left sq (mul_nonneg (Real.exp_pos m).le (D_nn A x))]
  · unfold T
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
    exact abs_le.mpr ⟨by linarith only [he,hx₁,hy₁],by linarith only [he,hx₂,hy₂]⟩

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {n : ℕ} {s t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {i : Fin n}

theorem linear_bound {f L : W → ℝ} {m : ℝ} (h : ∀ x, f x ≤ Real.exp m*(1+L x)) :
    Bound A f m L (-avg L) := by
  intro b x
  refine (step_order A b h x).trans ?_
  rw [row_mul,response_linear,sub_neg_eq_add]

theorem Unary.direct_bound (h : Unary s t c v i) (hi : Duo sp (c i) 0 0) :
    Bound A (msg (skew A) (Chart.node n s t c v).signed) 0
      (sp.pair v.a v.b) (sp.moment v.b) := by
  have h0 := linear_bound (A := A) (L := sp.pair v.a v.b) (m := 0)
    (fun x => (h.major hi x).1.trans_eq (by rw [sub_zero]))
  rwa [sp.avg_pair,neg_neg] at h0

theorem Unary.direct (h : Unary s t c v i) (hi : Duo sp (c i) 0 0) :
    Duo sp (Chart.node n s t c v) 0 (sp.moment v.b) :=
  ⟨h.direct_bound hi, by simpa only [Chart.entry,sp.opposite_moment] using h.direct_bound hi.swap⟩

omit [Nonempty W] in
theorem Unary.ones (h : Unary s t c v i) (ha : (c i).entry.a = fun _ => 1)
    (hb : (c i).entry.b = fun _ => 0) : v.a = (fun _ => 1) ∧ v.b = (fun _ => 1) := by
  rw [h.row_eq,h.col_eq,hb,ha]
  simp

theorem Unary.leaf (h : Unary s t c v i) (ha : (c i).entry.a = fun _ => 1)
    (hb : (c i).entry.b = fun _ => 0) {cap χ ω : ℝ}
    (hact : (c i).act = 0) (hi : Offers sp (c i) cap deadMenu) :
    Offers sp (Chart.node n s t c v)
      (cap + sp.moment ((Chart.node n s t c v).charge χ ω)) (highLeaf sp.moment) := by
  obtain ⟨h1,h2⟩ := h.ones ha hb
  obtain ⟨hd,hc⟩ := hi.dead
  have he := h.direct hd
  rw [h2] at he
  refine Offers.of_live he (by rw [Chart.entry,h2]) ?_
  apply le_add_of_nonneg_of_le hc
  apply Fund.moment_mono_pos
  intro z hz hu
  have hact' : (Chart.node n s t c v).act ≤ 1 := by unfold Chart.act; split <;> norm_num
  have hC := mul_le_mul_of_nonneg_left hact' (le_trans (by norm_num : (0:ℝ) ≤ 211/1000) (Fund.C_lower hz.le))
  have hx : v.x z = 1 := by simp [Entry.x,Jet.line,Jet.slope,h2]
  have hv : v.e z = 0 := by rw [Entry.e,h2,hx,sub_self]
  have hf : v.F z = 0 := by simp [Entry.F,Jet.line,Jet.slope,h1]
  have hg : (c i).entry.G z = 0 := by
    simp [Entry.G, Fund.G, Entry.e, Entry.x, Jet.line, Jet.slope,hb]
  rw [Chart.charge,h.sole,Finset.sum_singleton,Finset.sum_singleton,hact,hg,hv,hf,
    Entry.M,h2,hx,hv,leafCap,← Fund.M_leaf]
  linarith only [hC]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.GlobalTree

open Chart Finset OrientSign

universe u v

theorem active_unary {r : Frame 1} {d : Fin 1 → Bool} {g ω : ℝ}
    {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {cap : Fin 1 → ℝ}
    (hr : r.Legal) (hs : Seal r.stage d g ω)
    (ha : r.stage.shape.Active) (hl : (Shape.live (nodes r.x)).card = 0)
    (hk : ∀ i, Serves request sp (r.kids i) (r.ω i) (cap i)) :
    Serves request sp (r.tree d g) ω
      ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω)) := by
  have hpr : (Shape.node 1 (nodes r.x)).Pruned := hr.pruned
  obtain ⟨_,_,j,hj,_⟩ := hpr.active_leaf ha hl
  have hj0 : j = 0 := Subsingleton.elim _ _
  subst j
  have hO : (r.kids 0).shape = Shape.tip.single := hj
  have hni : ¬(r.kids 0).shape.Active := by rw [hO]; exact Shape.single_tip_not_active
  have hi := (hk 0).dead hni
  obtain ⟨ha0,hb0⟩ := one_data (p := r.kids 0) (hr.seed.tree (0 : Fin 1)) hO
  have had : (r.kids 0).act = 0 := ite_eq_right hni
  have hlive : LiveLeaf (r.tree d g) := by
    refine ⟨ha,?_⟩
    change ∀ i : Fin 1, ¬(r.kids i).shape.Active
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hni
  have hv : (r.tree d g).ValidTree := hr.seed.close_valid hs.inside
  have h1 : (r.tree d g).entry.a 0 = 1 := hs.inside.1.trans (ite_eq_left odd_one)
  have hD : d 0 = true := by
    have hh := hs.count
    change (∑ i : Fin 1, bandSign (d i)) = grandBit (Fintype.card (Fin 1)) at hh
    rw [Fin.sum_univ_one,Fintype.card_fin,grandBit,ite_eq_left odd_one] at hh
    cases hd : d 0 <;> norm_num [bandSign,hd] at hh
    rfl
  have ht : r.t 0 = true := by
    have hh := congrFun (live_data hv hr.pruned hlive).2 0
    change Chart.col r.kids r.t 0 = 1 at hh
    rw [Chart.col,Fin.sum_univ_one,ha0] at hh
    cases h0 : r.t 0 <;> norm_num [bandSign,h0] at hh
    rfl
  have hu : Reflect.Unary d r.t r.kids (r.tree d g).entry 0 :=
    ⟨by ext i; simp [Subsingleton.elim i (0 : Fin 1)],hD,ht,rfl,rfl⟩
  apply Serves.of_high_leaf hv hr.pruned h1 hlive
  rw [Fin.sum_univ_one]
  exact hu.leaf ha0 hb0 had hi

def Close {n : ℕ} (r : Frame n) (d : Fin n → Bool) (g ω : ℝ) : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
      (sp : SpeSplit A (bias A)) (cap : Fin n → ℝ),
    (∀ i, Serves request sp (r.kids i) (r.ω i) (cap i)) →
    Serves request sp (r.tree d g) ω
      ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω))

def ReflectCase : Prop :=
  ∀ {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ},
    r.Legal → Fits plan r → Seal r.stage d g ω → plan.permit r.stage d ω →
    r.stage.shape.Active → (n = 1 ∨ n = 3) → (Shape.live (nodes r.x)).card = 1 →
    Close.{v} r d g ω

def LowCase : Prop :=
  ∀ {r : Frame 3} {d : Fin 3 → Bool} {g ω : ℝ},
    r.Legal → Fits plan r → Seal r.stage d g ω → plan.permit r.stage d ω →
    r.stage.shape.Active → 2 ≤ (Shape.live (nodes r.x)).card → r.stage.b 0 = 0 →
    Close.{v} r d g ω

def WideCase : Prop :=
  ∀ {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ},
    r.Legal → Fits plan r → Seal r.stage d g ω → plan.permit r.stage d ω →
    r.stage.shape.Active → Odd n → 5 ≤ n →
    Close.{v} r d g ω

theorem prices (hR : ReflectCase.{v}) (hL : LowCase.{v}) (hW : WideCase.{v}) :
    Prices.{v} plan := by
  intro n r hr hf d g ω hs hp W _ _ A sp cap hk
  change ∀ i, Serves request sp (r.kids i) (r.ω i) (cap i) at hk
  by_cases ha : r.stage.shape.Active
  · rcases Nat.even_or_odd n with he|ho
    · exact EvenRow.frame_serves hr hf hs hp he ha hk
    by_cases hn : 5 ≤ n
    · exact hW hr hf hs hp ha ho hn sp cap hk
    have hm : n = 1 ∨ n = 3 := by
      rw [Nat.odd_iff] at ho
      omega
    have hb : n ≤ (Shape.live (nodes r.x)).card + 2 :=
      Shape.Pruned.bound (c := nodes r.x) hr.pruned
    have hu := Shape.live_le (nodes r.x)
    by_cases hs1 : (Shape.live (nodes r.x)).card = 1
    · exact hR hr hf hs hp ha hm hs1 sp cap hk
    rcases hm with h1|h3
    · subst n
      exact active_unary hr hs ha (by omega) hk
    subst n
    have h2 : 2 ≤ (Shape.live (nodes r.x)).card := by omega
    rcases hr.seed.inside.2.1 with h0|h1
    · exact hL hr hf hs hp ha h2 h0 sp cap hk
    exact Cubic.frame_serves hr hf hs hp ha rfl h2 h1 hk
  exact inactive_frame hr hs ha hk

theorem goal_of_three_cases {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    (hR : ReflectCase.{v}) (hL : LowCase.{v}) (hW : WideCase.{v}) :
    Goal.{u,v} T :=
  goal T ht (OrientSign.select request) (prices hR hL hW) root

end Arbor.GlobalTree
end
end
