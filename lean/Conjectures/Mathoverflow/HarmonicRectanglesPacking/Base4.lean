import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Base2
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Base3
import Mathlib.Data.Nat.Basic

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail

noncomputable section

structure Refit (xs ys : List Shape) : Prop where
  equal : mass ys = mass xs
  use : ∀ {board tail}, Pack board (xs ++ tail) → Pack board (ys ++ tail)

namespace Refit

variable {xs ys zs xs' ys' : List Shape} {d : Shape}

theorem refl (xs : List Shape) : Refit xs xs := ⟨rfl,id⟩

theorem of_perm (h : xs.Perm ys) : Refit xs ys :=
  ⟨(mass_perm h).symm,fun p => p.perm (h.append_right _)⟩

theorem trans (h : Refit xs ys) (h' : Refit ys zs) : Refit xs zs :=
  ⟨h'.equal.trans h.equal,fun p => h'.use (h.use p)⟩

theorem append (h : Refit xs ys) (h' : Refit xs' ys') : Refit (xs++xs') (ys++ys') := by
  constructor
  · rw [mass_append,mass_append,h.equal,h'.equal]
  · intro board tail p
    rw [List.append_assoc] at p ⊢
    have hp := (h.use p).perm (List.perm_append_comm_assoc _ _ _)
    exact (h'.use hp).perm (List.perm_append_comm_assoc _ _ _)

theorem single (hp : Pack d xs) (hm : mass xs = d.area) : Refit [d] xs := by
  constructor
  · simpa [mass] using hm
  · intro board tail p
    exact p.replace hp

theorem flip (d : Shape) (hw : 0 ≤ d.w) (hh : 0 ≤ d.h) : Refit [d] [d.flip] := by
  have hp := (Pack.self d.flip hh hw).turn
  exact single hp (by simp [mass,Shape.area,Shape.flip,mul_comm])

theorem rotated (h : regular (Site.rotated d)) : Refit [d] [Site.rotated d] := by
  obtain ⟨hp,hm⟩ := Site.rotated_pack h
  exact single hp (by simpa [mass] using hm)

end Refit

def shard (t : Nat) (d : Shape) : Shape := ⟨d.w,d.h/t⟩

def slices (t : Nat) (d : Shape) := List.replicate t (shard t d)

theorem repeat_rows {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (t : Nat) :
    Pack ⟨w,t*s⟩ (List.replicate t ⟨w,s⟩) := by
  induction t with
  | zero => exact ⟨[],.nil,.nil⟩
  | succ n ih =>
    have hh := Pack.rows hs
      (show s ≤ (n.succ:ℝ)*s by rw [Nat.cast_succ,add_mul,one_mul]; exact le_add_of_nonneg_left (by positivity)) hw
    rw [show (n.succ:ℝ)*s-s=(n:ℝ)*s by rw [Nat.cast_succ];ring] at hh
    have hp := Pack.replace_at (us:=[⟨w,s⟩]) (vs:=[]) hh ih
    simpa only [List.append_nil,List.singleton_append,List.replicate_succ] using hp

theorem slices_refit {t : Nat} (ht : 0 < t) {d : Shape} (hr : regular d) :
    Refit [d] (slices t d) := by
  have hp : (0:ℝ)<t := Nat.cast_pos.mpr ht
  have hh := (div_pos hr.1 hp).le
  have hw := hr.1.le.trans hr.2
  have he := repeat_rows hw hh t
  rw [mul_div_cancel₀ _ hp.ne'] at he
  apply Refit.single he
  simp only [mass,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Shape.area]
  field_simp

theorem shard_regular {d : Shape} {t : Nat} (ht : 0 < t) (hr : regular d) :
    regular (shard t d) := by
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ)<t := Nat.cast_pos.mpr ht
  exact ⟨div_pos hr.1 hp,(div_le_self hr.1.le h₁).trans hr.2⟩

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail ReciprocalStrips.EndBound StairVolumes

def countSlices (h : Nat) := ceilRatio (125000000*h) quantum

def aux (l h w c : Nat) : Levy :=
  let t := countSlices h
  ⟨l/t,ceilRatio h t,c*h,c*(t*w-h)⟩

noncomputable section

variable {d : Shape} {l h w t : Nat}

theorem countSlices_pos (hh : 0 < h) : 0 < countSlices h := by
  have hm := ceilRatio_bound (125000000*h) (show 0 < quantum by decide)
  have ht : 0 < (countSlices h)*quantum := (show 0 < 125000000*h by omega).trans_le hm
  exact Nat.pos_of_ne_zero (by intro he; rw [he,Nat.zero_mul] at ht; contradiction)

theorem Controlled.positive (hd : Controlled l h w d) : 0 < h :=
  Nat.cast_pos.mp ((mul_pos quantum_pos hd.1.1).trans_le hd.2.2.1)

theorem shard_small (hd : Controlled l h w d) : (shard (countSlices h) d).h ≤ level base := by
  have ht : (0:ℝ) < countSlices h := Nat.cast_pos.mpr (countSlices_pos hd.positive)
  have hm : scale * (h:ℝ) ≤ (countSlices h:ℝ)*quantum := by
    unfold scale countSlices
    exact_mod_cast ceilRatio_bound (125000000*h) (show 0 < quantum by decide)
  have hu := mul_le_mul_of_nonneg_left hd.2.2.1 scale_pos.le
  have hv : scale * d.h ≤ countSlices h := by
    apply le_of_mul_le_mul_left _ quantum_pos
    linarith only [hu,hm]
  apply le_of_mul_le_mul_left _ scale_pos
  rw [base_level,shard,← mul_div_assoc,div_le_iff₀ ht,one_mul]
  exact hv

theorem shard_high (hd : Controlled l h w d) (ht : 0 < t) :
    quantum * (shard t d).h ≤ (ceilRatio h t:ℝ) := by
  unfold shard
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right hd.2.2.1 (Nat.cast_nonneg t)).trans (ceilRatio_ge h ht)

theorem shard_low (hd : Controlled l h w d) (ht : 0 < t) :
    ((l/t:Nat):ℝ) ≤ quantum * (shard t d).h := by
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hm : ((l/t:Nat):ℝ)*t ≤ l := by exact_mod_cast Nat.div_mul_le_self l t
  unfold shard
  rw [← mul_div_assoc,le_div_iff₀ hp]
  exact hm.trans hd.2.1

theorem cap_broad (hd : Controlled l h w d) (ht : 0 < t) (k : Nat) :
    10*(quantum:ℝ)*((slices t d).map (ends k)).sum ≤
      28*(h:ℝ)+Levy.rate (l/t) (metric k)*((t:ℝ)*w-h) := by
  let s := shard t d
  have hs := shard_regular ht hd.1
  have hs' : regular s := hs
  have hr := rate_nonneg (l/t) k
  have hc := Levy.rate_cap (l/t) (metric k)
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hq := quantum_pos
  have he : (t:ℝ)*s.h = d.h := mul_div_cancel₀ _ ht'.ne'
  have hu : (t:ℝ)*quantum*s.h ≤ h := by
    rw [mul_comm (t:ℝ),mul_assoc,he]
    exact hd.2.2.1
  have hv : (t:ℝ)*quantum*s.w ≤ (t:ℝ)*w := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd.2.2.2 ht'.le
  have hb := mul_le_mul_of_nonneg_left hv hr
  have ha := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc)
  have hm : (t:ℝ)*quantum*(s.w-s.h) ≥ 0 :=
    mul_nonneg (mul_pos ht' hq).le (sub_nonneg.mpr hs'.2)
  have hcap := add_le_add hb ha
  simp only [slices,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  change 10*(quantum:ℝ)*((t:ℝ)*ends k s) ≤ _
  rw [ends,big,small,max_eq_left hs'.2,min_eq_right hs'.2,potential]
  split
  · have hpos := mul_nonneg hr hm
    have hhp := mul_nonneg (mul_pos ht' hq).le hs'.1.le
    linarith only [hcap,hpos,hhp]
  · have hf := mul_le_mul_of_nonneg_right (tip_rate hs'.1 (shard_low hd ht) k) hm
    linarith only [hf,hcap]

theorem cap_due (hd : Controlled l h w d) (k : Nat) :
    10*(quantum:ℝ)*((slices (countSlices h) d).map (ends k)).sum ≤
      (aux l h w 1).charge (metric k) := by
  have ht := countSlices_pos hd.positive
  let t := countSlices h
  unfold Levy.charge
  split
  · refine (cap_broad hd ht k).trans ?_
    simp only [aux,Nat.one_mul]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (rate_nonneg _ _)
    change (t:ℝ)*w-h ≤ ((t*w-h:Nat):ℝ)
    rw [← Nat.cast_mul]
    rcases le_total h (t*w) with h'|h'
    · rw [Nat.cast_sub h']
    · rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero]
      exact sub_nonpos.mpr (Nat.cast_le.mpr h')
  · rename_i hn
    have h₀ : (shard t d).h < lower k :=
      lt_of_mul_lt_mul_left ((shard_high hd ht).trans_lt (lt_of_not_ge hn)) quantum_pos.le
    have h₁ : small (shard t d) < lower k := (min_le_right _ _).trans_lt h₀
    have he : ends k (shard t d) = 0 := by rw [ends,potential,ite_eq_left h₁]
    change 10*(quantum:ℝ)*((slices t d).map (ends k)).sum ≤ _
    rw [slices,List.map_replicate,List.sum_replicate,he,smul_zero,mul_zero]

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail StairVolumes

structure Ledger where
  spans : List StairVolumes.Span
  levies : List Levy

namespace Ledger

def empty : Ledger := ⟨[],[]⟩
def combine (u v : Ledger) : Ledger := ⟨u.spans++v.spans,u.levies++v.levies⟩
def single (a : StairVolumes.Span) (b : Levy) : Ledger := ⟨[a],[b]⟩
def side (b : Levy) : Ledger := ⟨[],[b]⟩

end Ledger

noncomputable section

def Ledger.fees (u : Ledger) (k : Nat) : ℝ :=
  (u.levies.map fun b => b.charge (metric k)).sum

def Fulfilled (ds : List Shape) (u : Ledger) : Prop :=
  ∃ rs es, Refit ds (rs++es) ∧ RegularList rs ∧ RegularList es ∧
    ∀ i, (quantum:ℝ)*(rs.map (ReciprocalStrips.Tail.rows (i+18500))).sum ≤ (Cubic.due u.spans i:ℝ) ∧
    10*(quantum:ℝ)*((rs.map (oldTip (i+18500))).sum+(es.map (ends (i+18500))).sum) ≤ u.fees (i+18500)

theorem RegularList.nil : RegularList [] := by simp [RegularList]

theorem RegularList.append {xs ys : List Shape} (hx : RegularList xs) (hy : RegularList ys) :
    RegularList (xs++ys) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (hx d) (hy d)

namespace Fulfilled

variable {xs ys zs : List Shape} {u v : Ledger}

theorem nil : Fulfilled [] Ledger.empty := by
  refine ⟨[],[],Refit.refl _,.nil,.nil,fun _ => ?_⟩
  simp [Ledger.fees,Ledger.empty,Cubic.due]

theorem refit (h : Fulfilled ys u) (hf : Refit xs ys) : Fulfilled xs u := by
  obtain ⟨rs,es,hm,hr,he,hc⟩ := h
  exact ⟨rs,es,hf.trans hm,hr,he,hc⟩

theorem append (h : Fulfilled xs u) (g : Fulfilled ys v) :
    Fulfilled (xs++ys) (u.combine v) := by
  obtain ⟨rs,es,hm,hr,he,hc⟩ := h
  obtain ⟨rs',es',hm',hr',he',hc'⟩ := g
  have hp : ((rs++es)++(rs'++es')).Perm ((rs++rs')++(es++es')) := by
    simpa only [List.append_assoc] using (List.perm_append_comm_assoc es rs' es').append_left rs
  refine ⟨rs++rs',es++es',(hm.append hm').trans (.of_perm hp),hr.append hr',he.append he',?_⟩
  intro i
  have ha := hc i
  have hb := hc' i
  simp only [Ledger.combine,Cubic.due,Ledger.fees,List.map_append,List.sum_append,Nat.cast_add]
  simp only [Cubic.due,Ledger.fees] at ha hb
  exact ⟨by linarith only [ha.1,hb.1],by linarith only [ha.2,hb.2]⟩

theorem ordinary {a : StairVolumes.Span} {b : Levy} (h : Ordinary xs a b) :
    Fulfilled xs (.single a b) := by
  refine ⟨xs,[],by rw [List.append_nil]; exact Refit.refl _,h.1,.nil,fun i => ?_⟩
  simpa only [Cubic.due,Ledger.single,Ledger.fees,List.map_singleton,List.sum_singleton,
    List.map_nil,List.sum_nil,add_zero] using h.2 i

end Fulfilled

theorem aux_next (l h w c k : Nat) :
    (aux l h w (c+1)).charge (metric k) =
      (aux l h w 1).charge (metric k) + (aux l h w c).charge (metric k) := by
  simp only [aux,Levy.charge,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split <;> ring

theorem split_all {l h w : Nat} {ds : List Shape}
    (hd : ∀ d ∈ ds, Controlled l h w d) :
    Refit ds (ds.flatMap (slices (countSlices h))) ∧
    RegularList (ds.flatMap (slices (countSlices h))) ∧
    ∀ k, 10*(quantum:ℝ)*((ds.flatMap (slices (countSlices h))).map (ends k)).sum ≤
      (aux l h w ds.length).charge (metric k) := by
  induction ds with
  | nil =>
    refine ⟨Refit.refl _,.nil,fun k => ?_⟩
    simp [aux,Levy.charge]
  | cons d ds ih =>
    have hs := hd d (by simp)
    have ht := countSlices_pos hs.positive
    obtain ⟨hm,hr,hc⟩ := ih (fun a ha => hd a (by simp [ha]))
    have hr' : RegularList (slices (countSlices h) d) := by
      intro a ha
      obtain rfl := (List.mem_replicate.mp ha).2
      exact ⟨shard_regular ht hs.1,shard_small hs⟩
    rw [List.flatMap_cons]
    refine ⟨(slices_refit ht hs.1).append hm,hr'.append hr,fun k => ?_⟩
    rw [List.length_cons,aux_next,List.map_append,List.sum_append,mul_add]
    exact add_le_add (cap_due hs k) (hc k)

theorem fulfilled_aux {l h w c : Nat} {ds : List Shape}
    (hd : ∀ d ∈ ds, Controlled l h w d) (he : ds.length = c) :
    Fulfilled ds (.side (aux l h w c)) := by
  subst c
  obtain ⟨hm,hr,hc⟩ := split_all hd
  refine ⟨[],ds.flatMap (slices (countSlices h)),hm,.nil,hr,fun i => ?_⟩
  simpa only [Ledger.side,Cubic.due,Ledger.fees,List.map_nil,List.sum_nil,mul_zero,
    Nat.cast_zero,le_refl,zero_add,true_and,List.map_singleton,List.sum_singleton] using hc (i+18500)

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open StairVolumes.Cubic

def Ledger.genuine (u : Ledger) := ∀ a ∈ u.spans, good a = true

theorem Ledger.genuine.empty : Ledger.empty.genuine := by simp [Ledger.genuine,Ledger.empty]

theorem Ledger.genuine.side (b : StairVolumes.Levy) : (Ledger.side b).genuine := by
  simp [Ledger.genuine,Ledger.side]

theorem Ledger.genuine.single {a : StairVolumes.Span} (h : good a = true)
    (b : StairVolumes.Levy) : (Ledger.single a b).genuine := by
  simpa [Ledger.genuine,Ledger.single] using h

theorem Ledger.genuine.combine {u v : Ledger} (h : u.genuine) (g : v.genuine) :
    (u.combine v).genuine := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h _) (g _)

instance (u : Site) : Decidable u.direct := by unfold Site.direct; infer_instance
instance (p : Panel) : Decidable p.valid := by unfold Panel.valid; infer_instance
instance (p : Panel) : Decidable p.regularCap := by unfold Panel.regularCap; infer_instance

def Site.aux (u : Site) := Bridge.aux u.floorH u.ceilH u.ceilW 1

def Site.post (u : Site) (normal : Bool) : Option Ledger :=
  if normal then
    if u.direct ∧ good u.stamp = true then some (.single u.stamp u.receipt) else none
  else
    if 0 < u.floorH then some (.side u.aux) else none

def Panel.aux (p : Panel) := Bridge.aux p.low p.high p.allowance p.c

def Panel.post (p : Panel) (normal : Bool) : Option Ledger :=
  if p.valid ∧ p.regularCap then
    if normal then
      if good p.event then some (.single p.event p.receipt) else none
    else some (.side p.aux)
  else none

def Ticket.post (normal : Bool) : Ticket → Option Ledger
  | .box u => u.wide.post normal
  | .panel a c r H => (Panel.mk a c r H).post normal

theorem Site.post_bounds {u : Site} {b : Bool} {d : Shape} {v : Ledger} (h : u.bounds d)
    (h₁ : u.post b = some v) : Fulfilled [d] v ∧ v.genuine := by
  unfold post at h₁
  split at h₁
  · split at h₁
    · rename_i he
      obtain rfl := Option.some.inj h₁
      have hx := (encode_valid (a:=u.stamp) he.2).2.2.2.2
      exact ⟨.ordinary (ordinary h he.1 hx),.single he.2 _⟩
    · contradiction
  · split at h₁
    · rename_i he
      obtain rfl := Option.some.inj h₁
      have ha := rotated_cost h he
      have hv : ∀ a ∈ [rotated d], Controlled u.floorH u.ceilH u.ceilW a := by
        intro a hu
        obtain rfl := List.mem_singleton.mp hu
        exact ha
      exact ⟨(fulfilled_aux hv (show [rotated d].length=1 from rfl)).refit (.rotated ha.1),.side _⟩
    · contradiction

theorem Site.post_valid {u : Site} {b : Bool} {d : Shape} {v : Ledger} (h : u.valid d)
    (h₁ : u.post b = some v) : Fulfilled [d] v ∧ v.genuine := by
  rcases h with h|h
  · exact post_bounds h h₁
  · have hh := post_bounds h h₁
    exact ⟨hh.1.refit (.flip d (below_zero h.2.1) (below_zero h.1.1)),hh.2⟩

theorem Panel.post_valid {p : Panel} {b : Bool} {ds : List Shape} {v : Ledger}
    (h : Aligned p.ticket ds) (h₁ : p.post b = some v) : Fulfilled ds v ∧ v.genuine := by
  obtain ⟨Y,hy,rfl,_⟩ := h
  unfold post at h₁
  split at h₁
  · rename_i he
    split at h₁
    · split at h₁
      · rename_i hv
        obtain rfl := Option.some.inj h₁
        have hx := (encode_valid (a:=p.event) hv).2.2.2.2
        exact ⟨.ordinary (ordinary he.1 hy he.2 hx),.single hv _⟩
      · contradiction
    · obtain rfl := Option.some.inj h₁
      exact ⟨fulfilled_aux (all_covered he.1 hy he.2) (by simp [roofline]),.side _⟩
  · contradiction

theorem Ticket.post_valid {t : Ticket} {b : Bool} {ds : List Shape} {v : Ledger}
    (h : Aligned t ds) (h₁ : t.post b = some v) : Fulfilled ds v ∧ v.genuine := by
  cases t with
  | box u =>
    obtain ⟨d,rfl,hd⟩ := h
    exact Site.post_valid hd.wide h₁
  | panel a c r H => exact Panel.post_valid (p:=⟨a,c,r,H⟩) h h₁

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge.Fiber

open Finset ReciprocalStrips.Tail

noncomputable section

def piece (a m i j : Nat) : Shape :=
  let X := fun i j => ∑ k ∈ Ico j (m+1), (Shape.tile (a+k*6+i)).w
  let Y := fun i j => ∑ k ∈ range i, (Shape.tile (a+j*6+k)).h
  ⟨X i (j+1)-X (i+1) (j+1),Y (i+1) j-Y (i+1) (j+1)⟩

theorem unfold_fibers (a m : Nat) :
    fibers a 6 (m+1) = (List.range (5*m)).map fun n => piece a m (n % 5) (n/5) := rfl

theorem simple {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d) :
    0 < 1/b-1/(b+d) ∧ 1/b-1/(b+d) ≤ d/a^2 := by
  have hb := ha.trans_le hab
  have hc := add_pos hb hd
  rw [show 1/b-1/(b+d)=d/(b*(b+d)) by field_simp;ring]
  refine ⟨by positivity,div_le_div_of_nonneg_left hd.le (by positivity) ?_⟩
  rw [sq]
  exact mul_le_mul hab (hab.trans (le_add_of_nonneg_right hd.le)) ha.le hb.le

variable {a m i j : Nat}

theorem horizontal (ha : 0 < a) (hj : j < m) :
    0 < (piece a m i j).w ∧ (piece a m i j).w ≤ ((m:ℝ)-j)/a^2 := by
  simp only [piece,Shape.tile,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    ← sum_sub_distrib,← add_assoc]
  have h (k : Nat) := simple (Nat.cast_pos (α:=ℝ) |>.mpr ha)
    (show (a:ℝ) ≤ a+k*6+i by linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) i])
    (show (0:ℝ)<1 by norm_num)
  constructor
  · exact sum_pos (fun k _ => (h k).1) ⟨j+1,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  · refine (sum_le_sum (s:=Ico (j+1) (m+1)) (fun k _ => (h k).2)).trans ?_
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_add_right,
      Nat.cast_sub hj.le,← mul_div_assoc,mul_one]

theorem vertical (ha : 0 < a) :
    0 < (piece a m i j).h ∧ (piece a m i j).h ≤ ((i:ℝ)+1)*6/a^2 := by
  simp only [piece,Shape.tile,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    ← sum_sub_distrib]
  have h (k : Nat) : 0 < 1/((a:ℝ)+j*6+k+1)-1/(a+(j+1)*6+k+1) ∧
      1/((a:ℝ)+j*6+k+1)-1/(a+(j+1)*6+k+1) ≤ 6/(a:ℝ)^2 := by
    rw [show (a:ℝ)+(j+1)*6+k+1=a+j*6+k+1+6 by ring]
    exact simple (Nat.cast_pos.mpr ha)
      (by linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)
  constructor
  · exact sum_pos (fun k _ => (h k).1) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  · refine (sum_le_sum (s:=range (i+1)) (fun k _ => (h k).2)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← mul_div_assoc]

theorem fit (ha : 0 < a) (hb : 125000000*30 ≤ a^2) (hi : i < 5) (hj : j < m) :
    regular (Site.rotated (piece a m i j)) ∧ (Site.rotated (piece a m i j)).h ≤ level base := by
  obtain ⟨hx,_⟩ := horizontal (i:=i) ha hj
  obtain ⟨hy,hu⟩ := vertical (i:=i) (j:=j) (m:=m) ha
  refine ⟨⟨lt_min hx hy,(min_le_left _ _).trans (le_max_left _ _)⟩,?_⟩
  apply (min_le_right _ _).trans (hu.trans _)
  apply le_of_mul_le_mul_left _ scale_pos
  rw [base_level,mul_div_assoc',div_le_iff₀ (by positivity : (0:ℝ)<(a:ℝ)^2),one_mul]
  have hc : (i:ℝ)+1 ≤ 5 := by exact_mod_cast hi
  have hv : (125000000:ℝ)*30 ≤ (a:ℝ)^2 := by exact_mod_cast hb
  unfold scale
  linarith only [hc,hv]

theorem end_price {d : Shape} (hx : 0 < d.w) (hy : 0 < d.h) (k : Nat) :
    ends k (Site.rotated d) ≤ 14/5*(d.w+d.h) := by
  let s := Site.rotated d
  have hs : s.h ≤ s.w := (min_le_left d.w d.h).trans (le_max_left _ _)
  have hw : s.w ≤ d.w+d.h := max_le (le_add_of_nonneg_right hy.le) (le_add_of_nonneg_left hx.le)
  change ends k s ≤ _
  rw [ends,big,small,max_eq_left hs,min_eq_right hs,ReciprocalStrips.EndBound.potential]
  split
  · positivity
  · have he := mul_le_mul_of_nonneg_right
      (min_le_left (14/5:ℝ) (ReciprocalStrips.EndBound.price (lower k/s.h))) (sub_nonneg.mpr hs)
    linarith only [he,hw]

end
end ReciprocalSeed.Bridge.Fiber
end

section
namespace ReciprocalSeed.Bridge

def settle (mask : Nat) : List Ticket → Option Ledger
  | [] => some .empty
  | t::ts =>
    match t.post (mask % 2 == 1) with
    | none => none
    | some a =>
      match settle (mask >>> 1) ts with
      | none => none
      | some v => some (a.combine v)

def classifyAll (mask : Nat) (ts : List Ticket) := settle mask (ts.flatMap Ticket.resolved)

theorem settle_spec {ts : List Ticket} {ds : List Shape} {v : Ledger} {mask : Nat}
    (hd : Displays ts ds) (hu : settle mask ts = some v) : Fulfilled ds v ∧ v.genuine := by
  induction ts generalizing ds v mask with
  | nil =>
    obtain ⟨bs,hb,rfl⟩ := hd
    cases hb
    obtain rfl := Option.some.inj hu
    exact ⟨.nil,.empty⟩
  | cons t ts ih =>
    obtain ⟨xs,ys,hx,hy,rfl⟩ := hd.extract
    rw [settle] at hu
    split at hu
    · contradiction
    · rename_i a ha
      split at hu
      · contradiction
      · rename_i u hb
        obtain rfl := Option.some.inj hu
        have hm := t.post_valid hx ha
        have hh := ih hy hb
        exact ⟨hm.1.append hh.1,hm.2.combine hh.2⟩

theorem classifyAll_spec {ts : List Ticket} {ds : List Shape} {v : Ledger} {mask : Nat}
    (hd : Displays ts ds) (hu : classifyAll mask ts = some v) : Fulfilled ds v ∧ v.genuine :=
  settle_spec hd.resolved hu

theorem Displays.divide {ts us : List Ticket} {ds : List Shape} (h : Displays (ts++us) ds) :
    ∃ xs ys, Displays ts xs ∧ Displays us ys ∧ ds = xs ++ ys := by
  induction ts generalizing ds with
  | nil => exact ⟨[],ds,.nil,h,rfl⟩
  | cons t ts ih =>
    obtain ⟨xs,ys,ha,hb,rfl⟩ := h.extract
    obtain ⟨as,bs,hc,hd,rfl⟩ := ih hb
    exact ⟨_,_,.cons ha hc,hd,(List.append_assoc _ _ _).symm⟩

def byGroup : List (List Ticket) → List Nat → Option Ledger
  | [],_ => some .empty
  | _::_,[] => none
  | ts::us,m::ms =>
    match classifyAll m ts with
    | none => none
    | some u =>
      match byGroup us ms with
      | none => none
      | some v => some (u.combine v)

theorem byGroup_spec {groups : List (List Ticket)} {ds : List Shape} {v : Ledger} {ms : List Nat}
    (hd : Displays groups.flatten ds) (hu : byGroup groups ms = some v) :
    Fulfilled ds v ∧ v.genuine := by
  induction groups generalizing ds v ms with
  | nil =>
    obtain ⟨bs,hb,rfl⟩ := hd
    cases hb
    obtain rfl := Option.some.inj hu
    exact ⟨.nil,.empty⟩
  | cons ts us ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      obtain ⟨xs,ys,hx,hy,rfl⟩ := hd.divide
      rw [byGroup] at hu
      split at hu
      · contradiction
      · rename_i a ha
        split at hu
        · contradiction
        · rename_i u hb
          obtain rfl := Option.some.inj hu
          have hm := classifyAll_spec hx ha
          have hh := ih hy hb
          exact ⟨hm.1.append hh.1,hm.2.combine hh.2⟩

namespace Tape

def releasedGroups (t : Tape) (n : Nat) (roots : List (List Ticket)) (b i : Nat) :
    List Leg → List (List Ticket)
  | [] => [unsorted roots b]
  | s::ls =>
    let q := (t.pulse n i (sectionQ roots b s.width) s.count).getD (0,⟨[],[]⟩)
    q.2.tickets :: releasedGroups t n roots (b+s.width) s.stop ls

theorem releasedGroups_spec (t : Tape) (n : Nat) (roots : List (List Ticket)) (b i : Nat)
    (ls : List Leg) :
    (t.releasedGroups n roots b i ls).flatten = t.leftoverTickets n roots b i ls := by
  induction ls generalizing b i with
  | nil => simp [releasedGroups,leftoverTickets]
  | cons s ls ih => simp only [releasedGroups,List.flatten_cons,leftoverTickets,ih]

end Tape

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge.Fiber
open Finset ReciprocalStrips.Tail

def charge (a c : Nat) :=
  ceilRatio (quantum*((5*c+180)*(c-1))) (2*a^2)

noncomputable section

theorem series (m : Nat) :
    ∑ j ∈ range m, ((m:ℝ)-j) = (m:ℝ)*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ,add_sub_add_right_eq_sub,Nat.cast_zero,sub_zero,ih]
    ring

theorem lump (a m : Nat) :
    ∑ j ∈ range m, ∑ i ∈ range 5,
       (((m:ℝ)-j)/a^2+((i:ℝ)+1)*6/a^2) =
    ((5*((m:ℝ)+1)+180)*m)/(2*(a:ℝ)^2) := by
  have he (j : Nat) : ∑ i ∈ range 5,
       (((m:ℝ)-j)/a^2+((i:ℝ)+1)*6/a^2) =
       5*((m:ℝ)-j)/a^2+90/a^2 := by
    norm_num [sum_range_succ]
    ring
  simp_rw [he,div_eq_mul_inv]
  rw [sum_add_distrib,← sum_mul,← mul_sum,series,sum_const,card_range,nsmul_eq_mul]
  ring

theorem fit_all {a m : Nat} (ha : 0 < a) (hb : 125000000*30 ≤ a^2) :
    RegularList ((fibers a 6 (m+1)).map Site.rotated) := by
  intro d hd
  rw [unfold_fibers,List.map_map] at hd
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
  have h := List.mem_range.mp hn
  exact fit (m:=m) (i:=n % 5) (j:=n/5) ha hb (by omega) (by omega)

theorem due {a m : Nat} (ha : 0 < a) (k : Nat) :
    (quantum:ℝ) * (((fibers a 6 (m+1)).map Site.rotated).map (ends k)).sum ≤
      14/5 * (charge a (m+1):ℝ) := by
  have he (i j : Nat) (hj : j < m) :
      ends k (Site.rotated (piece a m i j)) ≤
        14/5*(((m:ℝ)-j)/a^2+((i:ℝ)+1)*6/a^2) := by
    obtain ⟨hx,hw⟩ := horizontal (i:=i) ha hj
    obtain ⟨hy,hh⟩ := vertical (a:=a) (m:=m) (i:=i) (j:=j) ha
    exact (end_price hx hy k).trans (mul_le_mul_of_nonneg_left (add_le_add hw hh) (by norm_num))
  rw [unfold_fibers,List.map_map,List.map_map,range_sum]
  simp only [Function.comp_apply]
  rw [flat_columns (by decide : 0 < 5) m (fun i j => ends k (Site.rotated (piece a m i j)))]
  have hu := sum_le_sum (s:=range m) fun j hj =>
    sum_le_sum (s:=range 5) fun i _ => he i j (mem_range.mp hj)
  simp_rw [← mul_sum] at hu
  rw [lump] at hu
  refine (mul_le_mul_of_nonneg_left hu quantum_pos.le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := ceilRatio_ge (quantum*((5*(m+1)+180)*(m+1-1)))
    (show 0 < 2*a^2 by positivity)
  rw [← mul_div_assoc]
  simpa only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_pow,charge] using h

end
end ReciprocalSeed.Bridge.Fiber
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail

def tariff (k : Nat) :=
  if 108900 ≤ k then 8984 else if 60196 ≤ k then 93940 else
    if 47773 ≤ k then 93620 else if 41262 ≤ k then 93140 else 92210

noncomputable section

theorem boundary {j : Nat} {t : ℝ} (h₁ : t < Y j) (h₂ : Y (j+1) ≤ t) (k : Nat) :
    Y k ≤ t ↔ j+1 ≤ k := by
  constructor
  · intro h
    by_contra hl
    exact (not_le.mpr h₁) ((Y_down (show k ≤ j by omega)).trans h)
  · exact fun h => (Y_down h).trans h₂

theorem tariff_eq (k : Nat) : oldLimit k = (tariff k : ℝ)/100000 := by
  have h₁ : Y k ≤ 49/10000 ↔ 108900 ≤ k :=
    boundary (j:=108899) (by norm_num [Y,scale,lower,level,B]) (by norm_num [Y,scale,lower,level,B]) k
  have h₂ : Y k ≤ 29/1000 ↔ 60196 ≤ k :=
    boundary (j:=60195) (by norm_num [Y,scale,lower,level,B]) (by norm_num [Y,scale,lower,level,B]) k
  have h₃ : Y k ≤ 58/1000 ↔ 47773 ≤ k :=
    boundary (j:=47772) (by norm_num [Y,scale,lower,level,B]) (by norm_num [Y,scale,lower,level,B]) k
  have h₄ : Y k ≤ 9/100 ↔ 41262 ≤ k :=
    boundary (j:=41261) (by norm_num [Y,scale,lower,level,B]) (by norm_num [Y,scale,lower,level,B]) k
  simp only [oldLimit,tariff,h₁,h₂,h₃,h₄]
  split_ifs <;> norm_num

def Ledger.covered (u : Ledger) :=
  ∀ i, (StairVolumes.Cubic.due u.spans i:ℝ)*((i:ℝ)+18519) + 6*u.fees (i+18500) ≤
    60*(quantum:ℝ)*oldLimit (i+18500)

theorem ordinary_split (rs : List Shape) (k : Nat) :
    (rs.map (ordinaryCost k)).sum = (rs.map (ReciprocalStrips.Tail.rows k)).sum / width k +
      (rs.map (oldTip k)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,ordinaryCost] at *
    rw [ih]
    ring

theorem Fulfilled.apply {ds : List Shape} {u : Ledger} (h : Fulfilled ds u)
    (hc : u.covered) :
    ∃ rs es, Refit ds (rs++es) ∧ RegularList rs ∧ RegularList es ∧
      ∀ k ≥ base, (rs.map (ordinaryCost k)).sum + (es.map (ends k)).sum ≤ oldLimit k := by
  obtain ⟨rs,es,hm,hr,he,hp⟩ := h
  refine ⟨rs,es,hm,hr,he,fun k hk => ?_⟩
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hi
  unfold base at hi
  subst k
  have h₀ := hc i
  have h₁ := mul_le_mul_of_nonneg_right (hp i).1 (show (0:ℝ) ≤ (i:ℝ)+18519 by positivity)
  have h₂ := (hp i).2
  rw [ordinary_split,width,div_div_eq_mul_div,Nat.cast_add,Nat.cast_ofNat]
  have hq := quantum_pos
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 60*(quantum:ℝ) by positivity)
  linarith only [h₀,h₁,h₂]

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail

theorem Refit.map_rotated {ds : List Shape} (h : RegularList (ds.map Site.rotated)) :
    Refit ds (ds.map Site.rotated) := by
  induction ds with
  | nil => exact .refl _
  | cons d ds ih =>
    have hd := (h (Site.rotated d) (by simp)).1
    have ht : RegularList (ds.map Site.rotated) :=
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact (Refit.rotated hd).append (ih ht)

namespace Tape

def fiberFits (t : Tape) (w : Nat) : Bool :=
  let s := t.gridAt w
  decide (0 < s.first ∧ 0 < s.count ∧ 125000000*30 ≤ s.first^2)

def fiberCost (t : Tape) (w : Nat) :=
  let s := t.gridAt w
  Fiber.charge s.first s.count

def fiberOK (t : Tape) (ws : List Nat) :=
  ws.all t.fiberFits &&
    decide (1400000*(ws.map t.fiberCost).sum ≤ 1760*quantum)

noncomputable section

variable {t : Tape} {ws : List Nat}

theorem fiber_limits (h : ws.all t.fiberFits = true) :
    RegularList ((ws.flatMap t.residue).map Site.rotated) ∧
    ∀ k, (quantum:ℝ) * (((ws.flatMap t.residue).map Site.rotated).map (ends k)).sum ≤
      14/5*((ws.map t.fiberCost).sum:ℝ) := by
  induction ws with
  | nil => simp [RegularList]
  | cons w ws ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hr,hc⟩ := ih h.2
    have hw := h.1
    simp only [fiberFits,decide_eq_true_eq] at hw
    obtain ⟨ha,hb,hg⟩ := hw
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [Nat.succ_eq_add_one] at hm
    have he : t.residue w = fibers (t.gridAt w).first 6 (m+1) := by
      rw [← hm]
      rfl
    rw [List.flatMap_cons,he,List.map_append]
    refine ⟨(Fiber.fit_all ha hg).append hr,fun k => ?_⟩
    rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.cast_add,mul_add,mul_add]
    have he' : t.fiberCost w = Fiber.charge (t.gridAt w).first (m+1) := by
      rw [← hm]
      rfl
    rw [he']
    exact add_le_add (Fiber.due ha k) (hc k)

theorem seams (h : t.fiberOK ws = true) :
    ∃ ds, Refit (ws.flatMap t.residue) ds ∧ RegularList ds ∧
      ∀ k, (ds.map (ends k)).sum ≤ 352/100000 := by
  simp only [fiberOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hr,hc⟩ := fiber_limits h.1
  refine ⟨_,Refit.map_rotated hr,hr,fun k => ?_⟩
  have he : 1400000*((ws.map t.fiberCost).sum:ℝ) ≤ 1760*quantum := by exact_mod_cast h.2
  apply le_of_mul_le_mul_left _ quantum_pos
  linarith only [he,hc k]

end
end Tape
end ReciprocalSeed.Bridge
end

section
namespace StairVolumes.IndexHints

/-- A hint is only a candidate. Its acceptance is conditional on checking
    both inequalities which characterize the upper cell endpoint. -/
def table : Nat :=
  0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002003ff7feffdff3fe7fcff5febfc7f8ff1fdbfb7f6fe9fd3f97f2fe5fc3f87eefddfbbf67ecfd5fabf57e8fd1f9bf37e6fc9f93f17e2fc1f83f07defbdf73ee7dafb5f6bec7d8fadf5bea7d4fa5f4be97d0fa1f3be77ccf99f2be57c8f91f1be37c4f89f0be17c0f81efbdf7bcf79eebdd7b8f71edbdb7b4f69ecbd97b0f5debbd67acf55eabd47a8f4de93d27a2f45e83d079ef39e73cd79af31e5bcb794f25e4bc878ef1de33c678af11e23c3784f09e0bc077eefddf3bd77aef1ddbba774ee5dc3b876eed9dabb4768ed1da3b4766ecdd9bb3766ec9d93b2764ec9d8bb1762ec5d8bb0760ec1d83b075eebdd7baf75eeb9d73ae75ceb9d6bad75aeb5d6bac758eb1d63ac756eadd5bab754ea9d53aa754ea5d4ba9752ea1d43a8750ea1d3ba774ee9dd33a674ce99d33a574ae95d2ba4748e91d23a4746e8dd1ba3744e89d13a2742e85d0ba1742e81d03a0740e7dcfb9f73ee79cf39e73ce75ceb9d73ae71ce39c738e6dcdb9b736e69cd39a734e65ccb99732e61cc398730e5dcbb9772ee59cb39672ae55cab95728e51ca394726e4dc9b93724e49c9391722e45c8b90720e41c7b8f71ee3dc738e71ce35c6b8d71ae31c638c716e2dc5b8b714e29c5389712e25c4388710e21c3b8770ee19c338670ae15c2b84708e11c1b83706e0dc1382704e05c0b81700e01c037f6fedfdbf37e6fcdf5beb7d6f8df1be37b6f6dedbd37a6f2de5bcb786f0de1bbb776eedd9bb3766eadd5ba3746e8dcdb9b736e4dc9b8b716e2dc1b836f6dedbdb736e6dcdb5b6b6c6d8db1b5b6b6d4da9b4b696d2da1b43676ced9db33666cad95b23646c8d8db1b626c4d85b0b606c0d7dafb5f6bcd79aeb5d6b8d71adb5b6b4d69acb596b0d61abb576acd59aab556a8d51a9b536a4d49a8b516a0d41a7b4f69cd39a6b4c698d2da5b4a694d25a434868ed1da334668ad11a2343686d09a0b41680cfd9fb3e67ccf59e33c676ce99d339670ce19bb3666ccd59a333666cc998b31660cbd9732e65acb195b2b654ca99532a654ca594b29652ca594328650ca19432764ec9d93b2764cc999332664cc9592b2564ac9592324648c9191b23646c8d91b22644c8991322642c8590b21642c8190320640c7d8fb1f63ec7d8f31e63cc798eb1d63ac758eb1c638c718e31b636c6d8db1b634c698d31a632c658cb19630c618c318630c5d8bb1762ec598b31662cc558ab1562ac518a314628c4d89b13626c4989312624c4588b11622c4188310620c3d87b0f61ec398730e61cc3586b0d61ac318630c618c2d85b0b614c298530a612c2584b09610c218430760ec1d83b0660cc198330560ac1582304608c1181b03606c0981302602c0580b01600c01802ff5febfd7fafe5fcbf97eafd5fabf17e2fc5f6bed7dafb5f4be97d2f95f2be57c2f85f0bdd7baf75ecbd97b2f55eabd57a2f45e8bcd79af35e4bc9792f15e2bc5782f05e0bbd77aee5dcbb976aed5dabb1762ec5d6bad752ea5d4ba574ae95d0ba173ae75ceb99732e65cab95722e45c8b8d71ae25c4b8970ae15c0b81702df5beb796f2dd5bab756e2dc5b6b6d6d2da5b4b656cad85b0b5d6bad65acb596aad55a8b5169ad35a4b4968ad15a0b4167acf59cb3966acd598b3165acb594b2964ac9590b2163ac758cb1962ac5588b1161ac3584b0560ac0580afd5fabe57aaf55e2bc576ae95d2b9572ae15bab756cad95aab4568acd592b2562ac1582af55cab956aac558aad552a9552aa153aa754ca95522a4546a8950aa1540a81502a0540a7d4fa9f53ea7d4f29e53ca794f29d53aa754ea9d538a714e29c538a6d4da9b536a6d4d29a534a694d299532a654ca98530a614c29852ea5d4ba9752ea594b29652ca554aa9552aa554a294528a514a293526a4d49a92524a4949292522a4548a91520a414829051ea3d47a8f51ea394728e51ca3546a8d51aa314628c518a2d45a8b516a294528a514a2944a89512a2544288510a2143a8750ea1d4328650ca1942a8550aa1142284508a0d41a83506a0941282504a0540a81502a01402804fe9fd3fa7f4fc9f93f27e4fa9f53ea7c4f89f13e27b4f69ed3d27a4f49e93ca794f29e13c2784f09dd3ba774ec9d93b2754ea9d53aa744e89d139a734e69c9392724e49c538a714e09c13826f4de9bd3726e4dc9b536a6d4d89b13626b4d69ad3526a4d49a534a694d09a1342674ce99d332664cc99532a654c899131a634c6989312624c298530a604c097d2fa5f4bc9792f25d4ba9712e25c4b696d2d25a4b49652ca584b09612ba574ac9592b2554aa9512a2544a694d292524a294528a504a093d27a4e49c93526a4d49893125a4b49492924a4949092123a4748c9192324548a91122243486909212414829012023f47c8f91ea3d4788f11da3b4748e91ca394708dd1ba3646c8d51aa344668cd192324628c51822f45e8b916a2d4588b115a2a4548a51422844e8991322544889111a224448851022043e8790ea1d43886d0d21a4328610ba1742c8590b21642c8550aa1542a8550a2144288510a21342684d09a134248490921242484508a11422845082104208410820f41e83d07a0f41c8390720e41a83506a0d41a8310620c41883105a0b41682d0520a4148290520941282504a084108210420840e81d03a0740c8190320640c81502a0540a8110220440880d01a034068090120240480900a0140280500200400800ff9ff3fe7fcff1fe3fc7f8fe9fd3fa7f4fe1fc3f87f0fd9fb3f67ecfd1fa3f47e8fc9f93f27e0fc1f83f07dcfb9f73ee7d8fb1f63ec7d4fa9f53e87d0fa1f43e67ccf99f23e47c8f91f13e27c4f89f03e07c0f79ef3de7b8f71ee3dc7b4f69ed3d87b0f61ec3d67acf59ea3d47a8f49e93d27a4f41e83d079cf39e73cc798f31e53ca794f21e43c878cf19e33c4788f11e13c2784f01e03c077cef9df3bc778ef1dd3ba774ee1dc3b876ced9db3b4768ed1d93b2760ec1d83ae75ceb9d63ac754ea9d53a8750ea1d33a6748e91d23a2744e89d03a073ce79cf39c738e69cd398730e61cb396728e51ca392724e41c838e71ce39c638c714e29c4388710e19c3384708e09c1380700df9bf37c6f8de9bd37a6f0de1bb3766e8dd1b93726e0dc1b736e6d8db1b536a6d0d99b33646c8d89b13606c0d79af35c6b8d69ac3586acd59aa3546a4d41a834e69cd31a534a690d21a3344688d09a034067ccf19e33a670ce19b334668cc99833065ccb19632a650c9993324644c899031e638c698d31a630c618c318630c598b31662cc598a314628c518a312624c4989312620c4188310620c398730e61cc318630c618c318530a614c2985308610c218430860cc1983306608c1182304608c0981302604c0980300600c017f2fe5fcbf97f2fc5f8bf17e2fa5f4be97d2f85f0be17c2f85ecbd97b2f65e8bd17a2f45e4bc9792f25e4bc1782f05e0bb9772ee5dcbb1762ec5d8ba9752ea5d4ba1742e85d0b99732e65ccb91722e45c8b89712e25c4b81702e05c0b796f2de5bcb716e2dc5b4b696d2da5b0b616c2d85acb596b2d45a8b516a2d25a4b49692d05a0b41672ce59cb39662cc598b29652ca594b21642c858cb19632c6588b11622c2584b09602c0580af95f2be57caf15e2bc574ae95d2b8570ae15b2b656cad15a2b4564ac9592b2560ac1582ae55cab9562ac558aa9552a8550aa1532a654ca91522a4544a89512a0540a814f29e53ca714e29a534a694c298530a594b294528a5149292524a414828e51ca394628c514a2945288510a1943286508a1141282500a014027e4fc9f13e27c4f49e93c2784ec9d93a2744e89c9392704e09b93726c4d89a93526a4d09a1332664c8991312624c09812f25e4b89712d25a4b09612b2564a8951292504a09392724c49892925248490919222444849092024047c8f11e23a4748e11b2364688d1192304608b91622c4548a91422644c891112224408790e21c4348610c2164288510921041c8390620a41082103206408811022044088090120240480900200400801001fe3fc7f8ff1fe3f87f0fe1fc3f87e8fd1fa3f47e8fc1f83f07e0fc1f63ec7d8fb1f43e87d0fa1f43e47c8f91f23e47c0f81f03e07b8f71ee3dc7b8f61ec3d87b0f51ea3d47a8f51e83d07a0f41e63cc798f31e63c8790f21e43c4788f11e23c0780f01e03c0778ef1de3bc770ee1dc3b8768ed1da3b4760ec1d83b0758eb1d63ac750ea1d43a8748e91d23a4740e81d03a0738e71ce39c730e61cc398728e51ca394720e41c8390718e31c6388710e21c4384708e11c2380700e01be37c6f8df1bc3786f0dd1ba3746e8dc1b83706d8db1b636c6d0da1b43646c8d91b23606c0d81ae35c6b8d61ac3586b0d51aa3546a0d41a834c698d31a4348690d11a2344688d01a0340678cf19e338670ce19a334668cc198330658cb196328650ca192324640c819031c638c718c318630c518a314620c418630c618c2184308608c1180300600bf17e2fc5f0be17a2f45e8bc1782ec5d8bb1742e85c8b91722e05c0b716e2dc5b0b616a2d45a0b41682cc598b21642c4588b11602c0578af15c2b8568ad1582b0560ab1562a8550a91522a0540a714e298530a514a290520a3146288510a11422805009f13e2784e89d1382704d89b1342684c89913025c4b89612c2544a09412624c490921222404808f11c2384688d11822c4588a1122244408710e2184288510820c410821022004007f0fc1f43e87c0f61e83d0790f21e03c0780f01e03b8770ee1dc3b8760ec1d83b0760ea1d43a8750ea1d03a0740e81d0398730e61cc398720e41c8390720e21c4388710e21c0380700e01bc3786f0de1bc3706e0dc1b83706d0da1b43686c0d81b03606c0d61ac3586b0d41a83506a0d41a4348690d21a0340680d019c338670ce19c330660cc198328650ca194320640c8190318630c618c310620c4188310610c2184308600c01803005f0be17c2f85e0bc1782f05d0ba1742e05c0b81702d85b0b616c2d05a0b41682c8590b21642c0580b015c2b8570ae1582b0560ac1542a8550a81502a0540a614c298520a4148290510a2144280500a01402784f09e1382704e09a1342684d0981302604b09612c2504a094124248490921202404808e11c2384608c1182284508a1102204408610c21842084108208410821002004007e0fc1f83e07c0f41e83d0780f01e03b0760ec1d03a0740e41c8380700e01b83706e0d81b03506a0d41a0340660cc198320640c8188310600c01802f05e0b81702d05a0b41602c0560ac1582a0540a41482805009c1382704c0981282504809011823046088110210420801001f03e0780f01d03a0700e01b0360680d0190320600c01702e0580b01502a0500a013024048088110200400780f01c0340680c01802c0580a0120240400800e018030050080100180300400400801002004008010020040080100200400801002004008010020040080100200400801

def approximate (x : Nat) : Nat :=
  let u := bif Nat.ble 18014398509481984 x then 4 else 0
  let v := bif Nat.ble (Nat.shiftLeft 1125899906842624 (Nat.mul 2 u)) x then Nat.add u 2 else u
  let d := bif Nat.ble (Nat.shiftLeft 281474976710656 (Nat.mul 2 v)) x then Nat.add v 1 else v
  let k := Nat.sub (Nat.shiftRight x (Nat.add 39 (Nat.mul 2 d))) 128
  let key := Nat.add (Nat.mul 384 d) k
  Nat.mod (Nat.shiftRight table (Nat.mul 11 key)) 2048

def candidate (f : Nat → Nat) (n x : Nat) :=
  let j := approximate x
  bif Nat.ble (Nat.add j 1) n && Nat.ble (f j) x then Nat.add j 1 else j

def accepted (f : Nat → Nat) (n x i : Nat) :=
  Nat.ble 1 i && (Nat.ble i n && (Nat.ble (f (Nat.sub i 1)) x &&
    (Nat.ble (Nat.add x 1) (f i) || Nat.beq i n)))

def choose (f : Nat → Nat) (n x backup : Nat) : Nat :=
  let i := candidate f n x
  if accepted f n x i then i else backup

def Correct (f : Nat → Nat) (n x i : Nat) :=
  0 < i ∧ i ≤ n ∧ f (i-1) ≤ x ∧ (x < f i ∨ i = n)

theorem choose_spec {f : Nat → Nat} {n x backup : Nat} (h : Correct f n x backup) :
    Correct f n x (choose f n x backup) := by
  simp only [choose]
  split
  · rename_i ht
    simp only [accepted,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at ht
    exact ht
  · exact h


def select (f : Nat → Nat) (n x backup : Nat) : Nat :=
  let j := approximate x
  if Nat.ble (f j) x then
    if Nat.ble (Nat.add j 1) n &&
      (Nat.beq (Nat.add j 1) n || Nat.ble (Nat.add x 1) (f (Nat.add j 1)))
    then Nat.add j 1 else backup
  else if Nat.ble 1 j && (Nat.ble j n && Nat.ble (f (Nat.sub j 1)) x) then j else backup

theorem select_spec {f : Nat → Nat} {n x backup : Nat} (h : Correct f n x backup) :
    Correct f n x (select f n x backup) := by
  simp only [select]
  generalize approximate x = j
  split
  · rename_i hu
    split
    · rename_i ht
      simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at ht
      refine ⟨Nat.succ_pos _,ht.1,?_,ht.2.symm⟩
      exact Nat.le_of_ble_eq_true hu
    · exact h
  · rename_i hu
    split
    · rename_i ht
      simp only [Bool.and_eq_true,Nat.ble_eq] at ht
      exact ⟨ht.1,ht.2.1,ht.2.2,Or.inl (Nat.lt_of_not_ge (Nat.not_le_of_not_ble_eq_true hu))⟩
    · exact h

end StairVolumes.IndexHints
end

section
namespace StairVolumes

open ReciprocalSeed ReciprocalSeed.Bridge ReciprocalStrips.Tail

def locateBand (U : Nat → Nat) (x lo : Nat) : Nat → Nat
  | 0 => lo+1
  | d+1 =>
    let mid := lo+Gauge.depthLength d
    if x < U mid then locateBand U x lo d else locateBand U x mid d

theorem locateBand_spec (U : Nat → Nat) (x lo d : Nat) (hx : U lo ≤ x) :
    let j := locateBand U x lo d
    lo < j ∧ j ≤ lo+Gauge.depthLength d ∧ U (j-1) ≤ x ∧ (x < U j ∨ j=lo+Gauge.depthLength d) := by
  induction d generalizing lo with
  | zero =>
    change lo < lo+1 ∧ lo+1 ≤ lo+1 ∧ U (lo+1-1) ≤ x ∧ (x < U (lo+1) ∨ lo+1 = lo+1)
    simpa using hx
  | succ d ih =>
    dsimp only
    rw [locateBand,Gauge.depth_double]
    split
    · rename_i hm
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih lo hx
      refine ⟨h₁,by omega,h₃,Or.inl ?_⟩
      exact h₄.elim id (fun he => he.symm ▸ hm)
    · rename_i hm
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih _ (Nat.le_of_not_gt hm)
      refine ⟨by omega,by omega,h₃,?_⟩
      rw [← Nat.add_assoc]
      exact h₄

structure Axis where
  bound : Nat → Nat
  table : Nat → Nat

namespace Axis

def depth : Nat := 10
def count := Gauge.depthLength depth

def lowCap (q : Axis) (i : Nat) :=
  if 125000000*q.bound (i-1)*10000 ≤ 49*quantum then 8984 else 92210

def limit (q : Axis) (i : Nat) := 60*quantum*q.lowCap i/100000

def Valid (q : Axis) :=
  q.bound 0 = 0 ∧ Monotone q.bound ∧ Cubic.cut 20 < q.bound count ∧
    ∀ i, 0 < i → i ≤ count → 6*q.table i ≤ q.limit i

def find (q : Axis) (x : Nat) :=
  IndexHints.select q.bound count x (locateBand q.bound x 0 depth)

def cell (q : Axis) (i : Nat) := q.find (Cubic.cut (i+20))

def notice (q : Axis) (a : Levy) : Notice :=
  let u := q.find a.hi
  ⟨a,u,if a.lo=0 then 0 else min u (q.find (21*a.lo/22)-1)⟩

def notices (q : Axis) (u : Ledger) := u.levies.map q.notice

def signals (q : Axis) (u : Ledger) := receipt (q.notices u)

def meets (_q : Axis) (i : Nat) := 60*quantum*tariff (i+18500)/100000

def gauge (q : Axis) : Gauge :=
  ⟨Cubic.cut,Cubic.resolution,20,18519,fun i => q.meets i - 6*q.table (q.cell i)⟩

variable {q : Axis}

theorem find_spec (h : q.Valid) (x : Nat) :
    0 < q.find x ∧ q.find x ≤ count ∧ q.bound (q.find x - 1) ≤ x ∧
    (x < q.bound (q.find x) ∨ q.find x = count) := by
  have ht := locateBand_spec q.bound x 0 depth (by rw [h.1]; exact Nat.zero_le _)
  apply IndexHints.select_spec (backup:=locateBand q.bound x 0 depth) (f:=q.bound) (n:=count) (x:=x)
  simpa only [IndexHints.Correct,count,Nat.zero_add] using ht

theorem notice_valid (h : q.Valid) (a : Levy) : (q.notice a).valid q.bound count := by
  have hw := find_spec h a.hi
  refine ⟨hw.2.1,?_,hw.2.2.2.symm,?_⟩
  · simp only [notice]
    split
    · exact Nat.zero_le _
    · exact min_le_left _ _
  · by_cases ha : a.lo=0
    · left
      simp [ha,notice]
    · exact Or.inr (Nat.pos_of_ne_zero ha)

theorem compliant (h : q.Valid) (u : Ledger) : Compliant (q.notices u) q.bound count := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact notice_valid h b

theorem cell_spec (h : q.Valid) (i : Nat) :
    0 < q.cell i ∧ q.cell i ≤ count ∧ q.bound (q.cell i - 1) ≤ Cubic.cut (i+20) ∧
      Cubic.cut (i+20) < q.bound (q.cell i) := by
  have hw := find_spec h (Cubic.cut (i+20))
  refine ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.elim id ?_⟩
  intro he
  rw [cell,he]
  exact (Cubic.cut_falling 20 (i+20) (by omega)).trans_lt h.2.2.1

theorem cell_metric (h : q.Valid) (i : Nat) :
    (q.bound (q.cell i - 1):ℝ) ≤ metric (i+18500) ∧
    metric (i+18500) ≤ q.bound (q.cell i) := by
  have ht := ReciprocalSeed.Bridge.cut_bounds (i+20)
  rw [show i+20+18500 = i+18500+20 by omega] at ht
  have hm := (cell_spec h i).2.2
  have hs : (Cubic.cut (i+20):ℝ)+1 ≤ q.bound (q.cell i) := by exact_mod_cast hm.2
  exact ⟨(Nat.cast_le.mpr hm.1).trans ht.1,ht.2.le.trans hs⟩

theorem cap_le (h : q.Valid) (i : Nat) : q.lowCap (q.cell i) ≤ tariff (i+18500) := by
  by_cases hi : 108900 ≤ i+18500
  · have hv : Y (i+18500) ≤ 49/10000 :=
      (Y_down hi).trans (by norm_num [Y,scale,level,B,lower])
    have hm := (cell_metric h i).1
    have hs : (125000000:ℝ)*(q.bound (q.cell i - 1):ℝ)*10000 ≤ 49*quantum := by
      unfold Y scale at hv
      unfold metric at hm
      have hz := mul_le_mul_of_nonneg_left hv quantum_pos.le
      linarith only [hz,hm]
    have hc : 125000000*q.bound (q.cell i-1)*10000 ≤ 49*quantum := by exact_mod_cast hs
    rw [lowCap,tariff,ite_eq_left hc,ite_eq_left hi]
  · unfold lowCap tariff
    split_ifs <;> omega

theorem paid_room (h : q.Valid) (i : Nat) : 6*q.table (q.cell i) ≤ q.meets i := by
  have hh := cell_spec h i
  exact (h.2.2.2 _ hh.1 hh.2.1).trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (cap_le h i)))

end Axis
end StairVolumes
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail

def Site.room (u : Site) : Bool :=
  decide (896*59*quantum ≤ 1000000000*u.w.lo ∧
    1000000000*u.w.hi ≤ 902*59*quantum ∧ 0 < u.h.lo ∧
    1000*125000000*(u.w.hi*u.h.hi) ≤ 352*quantum^2)

def Reserve (d : Shape) : Prop :=
  896/1000000000 ≤ d.w/59 ∧ d.w/59 ≤ 902/1000000000 ∧
  0 < d.h ∧ d.area ≤ (352/1000)/scale

variable {u : Site} {d : Shape}

theorem Site.bounds.reserved (hb : u.bounds d) (h : u.room = true) : Reserve d := by
  simp only [room,decide_eq_true_eq] at h
  obtain ⟨hl,hu,hy,ha⟩ := h
  have hl' : 896*59*(quantum:ℝ) ≤ 1000000000*u.w.lo := by exact_mod_cast hl
  have hu' : 1000000000*(u.w.hi:ℝ) ≤ 902*59*quantum := by exact_mod_cast hu
  have ha' : 1000*scale*((u.w.hi:ℝ)*u.h.hi) ≤ 352*(quantum:ℝ)^2 := by
    unfold scale
    exact_mod_cast ha
  have hy' := pos_of_mul_pos_right
    ((Nat.cast_pos (α:=ℝ) |>.mpr hy).trans_le hb.2.1) quantum_pos.le
  refine ⟨?_,?_,hy',?_⟩
  · apply le_of_mul_le_mul_left _ quantum_pos
    linarith only [hl',hb.1.1]
  · apply le_of_mul_le_mul_left _ quantum_pos
    linarith only [hu',hb.1.2]
  · have hxy := mul_le_mul hb.1.2 hb.2.2 (mul_pos quantum_pos hy').le (Nat.cast_nonneg _)
    have hs := mul_le_mul_of_nonneg_left hxy
      (show 0 ≤ 1000*scale by have := scale_pos; positivity)
    rw [le_div_iff₀ scale_pos,Shape.area]
    apply le_of_mul_le_mul_left _ (pow_pos quantum_pos 2)
    linarith only [hs,ha']

theorem Site.valid.reserved (hb : u.valid d) (h : u.room = true) :
    ∃ b, Refit [d] [b] ∧ Reserve b := by
  rcases hb with hb|hb
  · exact ⟨d,Refit.refl _,hb.reserved h⟩
  · exact ⟨d.flip,Refit.flip d (below_zero hb.2.1) (below_zero hb.1.1),hb.reserved h⟩

def ReadySeed : Prop :=
  ∃ d : Shape, ∃ rs es : List Shape,
    Pack unitBoard (run 1 125000005 ++ d::(rs++es)) ∧
    mass (d::(rs++es)) = 1/(125000006:ℝ) ∧ Reserve d ∧
    RegularList rs ∧ RegularList es ∧
    ∀ k ≥ base, (rs.map (ordinaryCost k)).sum + (es.map (ends k)).sum ≤
      oldLimit k + 352/100000

end ReciprocalSeed.Bridge
end

section
namespace StairVolumes.Axis

open ReciprocalSeed ReciprocalSeed.Bridge ReciprocalStrips.Tail

def readback (q : Axis) (v prior : Nat) : Nat → Bool
  | 0 => true
  | j+1 =>
    let stock := clip (skip v (j+1)) 1 + prior
    decide (estimate (digit stock) (q.bound (j+1)) ≤ q.table (j+1)) && readback q v stock j

variable {q : Axis} {u : Ledger}

theorem bounded (h : q.Valid) (u : Ledger) :
    ∀ a ∈ q.signals u, a.index / 2 < count+1 := by
  intro a ha
  obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp ha
  have hh := compliant h u b hb
  obtain ⟨he,hl,_⟩ := hh
  simp only [Notice.hits,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · simp only [Notice.receive]
    omega
  · unfold Notice.lower
    split <;> simp only <;> omega

theorem readback_spec (h : q.Valid) (hc : cost (q.signals u) < cellBase)
    {prior n : Nat} (hn : n ≤ count) (ht : Totals (q.signals u) (n+1) prior)
    (hr : q.readback (encoded (q.signals u)) prior n = true) :
    ∀ j, 0 < j → j ≤ n → ∀ x : ℝ, (q.bound (j-1):ℝ) ≤ x → x ≤ q.bound j →
      paid (q.notices u) x ≤ (q.table j:ℝ) := by
  induction n generalizing prior with
  | zero => intro j hj he; omega
  | succ n ih =>
    simp only [readback,Bool.and_eq_true,decide_eq_true_eq] at hr
    have hv := (Slice.of_report hc ((n+1)+1)).split.2
    rw [Nat.zero_add] at hv
    have ha := ht.advance hc hv
    intro j hj he x hl hu
    rcases Nat.eq_or_lt_of_le he with rfl|he
    · exact (paid_le_decoded (compliant h u) h.2.1 hj hn hl hu ha).trans
        (Nat.cast_le.mpr hr.1)
    · exact ih (by omega) ha hr.2 j hj (by omega) x hl hu

theorem fee_bound (h : q.Valid) (hc : cost (q.signals u) < cellBase)
    (hr : q.readback (encoded (q.signals u)) 0 count = true) (i : Nat) :
    u.fees (i+18500) ≤ (q.table (q.cell i):ℝ) := by
  have hi := cell_spec h i
  have hm := cell_metric h i
  have he := readback_spec h hc le_rfl (Totals.head (bounded h u)) hr
    _ hi.1 hi.2.1 _ hm.1 hm.2
  simpa only [Ledger.fees,paid,notices,List.map_map,Function.comp_def,notice] using he

theorem index_bound (h : q.Valid) (hg : u.genuine)
    (hc : cost (Cubic.spikesOf u.spans) < cellBase)
    {p : Meter} (ht : q.gauge.Tracks (encoded (Cubic.spikesOf u.spans)) Cubic.size 0 p)
    (i : Nat) :
    Cubic.due u.spans i*(i+18519) + 6*q.table (q.cell i) ≤ q.meets i := by
  have hv : StairVolumes.Valid (u.spans.map Cubic.encode) Cubic.cut Cubic.size := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact Cubic.encode_valid (hg b hb)
  have hs : q.gauge.Safe (u.spans.map Cubic.encode) Cubic.size :=
    ⟨Cubic.cut_falling,show 0 < Cubic.resolution by decide,hv,hc⟩
  have hh := (ht _ hs rfl).2 i (Nat.zero_le i)
  have hh' : Cubic.due u.spans i*(i+18519) ≤ q.meets i - 6*q.table (q.cell i) := by
    simpa only [Gauge.Good,gauge,totalCharge,Cubic.due,List.map_map,Function.comp_def,
      Cubic.encode] using hh
  have hm := paid_room h i
  exact (Nat.add_le_add_right hh' _).trans_eq (Nat.sub_add_cancel hm)

structure Checked (q : Axis) (u : Ledger) : Prop where
  valid : q.Valid
  signalCost : cost (q.signals u) < cellBase
  signalRead : q.readback (encoded (q.signals u)) 0 count = true
  spikeCost : cost (Cubic.spikesOf u.spans) < cellBase
  tracked : ∃ p, q.gauge.Tracks (encoded (Cubic.spikesOf u.spans)) Cubic.size 0 p

theorem Checked.covers (h : q.Checked u) (hg : u.genuine) : u.covered := by
  obtain ⟨p,hp⟩ := h.tracked
  intro i
  have he := fee_bound h.valid h.signalCost h.signalRead i
  have hf := index_bound h.valid hg h.spikeCost hp i
  have hh := (Nat.le_div_iff_mul_le (show 0 < 100000 by decide)).mp hf
  have ht : ((Cubic.due u.spans i:ℝ)*((i:ℝ)+18519) +
      6*(q.table (q.cell i):ℝ))*100000 ≤ 60*(quantum:ℝ)*tariff (i+18500) := by
    exact_mod_cast hh
  rw [tariff_eq]
  linarith only [ht,he]

end StairVolumes.Axis
end

section
namespace StairVolumes.Axis

def packed (v w : Nat) : Axis :=
  ⟨fun i => digit v (min count i),
    fun i => (w >>> (96*i)) % (1 <<< 96)⟩

def fields (q : Axis) : Nat → Bool
  | 0 => true
  | i+1 =>
    decide (q.bound i ≤ q.bound (i+1) ∧ 6*q.table (i+1) ≤ q.limit (i+1)) && fields q i

def cert (q : Axis) :=
  decide (q.bound 0 = 0 ∧ Cubic.cut 20 < q.bound count) && fields q count

theorem fields_spec {q : Axis} {n : Nat} (h : q.fields n = true) (i : Nat)
    (hi : 0 < i) (hn : i ≤ n) :
    q.bound (i-1) ≤ q.bound i ∧ 6*q.table i ≤ q.limit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fields,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : i=n+1
    · subst i
      exact h.1
    · exact ih h.2 (by omega)

theorem packed_monotone {v w : Nat} (h : fields (packed v w) count = true) :
    Monotone (packed v w).bound := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases he : n+1 ≤ count
  · exact (fields_spec h (n+1) (Nat.succ_pos _) he).1
  · simp only [packed,min_eq_left (show count ≤ n by omega),min_eq_left (show count ≤ n+1 by omega),
      le_refl]

theorem packed_valid {v w : Nat} (h : (packed v w).cert = true) : (packed v w).Valid := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,packed_monotone h.2,h.1.2,fun i hi hn => (fields_spec h.2 i hi hn).2⟩

end StairVolumes.Axis
end

section
namespace StairVolumes

open ReciprocalSeed.Bridge

structure Audit where
  normal : Nat
  aux : Nat
  total : Nat

namespace Audit

def zero : Audit := ⟨0,0,0⟩

def plus (x y : Audit) : Audit :=
  ⟨x.normal+y.normal,x.aux+y.aux,x.total+y.total⟩

def span := 384*1025
def radix := 1 <<< span

def pack (r : Audit) : Nat :=
  if r.total < cellBase ∧ r.aux < radix then
    (((r.normal <<< span)+r.aux) <<< 64) + r.total + 1
  else 0

def unpack (m : Nat) : Audit :=
  let n := m-1
  let u := n >>> 64
  ⟨u >>> span,u % radix,n % cellBase⟩

theorem unpack_spec {r : Audit} (h : 0 < r.pack) :
    unpack r.pack = r ∧ r.total < cellBase := by
  unfold pack at h ⊢
  split
  · rename_i ha
    have hb : 0 < radix := by unfold radix; rw [Nat.shiftLeft_eq,Nat.one_mul]; exact pow_pos (by decide) _
    have e : radix = 2^span := by rw [radix,Nat.shiftLeft_eq,Nat.one_mul]
    simp only [unpack,Nat.add_sub_cancel,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
      ← cell_value,← e]
    have hf (a b m : Nat) (hm : 0 < m) (hb : b < m) : (a*m+b)/m = a := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hb,Nat.zero_add]
    rw [hf _ _ _ cell_pos ha.1,hf _ _ _ hb ha.2]
    rw [Nat.mul_add_mod_of_lt ha.2,Nat.mul_add_mod_of_lt ha.1]
    exact ⟨rfl,ha.1⟩
  · rename_i hn
    rw [ite_eq_right hn] at h
    omega

end Audit

namespace Axis

def digest (q : Axis) (u : Ledger) : Audit :=
  let r := Cubic.spikesOf u.spans
  let s := q.signals u
  ⟨encoded r,encoded s,cost r+cost s⟩

theorem digest_combine (q : Axis) (u v : Ledger) :
    q.digest (u.combine v) = (q.digest u).plus (q.digest v) := by
  simp only [digest,Ledger.combine,Cubic.spikesOf,signals,notices,spikes,receipt,
    Audit.plus,cost,encoded,List.map_append,List.flatMap_append,List.sum_append]
  congr 1
  omega

def summation (hs : List Hit) (d : Nat) : Nat × Nat :=
  (scan ⟨.zero,0⟩ d hs).read d

theorem summation_spec (hs : List Hit) (d : Nat) : summation hs d = report hs := by
  rw [summation,scan_correct]
  have hz : flatten .zero d = 0 := by cases d <;> rfl
  simp only [Processor.read,hz,merge,Nat.zero_add]

def compute (q : Axis) (u : Ledger) : Audit :=
  let v := summation (Cubic.spikesOf u.spans) 11
  let w := summation (q.signals u) 4
  ⟨v.1,w.1,v.2+w.2⟩

theorem compute_spec (q : Axis) (u : Ledger) : q.compute u = q.digest u := by
  rw [compute,summation_spec,summation_spec]
  rfl

def certify (q : Axis) (mask : Nat) (ts : List Ticket) :=
  match classifyAll mask ts with
  | none => 0
  | some u => (q.compute u).pack

def Supports (q : Axis) (ts : List Ticket) (p : Audit) : Prop :=
  ∀ ds, Displays ts ds → ∃ u, Fulfilled ds u ∧ u.genuine ∧ q.digest u = p

theorem certifying {q : Axis} {m mask : Nat} {ts : List Ticket}
    (h : q.certify mask ts = m) (hm : 0 < m) :
    q.Supports ts (Audit.unpack m) := by
  intro ds hd
  unfold certify at h
  split at h
  · omega
  · rename_i u hu
    obtain ⟨hx,hb⟩ := classifyAll_spec hd hu
    subst m
    exact ⟨u,hx,hb,(q.compute_spec u).symm.trans (Audit.unpack_spec hm).1.symm⟩

theorem Supports.append {q : Axis} {ts us : List Ticket} {v w : Audit}
    (h : q.Supports ts v) (g : q.Supports us w) :
    q.Supports (ts++us) (v.plus w) := by
  intro ds hd
  obtain ⟨xs,ys,hx,hy,rfl⟩ := hd.divide
  obtain ⟨p,hp,hg,rfl⟩ := h xs hx
  obtain ⟨r,hr,hh,rfl⟩ := g ys hy
  exact ⟨p.combine r,hp.append hr,hg.combine hh,q.digest_combine p r⟩

def Assessed (q : Axis) (u : Audit) :=
  q.Valid ∧ u.total < cellBase ∧ q.readback u.aux 0 count = true ∧
  ∃ p, q.gauge.Tracks u.normal Cubic.size 0 p

theorem Assessed.checked {q : Axis} {u : Ledger}
    (h : q.Assessed (q.digest u)) : q.Checked u := by
  obtain ⟨hv,hc,hr,ht⟩ := h
  change cost (Cubic.spikesOf u.spans)+cost (q.signals u) < cellBase at hc
  exact ⟨hv,(Nat.le_add_left _ _).trans_lt hc,hr,(Nat.le_add_right _ _).trans_lt hc,ht⟩

end Axis
end StairVolumes
end

section
namespace ReciprocalSeed.Bridge

open ReciprocalStrips.Tail StairVolumes

theorem Refit.before {xs ys : List Shape} {n : Nat} (h : Refit xs ys)
    (hp : Pack unitBoard (run 1 n ++ xs))
    (hm : mass (run 1 n ++ xs) = unitBoard.area) :
    Pack unitBoard (run 1 n ++ ys) ∧ mass ys = 1/(1+(n:ℝ)) := by
  refine ⟨?_,?_⟩
  · exact (h.use (hp.perm List.perm_append_comm)).perm List.perm_append_comm
  · rw [mass_append,run,mass_span (by decide)] at hm
    norm_num [unitBoard,Shape.area] at hm
    rw [h.equal,one_div]
    linarith only [hm]

theorem ready_from {ss : List Shape} {ts : List Ticket} {v : Site}
    {q : Axis} {p : Audit}
    (hx : Exhibit unitBoard (ss ++ run 1 125000005) (ts ++ [.box v]))
    (hr : v.room = true)
    (hs : ∃ fs, Refit ss fs ∧ RegularList fs ∧ ∀ k, (fs.map (ends k)).sum ≤ 352/100000)
    (ha : q.Supports ts p) (hc : q.Assessed p) : ReadySeed := by
  obtain ⟨fs,hfit,hreg,hcost⟩ := hs
  obtain ⟨ds,hd,hpack,hm⟩ := hx.perm_free List.perm_append_comm
  obtain ⟨bs,xs,hb,ht,rfl⟩ := hd.extract
  obtain ⟨b,rfl,hb⟩ := hb
  obtain ⟨d,hb',hdr⟩ := hb.reserved hr
  obtain ⟨u,hu,hg,rfl⟩ := ha xs ht
  obtain ⟨rs,es,hre,hrs,hes,hfees⟩ := hu.apply (hc.checked.covers hg)
  have h : Refit (ss ++ ([b]++xs)) (d::(rs++(es++fs))) := by
    have h₁ := (hb'.append hre).append hfit
    simp only [List.cons_append,List.append_assoc] at h₁
    exact (Refit.of_perm List.perm_append_comm).trans h₁
  have e := exchange ss (run 1 125000005) ([b]++xs)
  obtain ⟨hp,hm'⟩ := h.before (hpack.perm e) ((mass_perm e).symm.trans hm)
  refine ⟨d,rs,es++fs,hp,?_,hdr,hrs,hes.append hreg,fun k hk => ?_⟩
  · rw [hm']
    norm_num
  · rw [List.map_append,List.sum_append,← add_assoc]
    exact add_le_add (hfees k hk) (hcost k)

namespace Tape

theorem fullSeed {t : Tape} {gs : List Nat} {legs : List Leg} {n start i : Nat}
    {q : Axis} {p : Audit}
    (hb : t.ready (source grids rows) gs n start i = true)
    (hc : t.finished n (t.origins (source grids rows) gs) 0 i legs)
    (ha : t.label 0 = 71495) (hz : t.label n = 125000006) (hk : Tape.count gs legs = n)
    (hr : (t.last (source grids rows) gs).room = true)
    (hs : t.fiberOK (padsOf gs) = true)
    (hv : q.Supports (t.leftoverTickets n (t.origins (source grids rows) gs) 0 i legs) p)
    (hu : q.Assessed p) : ReadySeed :=
  ready_from (fullExact (stop:=125000005) hb hc ha hz hk) hr (seams hs) hv hu

end Tape
end ReciprocalSeed.Bridge
end

section
namespace StairVolumes.Sparse

def pair (bits low high : Nat) := low + (high <<< bits)

def front (bits v : Nat) := v % (1 <<< bits)
def tail (bits v : Nat) := v >>> bits

theorem front_pair {bits low : Nat} (high : Nat) (h : low < 1 <<< bits) :
    front bits (pair bits low high) = low := by
  rw [front,pair,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt]
  simpa only [Nat.shiftLeft_eq,Nat.one_mul] using h

theorem tail_pair {bits low : Nat} (high : Nat) (h : low < 1 <<< bits) :
    tail bits (pair bits low high) = high := by
  rw [tail,pair,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _
    (pow_pos (by decide) _),Nat.div_eq_of_lt,Nat.zero_add]
  simpa only [Nat.shiftLeft_eq,Nat.one_mul] using h

def hit (x : Hit) :=
  pair 18 x.index (pair 64 x.slope (pair 64 x.moment x.intercept))

def read (v : Nat) : Hit :=
  let f := tail 18 v
  let g := tail 64 f
  ⟨front 18 v,front 64 f,front 64 g,tail 64 g⟩

def store : List Hit → Nat
  | [] => 1
  | x::xs =>
    let p := store xs
    if 0 < p ∧ x.index < 1 <<< 18 ∧ x.slope < 1 <<< 64 ∧
        x.moment < 1 <<< 64 ∧ hit x < 1 <<< 210 then pair 210 (hit x) p else 0

def load (v : Nat) : Nat → List Hit
  | 0 => []
  | n+1 => read (front 210 v) :: load (tail 210 v) n

theorem store_ok {xs : List Hit} (h : 0 < store xs) :
    load (store xs) xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [store] at h ⊢
    split at h
    · rename_i he
      obtain ⟨hp,hi,hs,hm,hv⟩ := he
      rw [ite_eq_left ⟨hp,hi,hs,hm,hv⟩,List.length_cons,load,
        front_pair _ hv,tail_pair _ hv,ih hp]
      simp only [read,hit,tail_pair _ hi,front_pair _ hi,tail_pair _ hs,
        front_pair _ hs,tail_pair _ hm,front_pair _ hm]
    · contradiction

structure Log where
  normal : List Hit
  aux : List Hit

def Log.ofLedger (q : Axis) (u : ReciprocalSeed.Bridge.Ledger) : Log :=
  ⟨Cubic.spikesOf u.spans,q.signals u⟩

def Log.costed (r : Log) : Audit :=
  let x := Axis.summation r.normal 11
  let y := Axis.summation r.aux 4
  ⟨x.1,y.1,x.2+y.2⟩

theorem Log.spec (q : Axis) (u : ReciprocalSeed.Bridge.Ledger) :
    (ofLedger q u).costed = q.digest u :=
  Axis.compute_spec q u

def Log.pack (r : Log) :=
  let code := store (r.normal ++ r.aux)
  if 0 < code ∧ r.normal.length < 65536 ∧ r.aux.length < 65536 then
    pair 16 r.normal.length (pair 16 r.aux.length code)
  else 0

def decode (u : Nat) : Log :=
  let n := front 16 u
  let p := tail 16 u
  let xs := load (tail 16 p) (n+front 16 p)
  ⟨xs.take n,xs.drop n⟩

theorem Log.readback {r : Log} (h : 0 < r.pack) :
    decode r.pack = r := by
  simp only [pack] at h ⊢
  split
  · rename_i he
    obtain ⟨hp,hn,hm⟩ := he
    change r.normal.length < 1 <<< 16 at hn
    change r.aux.length < 1 <<< 16 at hm
    simp only [decode,tail_pair _ hn,front_pair _ hn,tail_pair _ hm,front_pair _ hm,
      ← List.length_append,store_ok hp,List.take_left,List.drop_left]
  · rename_i hn
    rw [ite_eq_right hn] at h
    contradiction

end StairVolumes.Sparse
end

section
namespace StairVolumes

open ReciprocalSeed.Bridge

namespace Sparse

def Log.empty : Log := ⟨[],[]⟩

def Log.join (x y : Log) : Log := ⟨x.normal++y.normal,x.aux++y.aux⟩

theorem Log.join_costed (x y : Log) :
    (x.join y).costed = x.costed.plus y.costed := by
  simp only [costed,join,Axis.summation_spec,report,encoded,cost,Audit.plus,
    List.map_append,List.sum_append]
  congr 1
  omega

def batch : List Nat → Log
  | [] => .empty
  | m::ms => (decode m).join (batch ms)

theorem batch_append (ms ns : List Nat) :
    (batch (ms++ns)).costed = (batch ms).costed.plus (batch ns).costed := by
  induction ms with
  | nil =>
    simp only [List.nil_append,batch,Log.empty,Log.costed,Axis.summation_spec,report,
      encoded,cost,List.map_nil,List.sum_nil,Audit.plus,Nat.zero_add]
  | cons m ms ih =>
    rw [List.cons_append,batch,Log.join_costed,ih,batch,Log.join_costed]
    simp only [Audit.plus,Nat.add_assoc]

theorem batch_one (m : Nat) : (batch [m]).costed = (decode m).costed := by
  rw [batch,Log.join_costed]
  simp only [batch,Log.empty,Log.costed,Axis.summation_spec,report,encoded,cost,List.map_nil,
    List.sum_nil,Audit.plus,Nat.add_zero]

end Sparse

namespace Axis

open Sparse

def record (q : Axis) (mask : Nat) (ts : List Ticket) :=
  match classifyAll mask ts with
  | none => 0
  | some u => (Log.ofLedger q u).pack

def Records (q : Axis) (ts : List Ticket) (ms : List Nat) :=
  q.Supports ts (batch ms).costed

variable {q : Axis} {m mask : Nat} {ts us : List Ticket} {xs ys : List Nat}

theorem recorded (h : q.record mask ts = m) (hm : 0 < m) : q.Records ts [m] := by
  unfold Records
  rw [batch_one]
  unfold record at h
  split at h
  · omega
  · rename_i u hu
    subst m
    rw [Log.readback hm,Log.spec]
    intro ds hd
    obtain ⟨hf,hg⟩ := classifyAll_spec hd hu
    exact ⟨u,hf,hg,rfl⟩

theorem Records.append (h : q.Records ts xs) (g : q.Records us ys) :
    q.Records (ts++us) (xs++ys) := by
  rw [Records,batch_append]
  exact Supports.append h g

theorem Records.nil (q : Axis) : q.Records [] [] := by
  intro ds hd
  obtain ⟨bs,hb,rfl⟩ := hd
  cases hb
  refine ⟨.empty,.nil,.empty,?_⟩
  simp [batch,Log.empty,Log.costed,Axis.summation_spec,digest,Ledger.empty,
    Cubic.spikesOf,signals,notices,spikes,receipt,cost,encoded,report]

theorem Records.finalize (h : q.Records ts xs) (he : (batch xs).costed.pack = m)
    (hm : 0 < m) : q.Supports ts (Audit.unpack m) := by
  subst m
  rw [(Audit.unpack_spec hm).1]
  exact h

end Axis
end StairVolumes
end

section
namespace ReciprocalSeed.Bridge.Spool

open StairVolumes.Sparse

def word : Ticket → Nat
  | .box u => pair 2 0 (pair 88 u.w.lo (pair 88 u.w.hi (pair 88 u.h.lo u.h.hi)))
  | .panel a c r H => pair 2 (if r = 1 then 1 else 2)
      (pair 88 a (pair 88 c (pair 88 H.lo H.hi)))

def small : Ticket → Bool
  | .box u => decide (u.w.lo < quantum ∧ u.w.hi < quantum ∧ u.h.lo < quantum)
  | .panel a c r H => decide (a < quantum ∧ c < quantum ∧ H.lo < quantum ∧ (r = 1 ∨ r = 6))

def token (v : Nat) : Ticket :=
  let g := front 2 v
  let x := tail 2 v
  let y := tail 88 x
  let z := tail 88 y
  let h : Interval := ⟨front 88 z,tail 88 z⟩
  if g = 0 then .box ⟨⟨front 88 x,front 88 y⟩,h⟩
  else .panel (front 88 x) (front 88 y) (if g=1 then 1 else 6) h

theorem token_word {t : Ticket} (h : small t = true) : token (word t) = t := by
  cases t with
  | box u =>
    rw [small] at h
    have hh' := of_decide_eq_true h
    simp only [quantum] at hh'
    obtain ⟨hx,hy,hz⟩ := hh'
    have hh : 0 < 1 <<< 2 := by decide
    simp only [token,word,tail_pair _ hh,front_pair _ hh,tail_pair _ hx,front_pair _ hx,
      tail_pair _ hy,front_pair _ hy,tail_pair _ hz,front_pair _ hz,ite_true]
  | panel a c r H =>
    rw [small] at h
    have hh' := of_decide_eq_true h
    simp only [quantum] at hh'
    obtain ⟨hx,hy,hz,hg⟩ := hh'
    have hh : (if r = 1 then 1 else 2) < 1 <<< 2 := by split <;> decide
    simp only [token,word,tail_pair _ hh,front_pair _ hh,tail_pair _ hx,front_pair _ hx,
      tail_pair _ hy,front_pair _ hy,tail_pair _ hz,front_pair _ hz]
    rcases hg with rfl|rfl <;> rfl

def write : List Ticket → Nat
  | [] => 1
  | t::ts =>
    let s := write ts
    if 0 < s ∧ small t = true ∧ word t < 1 <<< 354 then pair 354 (word t) s else 0

def read (v : Nat) : Nat → List Ticket
  | 0 => []
  | n+1 => token (front 354 v) :: read (tail 354 v) n

theorem roundtrip {ts : List Ticket} (h : 0 < write ts) :
    read (write ts) ts.length = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [write] at h ⊢
    split at h
    · rename_i he
      obtain ⟨hp,ht,hv⟩ := he
      rw [ite_eq_left ⟨hp,ht,hv⟩,List.length_cons,read,front_pair _ hv,tail_pair _ hv,
        token_word ht,ih hp]
    · contradiction

def save (q : Queue) :=
  let v := write (q.todo++q.closed)
  if 0 < v ∧ q.todo.length < 65536 ∧ q.closed.length < 65536 then
    pair 16 q.todo.length (pair 16 q.closed.length v)
  else 0

def restore (v : Nat) : Queue :=
  let k := front 16 v
  let t := tail 16 v
  let ws := read (tail 16 t) (k+front 16 t)
  ⟨ws.take k,ws.drop k⟩

theorem restore_save {q : Queue} (h : 0 < save q) :
    restore (save q) = q := by
  simp only [save] at h ⊢
  by_cases he : 0 < write (q.todo++q.closed) ∧ q.todo.length < 65536 ∧ q.closed.length < 65536
  · rw [ite_eq_left he]
    obtain ⟨hp,hn,hm⟩ := he
    change q.todo.length < 1 <<< 16 at hn
    change q.closed.length < 1 <<< 16 at hm
    simp only [restore,tail_pair _ hn,front_pair _ hn,tail_pair _ hm,front_pair _ hm,
      ← List.length_append,roundtrip hp,List.take_left,List.drop_left]
  · rw [ite_eq_right he] at h
    contradiction

end ReciprocalSeed.Bridge.Spool
end

section
namespace ReciprocalSeed.Bridge

def Queue.defer (q : Queue) (ts : List Ticket) : Queue := ⟨q.todo,q.closed++ts⟩

def Queue.reset (q : Queue) : Queue := ⟨q.todo,[]⟩

theorem Queue.reset_defer (q : Queue) : q.reset.defer q.closed = q := rfl

theorem Queue.defer_tickets (q : Queue) (ts : List Ticket) :
    (q.defer ts).tickets = q.tickets ++ ts := by
  rw [defer,tickets,tickets,List.append_assoc]

theorem draw_defer {skip : Nat} {closed todo : List Ticket} {u : Site} {q : Queue}
    (h : draw skip closed todo = some (u,q)) (ts : List Ticket) :
    draw skip (closed++ts) todo = some (u,q.defer ts) := by
  induction todo generalizing closed skip with
  | nil => contradiction
  | cons t xs ih =>
    cases t with
    | box v =>
      rw [draw] at h ⊢
      split at h
      · rename_i he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [ite_eq_left he]
        rfl
      · rename_i he
        rw [ite_eq_right he]
        exact ih h
    | panel a c r H =>
      rw [draw] at h ⊢
      split at h
      · rename_i he
        dsimp only at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [ite_eq_left he]
        by_cases h₀ : skip = 0
        · simp only [ite_eq_left h₀,Queue.defer]
        · simp only [ite_eq_right h₀,Queue.defer,List.cons_append]
      · rename_i he
        rw [ite_eq_right he]
        exact ih h

theorem cut_defer {u : Site} {a c : Nat} {q v : Queue}
    (h : cut u a c q = some v) (ts : List Ticket) :
    cut u a c (q.defer ts) = some (v.defer ts) := by
  simp only [cut] at h ⊢
  split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    rw [ite_eq_left he]
    rfl
  · contradiction

theorem step_defer {q v : Queue} {a c skip : Nat} (h : step q a c skip = some v)
    (ts : List Ticket) : step (q.defer ts) a c skip = some (v.defer ts) := by
  unfold step at h ⊢
  split at h
  · contradiction
  · rename_i u q' he
    rw [Queue.defer,draw_defer he ts]
    exact cut_defer h ts

namespace Tape

variable {t : Tape} {n i j k l m : Nat} {q q' q'' : Queue}

theorem pulse_defer (h : t.pulse n i q m = some (j,q')) (ts : List Ticket) :
    t.pulse n i (q.defer ts) m = some (j,q'.defer ts) := by
  induction m generalizing i q with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | succ m ih =>
    rw [pulse] at h ⊢
    split at h
    · rename_i hi
      split at h
      · contradiction
      · rename_i u he
        rw [ite_eq_left hi,step_defer he ts]
        exact ih h
    · contradiction

theorem pulse_join (h : t.pulse n i q m = some (j,q')) (g : t.pulse n j q' l = some (k,q'')) :
    t.pulse n i q (m+l) = some (k,q'') := by
  induction m generalizing i q with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rwa [Nat.zero_add]
  | succ m ih =>
    rw [Nat.succ_add,pulse]
    rw [pulse] at h
    split at h
    · rename_i hi
      split at h
      · contradiction
      · rename_i u he
        rw [ite_eq_left hi]
        exact ih h
    · contradiction

end Tape
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open StairVolumes StairVolumes.Sparse

namespace Spool

def span (n : Nat) := 354*n+1

def deliver (todo : List Ticket) (log : Nat) :=
  let n := todo.length
  let u := write todo
  if 0 < log ∧ n < 65536 ∧ 0 < u ∧ u < 1 <<< span n then
    pair 16 n (pair (span n) u log)
  else 0

def pending (v : Nat) : Queue :=
  let n := front 16 v
  ⟨read (front (span n) (tail 16 v)) n,[]⟩

def receipt (v : Nat) := tail (span (front 16 v)) (tail 16 v)

theorem deliver_ok {ts : List Ticket} {m : Nat} (h : 0 < deliver ts m) :
    0 < m ∧ pending (deliver ts m) = ⟨ts,[]⟩ ∧ receipt (deliver ts m) = m := by
  simp only [deliver] at h ⊢
  split
  · rename_i he
    obtain ⟨hp,hn,hs,hv⟩ := he
    change ts.length < 1 <<< 16 at hn
    simp only [pending,receipt,front_pair _ hn,tail_pair _ hn,front_pair _ hv,
      tail_pair _ hv,roundtrip hs,true_and,hp]
  · rename_i he
    rw [ite_eq_right he] at h
    contradiction

end Spool

namespace Tape

def stage (t : Tape) (a : Axis) (n i : Nat) (q : Queue) (m j mask : Nat) (last : Bool) :=
  match t.pulse n i q m with
  | none => 0
  | some (k,v) =>
    if k = j then
      if last then Spool.deliver [] (a.record mask v.tickets)
      else Spool.deliver v.todo (a.record mask v.closed)
    else 0

def Logged (t : Tape) (a : Axis) (n i : Nat) (q : Queue) (m j : Nat)
    (ms : List Nat) : Prop :=
  ∃ v, t.pulse n i q m = some (j,v) ∧ a.Records v.tickets ms

variable {t : Tape} {a : Axis} {n i j k m l mask z : Nat} {q : Queue} {ms : List Nat}

theorem logged_stop (h : t.stage a n i q m j mask true = z) (hz : 0 < z) :
    t.Logged a n i q m j [Spool.receipt z] := by
  unfold stage at h
  split at h
  · omega
  · rename_i k v he
    split at h
    · rename_i hj
      subst k
      simp only [ite_true] at h
      subst z
      obtain ⟨hm,_,hr⟩ := Spool.deliver_ok hz
      rw [hr]
      exact ⟨v,he,Axis.recorded rfl hm⟩
    · omega

theorem logged_next (h : t.stage a n i q m j mask false = z) (hz : 0 < z)
    (g : t.Logged a n j (Spool.pending z) l k ms) :
    t.Logged a n i q (m+l) k (ms++[Spool.receipt z]) := by
  unfold stage at h
  split at h
  · omega
  · rename_i p v he
    split at h
    · rename_i hj
      subst p
      simp only [Bool.false_eq_true,ite_false] at h
      subst z
      obtain ⟨hm,hp,hr⟩ := Spool.deliver_ok hz
      rw [hp] at g
      rw [hr]
      obtain ⟨v',hv',hc⟩ := g
      have h₀ := pulse_defer hv' v.closed
      refine ⟨_,pulse_join he h₀,?_⟩
      rw [Queue.defer_tickets]
      exact hc.append (Axis.recorded rfl hm)
    · omega

end Tape
end ReciprocalSeed.Bridge
end

section
namespace StairVolumes.Audit

theorem plus_assoc (x y z : Audit) : (x.plus y).plus z = x.plus (y.plus z) := by
  simp only [plus,Nat.add_assoc]

theorem plus_zero (x : Audit) : x.plus zero = x := by
  simp only [plus,zero,Nat.add_zero]

end StairVolumes.Audit

namespace ReciprocalSeed.Bridge.Tape

open StairVolumes

def Journal (t : Tape) (a : Axis) (n : Nat) (roots : List (List Ticket)) (b i : Nat)
    (legs : List Leg) (c j : Nat) (v : Audit) : Prop :=
  ∀ ls p, t.finished n roots c j ls → a.Supports (t.leftoverTickets n roots c j ls) p →
    t.finished n roots b i (legs++ls) ∧
    a.Supports (t.leftoverTickets n roots b i (legs++ls)) (v.plus p)

variable {t : Tape} {a : Axis} {n i j k b c d m w z : Nat}
    {r : List (List Ticket)} {ls us : List Leg} {ms ns : List Nat} {v u : Audit}

theorem Logged.record (h : t.Logged a n i (sectionQ r b w) m j ms) :
    t.Journal a n r b i [⟨w,m,j⟩] (b+w) j (Sparse.batch ms).costed := by
  obtain ⟨q,hq,hr⟩ := h
  intro tail p hf hp
  rw [List.singleton_append]
  refine ⟨⟨?_,hf⟩,?_⟩
  · simp only [legOK,hq,beq_self_eq_true]
  · simp only [leftoverTickets,hq,Option.getD_some]
    exact Axis.Supports.append hr hp

namespace Journal

theorem append (h : t.Journal a n r b i ls c j v) (g : t.Journal a n r c j us d k u) :
    t.Journal a n r b i (ls++us) d k (v.plus u) := by
  intro tail p hf hp
  obtain ⟨he,hq⟩ := g tail p hf hp
  rw [List.append_assoc,Audit.plus_assoc]
  exact h _ _ he hq

theorem gather (h : t.Journal a n r b i ls c j (Sparse.batch ms).costed)
    (g : t.Journal a n r c j us d k (Sparse.batch ns).costed) :
    t.Journal a n r b i (ls++us) d k (Sparse.batch (ms++ns)).costed := by
  rw [Sparse.batch_append]
  exact h.append g

theorem reduce (h : t.Journal a n r b i ls c j v)
    (he : v.pack = z) (hz : 0 < z) :
    t.Journal a n r b i ls c j (Audit.unpack z) := by
  subst z
  rw [(Audit.unpack_spec hz).1]
  exact h

theorem close (h : t.Journal a n r b i ls c n v) (hc : r.length ≤ c) :
    t.finished n r b i ls ∧ a.Supports (t.leftoverTickets n r b i ls) v := by
  have he : a.Supports (t.leftoverTickets n r c n []) Audit.zero := by
    rw [leftoverTickets,unsorted,List.drop_eq_nil_of_le hc,List.flatten_nil]
    intro ds hd
    obtain ⟨bs,hb,rfl⟩ := hd
    cases hb
    refine ⟨.empty,.nil,.empty,?_⟩
    simp [Axis.digest,Ledger.empty,Cubic.spikesOf,Axis.signals,Axis.notices,spikes,
      receipt,cost,encoded,Audit.zero]
  simpa only [List.append_nil,Audit.plus_zero] using h [] Audit.zero rfl he

end Journal
end ReciprocalSeed.Bridge.Tape
end

section
open ReciprocalSeed.Bridge

namespace StairVolumes.Axis.Records

variable {a : Axis} {ts : List Ticket} {ms ns : List Nat}

theorem parts {n : Nat} (hx : a.Records (ts.take n) ms) (hy : a.Records (ts.drop n) ns) :
    a.Records ts (ms++ns) := by
  simpa only [List.take_append_drop] using append hx hy

theorem resolve (h : a.Records (ts.flatMap Ticket.resolved) ms) :
    a.Records ts ms := fun ds hd => h ds hd.resolved

end StairVolumes.Axis.Records

namespace ReciprocalSeed.Bridge.Tape
open StairVolumes

variable {t : Tape} {a : Axis} {n i j k m l z : Nat} {q : Queue} {ms ns : List Nat}

def freeze (t : Tape) (n i : Nat) (q : Queue) (m j : Nat) :=
  match t.pulse n i q m with
  | none => 0
  | some (k,v) => if k = j then Spool.save v else 0

theorem freeze_ok (h : t.freeze n i q m j = z) (hz : 0 < z) :
    t.pulse n i q m = some (j,Spool.restore z) := by
  unfold freeze at h
  split at h
  · omega
  · rename_i k v he
    split at h
    · rename_i hj
      subst k
      subst z
      rw [Spool.restore_save hz]
      exact he
    · omega

theorem freeze_stop (h : t.freeze n i q m j = z) (hz : 0 < z)
    (hg : a.Records (Spool.restore z).tickets ms) :
    t.Logged a n i q m j ms := ⟨_,freeze_ok h hz,hg⟩

theorem freeze_next (h : t.freeze n i q m j = z) (hz : 0 < z)
    (hg : a.Records (Spool.restore z).closed ns)
    (g : t.Logged a n j (Spool.restore z).reset l k ms) :
    t.Logged a n i q (m+l) k (ms++ns) := by
  obtain ⟨v,hv,hc⟩ := g
  have h₀ := pulse_defer hv (Spool.restore z).closed
  refine ⟨_,pulse_join (freeze_ok h hz) h₀,?_⟩
  rw [Queue.defer_tickets]
  exact hc.append hg

end ReciprocalSeed.Bridge.Tape
end

section
namespace StairVolumes

structure TotalsOf (ms : List Nat) where
  value : Audit
  agrees : (Sparse.batch ms).costed = value

namespace TotalsOf

variable {ms ns : List Nat} {z : Nat}

def ofEq (h : (Sparse.batch ms).costed.pack = z) (hz : 0 < z) : TotalsOf ms :=
  ⟨Audit.unpack z,by subst z;exact (Audit.unpack_spec hz).1.symm⟩

def link (x : TotalsOf ms) (y : TotalsOf ns) : TotalsOf (ms++ns) :=
  ⟨x.value.plus y.value,by rw [Sparse.batch_append,x.agrees,y.agrees]⟩

def cache (x : TotalsOf ms) (h : x.value.pack = z) (hz : 0 < z) : TotalsOf ms :=
  ⟨Audit.unpack z,by subst z;rw [(Audit.unpack_spec hz).1,x.agrees]⟩

end TotalsOf

end StairVolumes

namespace ReciprocalSeed.Bridge.Tape

open StairVolumes

structure Folder (t : Tape) (a : Axis) (n : Nat) (roots : List (List Ticket)) (b i c j : Nat) where
  lengths : List Leg
  logs : List Nat
  accepted : t.Journal a n roots b i lengths c j (Sparse.batch logs).costed

variable {t : Tape} {a : Axis} {n i j k b c d m w z : Nat}
    {r : List (List Ticket)} {ms : List Nat} {gs : List Nat}

def Logged.note (h : t.Logged a n i (sectionQ r b w) m j ms) :
    t.Folder a n r b i (b+w) j :=
  ⟨_,_,h.record⟩

def Folder.link (x : t.Folder a n r b i c j) (y : t.Folder a n r c j d k) :
    t.Folder a n r b i d k :=
  ⟨_,_,x.accepted.gather y.accepted⟩

theorem Folder.checked (f : t.Folder a n r b i c n) (g : TotalsOf f.logs)
    (hc : r.length ≤ c) :
    t.finished n r b i f.lengths ∧
    a.Supports (t.leftoverTickets n r b i f.lengths) g.value := by
  rw [← g.agrees]
  exact f.accepted.close hc

theorem Folder.result {start : Nat}
    (f : t.Folder a n (t.origins (source grids rows) gs) 0 i c n) (g : TotalsOf f.logs)
    (hb : t.ready (source grids rows) gs n start i = true)
    (hc : (t.origins (source grids rows) gs).length ≤ c)
    (ha : t.label 0 = 71495) (hz : t.label n = 125000006) (hk : Tape.count gs f.lengths = n)
    (hr : (t.last (source grids rows) gs).room = true)
    (hs : t.fiberOK (padsOf gs) = true)
    (hu : a.Assessed g.value) : ReadySeed := by
  obtain ⟨h,hv⟩ := f.checked g hc
  exact fullSeed hb h ha hz hk hr hs hv hu

end ReciprocalSeed.Bridge.Tape
end

section
namespace StairVolumes.Sparse

/-- A replay consumes the small sparse records in order. The two packed sums
    are accumulated separately, without rebuilding the intermediate lists. -/
def ingest (p : Processor) (d v : Nat) : Processor :=
  let k := front 18 v
  let x := tail 18 v
  let y := tail 64 x
  let cost := front 64 x + front 64 y + tail 64 y
  ⟨insert (k / 2) (x <<< (192*(k % 2))) p.value d,p.total+cost⟩

theorem join_pair (n v : Nat) : front n v + (tail n v <<< n) = v := by
  rw [front,tail,Nat.shiftLeft_eq,Nat.one_mul,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,Nat.mul_comm,Nat.mod_add_div]

theorem join_slots (v : Nat) :
    front 64 v + (front 64 (tail 64 v) <<< 64) + (tail 64 (tail 64 v) <<< 128) = v := by
  have e := join_pair 64 (tail 64 v)
  have h : (front 64 (tail 64 v) <<< 64) + (tail 64 (tail 64 v) <<< 128) = tail 64 v <<< 64 := by
    change (front 64 (tail 64 v) <<< 64) + (tail 64 (tail 64 v) <<< (64+64)) = _
    rw [Nat.shiftLeft_add,Nat.shiftLeft_eq,Nat.shiftLeft_eq _ 64,Nat.shiftLeft_eq (tail 64 v) 64,
      ← Nat.add_mul,e]
  rw [Nat.add_assoc,h,join_pair]

theorem value_read (v : Nat) : (read v).value = tail 18 v := by
  exact join_slots (tail 18 v)

theorem ingest_eq (p : Processor) (d v : Nat) : ingest p d v = p.add (read v) d := by
  rw [Processor.add,Hit.place,value_read]
  rfl

def pump (p : Processor) (d v : Nat) : Nat → Processor
  | 0 => p
  | n+1 => pump (ingest p d (front 210 v)) d (tail 210 v) n

theorem pump_scan (p : Processor) (d v n : Nat) :
    pump p d v n = scan p d (load v n) := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih => rw [pump,load,scan,ingest_eq,ih]

theorem load_length (v n : Nat) : (load v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [load,List.length_cons,ih]

theorem load_cut (v m n : Nat) :
    load v (m+n) = load v m ++ load (tail (210*m) v) n := by
  induction m generalizing v with
  | zero => simp [load,tail]
  | succ m ih =>
    rw [Nat.succ_add,load,load,List.cons_append,ih]
    unfold tail
    rw [Nat.mul_succ,Nat.add_comm (210*m),Nat.shiftRight_add]

theorem decode_eq (w : Nat) :
    decode w =
      let t := tail 16 (tail 16 w)
      let i := front 16 w
      let j := front 16 (tail 16 w)
      ⟨load t i,load (tail (210*i) t) j⟩ := by
  simp only [decode,load_cut,List.take_left' (load_length _ _),List.drop_left' (load_length _ _)]

structure Dual where
  left : Processor
  right : Processor

namespace Dual

def beginState : Dual := ⟨⟨.zero,0⟩,⟨.zero,0⟩⟩

def totals (s : Dual) : Audit :=
  ⟨flatten s.left.value 11,flatten s.right.value 4,s.left.total+s.right.total⟩

def pass (s : Dual) (w : Nat) : Dual :=
  let u := tail 16 w
  let t := tail 16 u
  let i := front 16 w
  ⟨pump s.left 11 t i,pump s.right 4 (tail (210*i) t) (front 16 u)⟩

theorem pass_spec (s : Dual) (w : Nat) :
    (s.pass w).totals = s.totals.plus (decode w).costed := by
  have hx (p : Processor) (d : Nat) (xs : List Hit) :
      flatten (scan p d xs).value d = flatten p.value d + encoded xs ∧
      (scan p d xs).total = p.total+cost xs :=
    Prod.mk.inj (scan_correct p d xs)
  simp only [pass,totals,pump_scan,Audit.plus,decode_eq,Log.costed,
    Axis.summation_spec,report,(hx _ _ _).1,(hx _ _ _).2]
  congr 1
  omega

def accumulate (s : Dual) : List Nat → Dual
  | [] => s
  | w::ws => accumulate (s.pass w) ws

theorem accumulate_spec (s : Dual) (ws : List Nat) :
    (s.accumulate ws).totals = s.totals.plus (batch ws).costed := by
  induction ws generalizing s with
  | nil =>
    simp only [accumulate,batch,Log.empty,Log.costed,Axis.summation_spec,report,cost,encoded,
      List.map_nil,List.sum_nil,Audit.plus,Nat.add_zero]
  | cons w ws ih =>
    rw [accumulate,ih,pass_spec,batch,Log.join_costed,Audit.plus_assoc]

end Dual

def evaluate (ws : List Nat) := (Dual.beginState.accumulate ws).totals

theorem evaluate_spec (ws : List Nat) : evaluate ws = (batch ws).costed := by
  rw [evaluate,Dual.accumulate_spec]
  have hz : Dual.beginState.totals = Audit.zero := rfl
  rw [hz]
  simp only [Audit.zero,Audit.plus,Nat.zero_add]

def restored {ws : List Nat} {z : Nat} (he : (evaluate ws).pack = z) (hz : 0 < z) :
    TotalsOf ws :=
  TotalsOf.ofEq (by rw [← evaluate_spec];exact he) hz

end StairVolumes.Sparse
end

section
namespace StairVolumes.Sparse.Dispatch

noncomputable section

def put (base d k v : Nat) (p : Packed) : Packed :=
  Nat.rec (motive := fun _ => Nat → Packed → Packed)
    (fun i a => .leaf (Nat.add a.core (Nat.shiftLeft v (Nat.mul 384 i))))
    (fun e f i a =>
      let m := Nat.shiftLeft base e
      let r := a.raise
      Bool.rec (motive := fun _ => Packed)
        (.branch (f i r.1) r.2)
        (.branch r.1 (f (Nat.sub i m) r.2))
        (Nat.ble m i))
    d k p

def readout (base d : Nat) (p : Packed) : Nat :=
  Nat.rec (motive := fun _ => Packed → Nat) Packed.core
    (fun e f a =>
      match a with
      | .leaf w => w
      | .branch l r => Nat.add (f l)
          (Nat.shiftLeft (f r) (Nat.mul 384 (Nat.shiftLeft base e))))
    d p

def bisect (base d : Nat) (p : Packed) (x y u v : Nat) : Packed :=
  let j := Nat.div y 2
  let i := Nat.mul 2 j
  let t := Nat.shiftLeft v (Nat.mul 192 (Nat.mod y 2))
  Bool.rec (motive := fun _ => Packed)
    (put base d j t (put base d (Nat.div x 2) (Nat.shiftLeft u (Nat.mul 192 (Nat.mod x 2))) p))
    (put base d j (Nat.add t (Nat.shiftLeft u (Nat.mul 192 (Nat.sub x i)))) p)
    (Bool.and (Nat.ble i x) (Nat.ble x (Nat.add i 768)))

def triple (x : Nat) : Nat :=
  let y := Nat.shiftRight x 64
  Nat.add (Nat.add (Nat.mod x 18446744073709551616) (Nat.mod y 18446744073709551616))
    (Nat.shiftRight y 64)

def ingest (base d : Nat) (p : Processor) (x y : Nat) : Processor :=
  let u := Nat.shiftRight x 18
  let v := Nat.shiftRight y 18
  ⟨bisect base d p.value (Nat.mod x 262144) (Nat.mod y 262144) u v,
   Nat.add p.total (Nat.add (triple u) (triple v))⟩

def two (base d v m : Nat) (p : Processor) : Processor :=
  Nat.rec (motive := fun _ => Nat → Processor → Processor)
    (fun _ t => t)
    (fun _ f w t =>
      let x := Nat.mod w (Nat.shiftLeft 1 210)
      let y := Nat.mod (Nat.shiftRight w 210) (Nat.shiftLeft 1 210)
      f (Nat.shiftRight w 420) (ingest base d t x y))
    m v p

def pump (base d v n : Nat) (p : Processor) : Processor :=
  let m := Nat.div n 2
  let a := two base d v m p
  Bool.rec (motive := fun _ => Processor)
    (ingest base d a (Nat.mod (Nat.shiftRight v (Nat.mul 420 m)) (Nat.shiftLeft 1 210)) 0)
    a (Nat.beq (Nat.mod n 2) 0)

def push (base d b e : Nat) (p : Processor × Processor) (w : Nat) :=
  let u := Nat.shiftRight w 16
  let v := Nat.shiftRight u 16
  let m := Nat.mod w 65536
  (pump base d v m p.1,pump b e (Nat.shiftRight v (Nat.mul 210 m)) (Nat.mod u 65536) p.2)

def run (base d b e : Nat) (ws : List Nat) : Audit :=
  let s := ws.foldl (push base d b e) (⟨.zero,0⟩,⟨.zero,0⟩)
  (Audit.mk (readout base d s.1.value) (readout b e s.2.value)
    (Nat.add s.1.total s.2.total))


theorem readout_branch (base d : Nat) (l r : Packed) :
    readout base (d+1) (.branch l r) =
      readout base d l + field (base <<< d) (readout base d r) := rfl

theorem readout_expand (base d : Nat) (a : Packed) :
    readout base (d+1) a =
      readout base d a.raise.1 + field (base <<< d) (readout base d a.raise.2) := by
  cases a with
  | branch l r => rfl
  | leaf v =>
    have hl : readout base (d+1) (.leaf v) = v := rfl
    have hr (a : Nat) : readout base d (.leaf a) = a := by cases d <;> rfl
    rw [hl]
    change v = readout base d (.leaf v) + field (base <<< d) (readout base d (.leaf 0))
    rw [hr,hr,field,Nat.shiftLeft_eq,Nat.zero_mul,Nat.add_zero]

theorem readout_put (base d k v : Nat) (p : Packed) :
    readout base d (put base d k v p) = readout base d p + field k v := by
  induction d generalizing k p with
  | zero => rfl
  | succ d ih =>
    rw [readout_expand base d p]
    change readout base (d+1)
      (Bool.rec (motive := fun _ => Packed)
        (.branch (put base d k v p.raise.1) p.raise.2)
        (.branch p.raise.1 (put base d (k-(base <<< d)) v p.raise.2))
        (Nat.ble (base <<< d) k)) = _
    cases h : Nat.ble (base <<< d) k
    · change readout base (d+1) (.branch _ _) = _
      rw [readout_branch,ih]
      omega
    · change readout base (d+1) (.branch _ _) = _
      rw [readout_branch,ih,field_sum,field_field,Nat.sub_add_cancel (Nat.le_of_ble_eq_true h)]
      omega

theorem field_align {k x : Nat} (v : Nat) (hx : 2*k ≤ x) :
    field k (v <<< (192*(x-2*k))) = v <<< (192*x) := by
  rw [field,← Nat.shiftLeft_add,show 192*(x-2*k)+bits*k = 192*x by unfold bits;omega]

theorem field_low (x v : Nat) :
    field (x/2) (v <<< (192*(x % 2))) = v <<< (192*x) := by
  rw [field,← Nat.shiftLeft_add,show 192*(x % 2)+bits*(x/2) = 192*x by unfold bits;omega]

theorem readout_bisect (base d : Nat) (p : Packed) (x y u v : Nat) :
    readout base d (bisect base d p x y u v) =
      readout base d p + (u <<< (192*x)) + (v <<< (192*y)) := by
  change readout base d
    (Bool.rec (motive := fun _ => Packed)
      (put base d (y/2) (v <<< (192*(y % 2)))
        (put base d (x/2) (u <<< (192*(x % 2))) p))
      (put base d (y/2) ((v <<< (192*(y % 2)))+(u <<< (192*(x-2*(y/2))))) p)
      (Bool.and (Nat.ble (2*(y/2)) x) (Nat.ble x (2*(y/2)+768)))) = _
  cases h : Bool.and (Nat.ble (2*(y/2)) x) (Nat.ble x (2*(y/2)+768))
  · change readout base d (put _ _ _ _ _) = _
    rw [readout_put,readout_put,field_low,field_low]
  · have he : 2*(y/2) ≤ x := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1
    change readout base d (put _ _ _ _ _) = _
    rw [readout_put,field_sum,field_low,field_align _ he]
    omega

def inspect (base d : Nat) (p : Processor) := (readout base d p.value,p.total)

theorem ingest_spec (base d : Nat) (p : Processor) (x y : Nat) :
    inspect base d (ingest base d p x y) =
      merge (inspect base d p) (report [read x,read y]) := by
  apply Prod.ext
  · change readout base d (bisect base d p.value (front 18 x) (front 18 y)
      (tail 18 x) (tail 18 y)) =
      readout base d p.value + encoded [read x,read y]
    simp only [readout_bisect,encoded,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,Hit.weight,value_read,Nat.add_assoc]
    rfl
  · change p.total+((read x).price+(read y).price) = p.total+cost [read x,read y]
    simp [cost]

theorem two_spec (base d v m : Nat) (p : Processor) :
    inspect base d (two base d v m p) =
      merge (inspect base d p) (report (load v (2*m))) := by
  induction m generalizing v p with
  | zero => simp [two,load,merge,report,cost,encoded]
  | succ m ih =>
    change inspect base d (two base d (tail 420 v) m
      (ingest base d p (front 210 v) (front 210 (tail 210 v)))) = _
    rw [ih,ingest_spec,Nat.mul_succ,load,load]
    have hu : tail 420 v = tail 210 (tail 210 v) := Nat.shiftRight_add _ 210 210
    rw [hu]
    simp [merge,report,encoded,cost,Nat.add_assoc]

theorem pump_spec (base d v n : Nat) (p : Processor) :
    inspect base d (pump base d v n p) =
      merge (inspect base d p) (report (load v n)) := by
  let m := n/2
  change inspect base d
    (Bool.rec (motive := fun _ => Processor)
      (ingest base d (two base d v m p) (front 210 (tail (420*m) v)) 0)
      (two base d v m p) (Nat.beq (n % 2) 0)) = _
  cases h : Nat.beq (n % 2) 0
  · have he : n % 2 ≠ 0 := by
      intro h0
      rw [h0] at h
      contradiction
    have he' : n = 2*m+1 := by dsimp [m];omega
    change inspect base d (ingest _ _ _ _ _) = _
    rw [ingest_spec,two_spec,he',load_cut,load,load,← Nat.mul_assoc]
    have hp : (read 0).price = 0 := rfl
    have hw : (read 0).weight = 0 := rfl
    simp [merge,report,encoded,cost,hp,hw,Nat.add_assoc]
  · have he : n % 2 = 0 := Nat.eq_of_beq_eq_true h
    have he' : n = 2*m := by dsimp [m];omega
    change inspect base d (two base d v m p) = _
    rw [two_spec,he']

def total (base d b e : Nat) (p : Processor × Processor) : Audit :=
  ⟨readout base d p.1.value,readout b e p.2.value,p.1.total+p.2.total⟩

theorem push_spec (base d b e : Nat) (p : Processor × Processor) (w : Nat) :
    total base d b e (push base d b e p w) =
      (total base d b e p).plus (decode w).costed := by
  have hx (a k x n : Nat) (s : Processor) :
      readout a k (pump a k x n s).value = readout a k s.value + encoded (load x n) ∧
      (pump a k x n s).total = s.total+cost (load x n) := Prod.mk.inj (pump_spec a k x n s)
  simp only [push,total,Audit.plus,decode_eq,Log.costed,Axis.summation_spec,
    report,(hx _ _ _ _ _).1,(hx _ _ _ _ _).2]
  rw [Audit.mk.injEq]
  refine ⟨rfl,rfl,?_⟩
  rw [Nat.add_add_add_comm]
  rfl

theorem fold_spec (base d b e : Nat) (p : Processor × Processor) (ws : List Nat) :
    total base d b e (ws.foldl (push base d b e) p) =
      (total base d b e p).plus (batch ws).costed := by
  induction ws generalizing p with
  | nil =>
    simp only [List.foldl_nil,batch,Log.empty,Log.costed,Axis.summation_spec,report,cost,encoded,
      List.map_nil,List.sum_nil,Audit.plus,Nat.add_zero]
  | cons w ws ih =>
    rw [List.foldl_cons,ih,push_spec,batch,Log.join_costed,Audit.plus_assoc]

theorem run_spec (base d b e : Nat) (ws : List Nat) :
    run base d b e ws = (batch ws).costed := by
  change total base d b e (ws.foldl (push base d b e) (⟨.zero,0⟩,⟨.zero,0⟩)) = _
  rw [fold_spec]
  have hz : total base d b e (⟨.zero,0⟩,⟨.zero,0⟩) = Audit.zero := by
    cases d <;> cases e <;> rfl
  rw [hz]
  simp only [Audit.zero,Audit.plus,Nat.zero_add]

def tally (ws : List Nat) := run 512 8 256 2 ws

def restored {ws : List Nat} {z : Nat} (he : (tally ws).pack = z) (hz : 0 < z) :
    TotalsOf ws :=
  TotalsOf.ofEq (by rw [← run_spec 512 8 256 2];exact he) hz

end

end StairVolumes.Sparse.Dispatch
end

section
namespace StairVolumes.Sparse

def instant (x : Hit) :=
  Nat.add x.index (Nat.shiftLeft
    (Nat.add x.slope (Nat.shiftLeft (Nat.add x.moment (Nat.shiftLeft x.intercept 64)) 64)) 18)

def prepend (x : Hit) (p : Nat) : Nat :=
  let z := instant x
  bif Nat.ble 1 p && (Nat.ble (Nat.add x.index 1) 262144 &&
      (Nat.ble (Nat.add x.slope 1) 18446744073709551616 &&
       (Nat.ble (Nat.add x.moment 1) 18446744073709551616 &&
        Nat.ble (Nat.add z 1) (Nat.shiftLeft 1 210)))) then
    Nat.add z (Nat.shiftLeft p 210)
  else 0

theorem agree_if {P Q : Prop} [Decidable P] [Decidable Q] {a b : Nat}
    (hc : P ↔ Q) (hv : a = b) : (if P then a else 0) = (if Q then b else 0) := by
  by_cases h : P
  · rw [ite_eq_left h,ite_eq_left (hc.mp h),hv]
  · rw [ite_eq_right h,ite_eq_right (fun p => h (hc.mpr p))]

theorem prepend_eq (x : Hit) (xs : List Hit) :
    prepend x (store xs) = store (x::xs) := by
  rw [store]
  simp only [prepend, Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq]
  apply agree_if
  · exact Iff.rfl
  · rfl

noncomputable def stream (xs : List Hit) (m : Nat) : Nat × Nat :=
  List.rec (motive := fun _ => Nat × Nat)
    (0,m) (fun x _ t => (Nat.add t.1 1,prepend x t.2)) xs

theorem stream_eq (xs ys : List Hit) :
    stream xs (store ys) = (xs.length,store (xs++ys)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((stream xs (store ys)).1+1,prepend x (stream xs (store ys)).2) =
      ((x::xs).length,store ((x::xs)++ys))
    rw [ih]
    exact congrArg (fun z => (xs.length+1,z)) (prepend_eq x (xs++ys))

noncomputable def Log.stride (r : Log) :=
  let y := stream r.aux 1
  let x := stream r.normal y.2
  bif Nat.ble 1 x.2 &&
      (Nat.ble (Nat.add x.1 1) 65536 && Nat.ble (Nat.add y.1 1) 65536) then
    Nat.add x.1 (Nat.shiftLeft (Nat.add y.1 (Nat.shiftLeft x.2 16)) 16)
  else 0

theorem Log.stride_eq (r : Log) : r.stride = r.pack := by
  have he : stream r.aux 1 = (r.aux.length,store r.aux) := by
    change stream r.aux (store []) = _
    rw [stream_eq,List.append_nil]
  simp only [stride,he,stream_eq,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq]
  rfl

end StairVolumes.Sparse
end

section
namespace StairVolumes.Sparse

open ReciprocalSeed.Bridge

noncomputable section

def across {α : Type} (f : α → Hit × Hit) (xs : List α) (m : Nat) : Nat × Nat :=
  List.rec (motive := fun _ => Nat × Nat) (0,m)
    (fun a _ v =>
      let t := f a
      (Nat.add v.1 2,prepend t.1 (prepend t.2 v.2))) xs

def scatterPair {α : Type} (f : α → Hit × Hit) (xs : List α) :=
  xs.flatMap fun a => [(f a).1,(f a).2]

theorem across_spec {α : Type} (f : α → Hit × Hit) (xs : List α) (ys : List Hit) :
    across f xs (store ys) =
      ((scatterPair f xs).length,store (scatterPair f xs ++ ys)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let t := across f xs (store ys)
    change (t.1+2,prepend (f a).1 (prepend (f a).2 t.2)) = _
    have he : scatterPair f (a::xs) = (f a).1::(f a).2::scatterPair f xs := by
      simp only [scatterPair,List.flatMap_cons,List.cons_append,List.nil_append]
    dsimp only [t]
    rw [ih,he]
    dsimp only
    rw [prepend_eq,prepend_eq,List.length_cons,List.length_cons,List.cons_append,List.cons_append]

def spikePair (a : Span) : Hit × Hit :=
  let low := Cubic.locate a.lo
  let high := Cubic.locate a.hi
  let m := a.slope
  let b := Nat.add (Nat.div (Nat.sub (Nat.add a.width 70368744177664) 1) 70368744177664) 1
  (⟨Nat.mul 2 low,m,Nat.div (Nat.mul m a.lo) 70368744177664,b⟩,
   ⟨Nat.add (Nat.mul 2 high) 1,m,Nat.div (Nat.mul m a.hi) 70368744177664,b⟩)

def cutFee (v : Nat) :=
  Nat.div (Nat.sub (Nat.add v 274877906944) 1) 274877906944

def sidePair (q : Axis) (a : Levy) : Hit × Hit :=
  let t := q.notice a
  let F := cutFee (Nat.mul 28 (Nat.add a.base a.extra))
  let P := cutFee (Nat.add (Nat.mul 28 a.base) (Nat.mul 7 a.extra))
  let B := Nat.mul 125000000 a.lo
  let S := Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul 22 a.extra) 4398046511104) B) 1) B
  (⟨Nat.mul 2 t.on,F,0,0⟩,
    if t.change = 0 then ⟨0,0,0,0⟩ else ⟨Nat.mul 2 t.change,0,Nat.sub F P,S⟩)

theorem spikePair_eq (xs : List Span) :
    scatterPair spikePair xs = Cubic.spikesOf xs := by
  simp only [scatterPair,Cubic.spikesOf,spikes,List.flatMap_map]
  rfl

theorem sidePair_eq (q : Axis) (u : Ledger) :
    scatterPair (sidePair q) u.levies = q.signals u := by
  simp only [scatterPair,Axis.signals,Axis.notices,receipt,List.flatMap_map]
  rfl

def direct (q : Axis) (u : Ledger) :=
  let y := across (sidePair q) u.levies 1
  let x := across spikePair u.spans y.2
  bif Nat.ble 1 x.2 &&
      (Nat.ble (Nat.add x.1 1) 65536 && Nat.ble (Nat.add y.1 1) 65536) then
    Nat.add x.1 (Nat.shiftLeft (Nat.add y.1 (Nat.shiftLeft x.2 16)) 16)
  else 0

theorem direct_spec (q : Axis) (u : Ledger) :
    direct q u = (Log.ofLedger q u).pack := by
  have h : across (sidePair q) u.levies 1 = ((q.signals u).length,store (q.signals u)) := by
    change across (sidePair q) u.levies (store []) = _
    rw [across_spec,List.append_nil,sidePair_eq]
  simp only [direct,h,across_spec,spikePair_eq,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq]
  rfl


end

end StairVolumes.Sparse

namespace ReciprocalSeed.Bridge.Rapid

noncomputable section


def charge (n d : Nat) := Nat.div (Nat.sub (Nat.add n d) 1) d

def terminal (l h w c : Nat) : StairVolumes.Levy :=
  let t := charge (Nat.mul 125000000 h) 309485009821345068724781056
  ⟨Nat.div l t,charge h t,Nat.mul c h,Nat.mul c (Nat.sub (Nat.mul t w) h)⟩

def ordinary (l h w c s : Nat) : StairVolumes.Levy :=
  let k := Nat.add (StairVolumes.Cubic.locate h) 18500
  ⟨l,h,s,charge (Nat.mul (Nat.mul 90 w) c) k⟩

def site (u : Site) (normal : Bool) : Option Ledger :=
  bif normal then
    let e := StairVolumes.Span.mk (Nat.sub u.h.lo 1) u.h.hi 0 u.w.hi
    bif Nat.ble 1 u.h.lo && Nat.ble u.h.hi u.w.lo && StairVolumes.Cubic.good e then
      some (.single e (ordinary u.h.lo u.h.hi u.w.hi 1 u.h.hi))
    else none
  else
    let l := u.floorH
    bif Nat.ble 1 l then some (.side (terminal l u.ceilH u.ceilW 1)) else none

theorem site_same (u : Site) (normal : Bool) : site u normal = u.post normal := by
  simp only [site,Site.post,Site.direct,cond_eq_ite,Bool.and_eq_true,Nat.ble_eq]
  rfl

def panel (p : Panel) (normal : Bool) : Option Ledger :=
  let j := Nat.sub (Nat.add p.a p.r) 1
  let k := Nat.add p.a (Nat.mul p.c p.r)
  let w := Nat.succ (Nat.div 309485009821345068724781055 j)
  let z := Nat.div 309485009821345068724781056 (Nat.sub k 1)
  let h := p.high
  let l := p.low
  bif Nat.ble 1 p.a && Nat.ble 1 p.c && Nat.ble 1 p.r && Nat.ble 1 l && Nat.ble h z then
    bif normal then
      let m := Nat.succ (Nat.div (Nat.sub (Nat.mul k k) 1) (Nat.mul (Nat.mul j p.r) p.r))
      let e := StairVolumes.Span.mk (Nat.sub l 1) h m (Nat.add w m)
      bif StairVolumes.Cubic.good e then
        some (.single e (ordinary l h w p.c p.mean))
      else none
    else some (.side (terminal l h w p.c))
  else none

theorem panel_same (p : Panel) (normal : Bool) : panel p normal = p.post normal := by
  simp only [panel,Panel.post,Panel.valid,Panel.regularCap,cond_eq_ite,Bool.and_eq_true,
    Nat.ble_eq,and_assoc]
  rfl

def quote (b : Bool) (t : Ticket) : Option Ledger :=
  Ticket.rec (motive := fun _ => Option Ledger)
    (fun u => site u.wide b)
    (fun a c r h => panel ⟨a,c,r,h⟩ b)
    t

theorem quote_same (b : Bool) (t : Ticket) : quote b t = Ticket.post b t := by
  cases t with
  | box u => exact site_same u.wide b
  | panel a c r h => exact panel_same ⟨a,c,r,h⟩ b

def settleList (mask : Nat) (ts : List Ticket) : Option Ledger :=
  List.rec (motive := fun _ => Nat → Option Ledger)
    (fun _ => some .empty)
    (fun t _ f u =>
      match quote (Nat.beq (Nat.mod u 2) 1) t with
      | none => none
      | some a =>
        match f (Nat.shiftRight u 1) with
        | none => none
        | some b => some (a.combine b)) ts mask

theorem settle_same (mask : Nat) (ts : List Ticket) :
    settleList mask ts = settle mask ts := by
  induction ts generalizing mask with
  | nil => rfl
  | cons t ts ih =>
    change (match quote (mask % 2 == 1) t with
      | none => none
      | some a =>
        match settleList (mask >>> 1) ts with
        | none => none
        | some b => some (a.combine b)) = _
    rw [quote_same,ih,settle] <;>
      cases Ticket.post (mask % 2 == 1) t <;> cases settle (mask >>> 1) ts <;> rfl

end

end ReciprocalSeed.Bridge.Rapid

namespace StairVolumes.Axis

open ReciprocalSeed.Bridge

noncomputable def rapid (q : Axis) (mask : Nat) (ts : List Ticket) :=
  match Rapid.settleList mask (ts.flatMap Ticket.resolved) with
  | none => 0
  | some u => Sparse.direct q u

theorem rapid_eq (q : Axis) (mask : Nat) (ts : List Ticket) :
    q.rapid mask ts = q.record mask ts := by
  unfold rapid record classifyAll
  rw [Rapid.settle_same]
  cases settle mask (ts.flatMap Ticket.resolved) with
  | none => rfl
  | some u => exact Sparse.direct_spec q u

end StairVolumes.Axis
end

section
namespace ReciprocalSeed.Bridge.Tape.Swift

noncomputable section

def pairAt (t : Tape) : Nat → Entry × Nat :=
  Tape.rec (motive := fun _ => Nat → Entry × Nat)
    (fun f a b w v i =>
      let step := Nat.add (Nat.add b 20) w
      let x := Nat.shiftRight v (Nat.mul (Nat.sub i f) step)
      let y := Nat.shiftRight v (Nat.mul (Nat.sub (Nat.succ i) f) step)
      (⟨Nat.add a (Nat.mod x (Nat.shiftLeft 1 b)), Nat.mod (Nat.shiftRight x b) 1048576,
        Nat.mod (Nat.shiftRight x (Nat.add b 20)) (Nat.shiftLeft 1 w)⟩,
        Nat.add a (Nat.mod y (Nat.shiftLeft 1 b))))
    (fun k _ _ l r i => bif Nat.ble (Nat.succ i) k then
      bif Nat.beq i.succ k then ((l i).1,(r i).2) else l i else r i) t

theorem pairAt_same (t : Tape) (i : Nat) :
    pairAt t i = (t.entry i,(t.entry i.succ).label) := by
  induction t with
  | block => rfl
  | branch k l r il ir =>
    change (bif Nat.ble i.succ k then
      bif Nat.beq i.succ k then ((pairAt l i).1,(pairAt r i).2) else pairAt l i
      else pairAt r i) = _
    simp only [il,ir,Tape.entry,cond_eq_ite,Nat.ble_eq,Nat.beq_eq,Nat.succ_le_iff]
    by_cases hi : i < k
    · by_cases he : i.succ = k
      · simp only [ite_eq_left hi,ite_eq_left he,ite_eq_right (show ¬ i.succ < k by omega)]
      · simp only [ite_eq_left hi,ite_eq_right he,ite_eq_left (show i.succ < k by omega)]
    · simp only [ite_eq_right hi,ite_eq_right (show ¬ i.succ < k by omega)]

def unit (a : Nat) : Interval :=
  ⟨Nat.div 309485009821345068724781056 a, Nat.succ (Nat.div 309485009821345068724781055 a)⟩

theorem unit_same (a : Nat) : unit a = enclose 1 a := by rfl

def part (s m t : Nat) : Nat :=
  let sq := Nat.mul m m
  let v := Nat.mul (Nat.mul 1 1) (Nat.sub sq 1)
  let u := Nat.mul (Nat.mul (Nat.mul 10 m) s) (Nat.add (Nat.mul (Nat.mul 3 s) s) v)
  let k := Nat.mul (Nat.mul (Nat.mul (Nat.mul m v) 1) 1)
    (Nat.sub (Nat.mul (Nat.mul 3 m) m) 7)
  Nat.mul 309485009821345068724781056 (Nat.add (Nat.mul u t) k)

def den (s t : Nat) :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 15 s) s) s) s) t

def spanCost (a m : Nat) : Interval :=
  bif Nat.beq m 1 then unit a else
    let b := Nat.add a (Nat.mul 1 (Nat.sub m 1))
    let s := Nat.add a b
    ⟨Nat.div (part s m b) (den s b),Nat.succ (Nat.div (Nat.sub (part s m a) 1) (den s a))⟩

theorem spanCost_same (a m : Nat) : spanCost a m = harmonic a m 1 := by
  simp only [spanCost,harmonic,cond_eq_ite,Nat.beq_eq]
  rfl

def less (u v : Interval) : Interval := ⟨Nat.sub u.lo v.hi,Nat.sub u.hi v.lo⟩

def cover (a r : Nat) (h : Interval) : Site :=
  ⟨unit (Nat.sub (Nat.add a r) 1),less h (spanCost (Nat.succ a) r)⟩

theorem cover_same (a r : Nat) (h : Interval) : cover a r h = cap a r h := by
  rw [cover,spanCost_same]
  rfl

def take (skip : Nat) (closed todo : List Ticket) : Option (Site × Queue) :=
  List.rec (motive := fun _ => Nat → List Ticket → Option (Site × Queue))
    (fun _ _ => none)
    (fun t xs go d bs =>
      Ticket.rec (motive := fun _ => Option (Site × Queue))
        (fun u => bif Nat.beq d 0 then some (u,⟨xs,bs⟩) else go (Nat.sub d 1) (t::bs))
        (fun a c r h =>
          bif Nat.ble (Nat.succ d) c then
            let b := Nat.add a (Nat.mul d r)
            let rest := bif Nat.beq d 0 then bs else Ticket.panel a d r h :: bs
            let todo' := bif Nat.ble (Nat.succ (Nat.succ d)) c then
              Ticket.panel (Nat.add b r) (Nat.sub c (Nat.succ d)) r h :: xs else xs
            some (cover b r h, ⟨todo',rest⟩)
          else go (Nat.sub d c) (t::bs)) t)
    todo skip closed

theorem take_same (d : Nat) (bs xs : List Ticket) : take d bs xs = draw d bs xs := by
  induction xs generalizing d bs with
  | nil => rfl
  | cons t xs ih =>
    cases t with
    | box u =>
      change (bif Nat.beq d 0 then some (u,Queue.mk xs bs) else take (d-1) (.box u :: bs) xs) = _
      simp only [draw,cond_eq_ite,Nat.beq_eq,ih]
    | panel a c r h =>
      change (bif Nat.ble d.succ c then
        some (cover (a+d*r) r h, Queue.mk
          (bif Nat.ble d.succ.succ c then Ticket.panel (a+d*r+r) (c-(d+1)) r h :: xs else xs)
          (bif Nat.beq d 0 then bs else Ticket.panel a d r h :: bs))
        else take (d-c) (.panel a c r h :: bs) xs) = _
      simp only [draw,ih,cond_eq_ite,Nat.beq_eq,Nat.ble_eq,cover_same]
      rfl

def cutFast (p : Site) (a c : Nat) (q : Queue) : Option Queue :=
  let u := bif Nat.ble p.w.lo.succ p.h.lo then (⟨p.h,p.w⟩ : Site) else p
  let total := spanCost a c
  bif Nat.ble 1 a && Nat.ble 1 c && Nat.ble (unit a.succ).hi.succ u.h.lo &&
      Nat.ble total.hi.succ u.w.lo then
    some ⟨.panel a c 1 u.h :: .box ⟨less u.w total,u.h⟩ :: q.todo,q.closed⟩
  else none

theorem cutFast_same (p : Site) (a c : Nat) (q : Queue) :
    cutFast p a c q = cut p.wide a c q := by
  simp only [cutFast,cut,Site.wide,spanCost_same,unit_same,cond_eq_ite,Bool.and_eq_true,
    Nat.ble_eq,and_assoc]
  rfl

def quick (t : Tape) (n i : Nat) (q : Queue) (m : Nat) : Option (Nat × Queue) :=
  Nat.rec (motive := fun _ => Nat → Queue → Option (Nat × Queue))
    (fun k s => some (k,s))
    (fun _ go k s =>
      bif Nat.ble k.succ n then
        let item := pairAt t k
        let z := item.1
        match take z.skip s.closed s.todo with
        | none => none
        | some (u,v) =>
          match cutFast u z.label (Nat.sub item.2 z.label) v with
          | none => none
          | some r => go z.next r
      else none) m i q

theorem quick_same (t : Tape) (n i : Nat) (q : Queue) (m : Nat) :
    quick t n i q m = t.pulse n i q m := by
  induction m generalizing i q with
  | zero => rfl
  | succ m ih =>
    change (bif Nat.ble i.succ n then
      match take (pairAt t i).1.skip q.closed q.todo with
      | none => none
      | some (u,v) =>
        match cutFast u (pairAt t i).1.label ((pairAt t i).2-(pairAt t i).1.label) v with
        | none => none
        | some r => quick t n (pairAt t i).1.next r m
      else none) = _
    simp only [cond_eq_ite,Nat.ble_eq,Nat.succ_le_iff,pairAt_same,take_same,cutFast_same,ih,
      pulse,step,Tape.label,Tape.next,Tape.length]
    by_cases hi : i < n
    · simp only [ite_eq_left hi]
      cases he : draw (Tape.entry i t).skip q.closed q.todo with
      | none => rfl
      | some z => cases z; rfl
    · simp only [ite_eq_right hi]

end
end ReciprocalSeed.Bridge.Tape.Swift

namespace ReciprocalSeed.Bridge.Tape
open StairVolumes Swift
noncomputable section

def bill (t : Tape) (a : Axis) (n i : Nat) (q : Queue) (m j mask : Nat) (last : Bool) :=
  match quick t n i q m with
  | none => 0
  | some (k,v) =>
    if k = j then
      if last then Spool.deliver [] (a.rapid mask v.tickets)
      else Spool.deliver v.todo (a.rapid mask v.closed)
    else 0

theorem batch_same (t : Tape) (a : Axis) (n i : Nat) (q : Queue) (m j mask : Nat) (last : Bool) :
    t.bill a n i q m j mask last = t.stage a n i q m j mask last := by
  rw [Tape.bill,quick_same,stage]
  cases t.pulse n i q m with
  | none => rfl
  | some v => cases v; simp only [Axis.rapid_eq]

variable {t : Tape} {a : Axis} {n i j k m l mask z : Nat} {q : Queue} {ms : List Nat}

theorem paid_stop (h : t.bill a n i q m j mask true = z) (hz : 0 < z) :
    t.Logged a n i q m j [Spool.receipt z] :=
  logged_stop ((batch_same t a n i q m j mask true).symm.trans h) hz

theorem paid_next (h : t.bill a n i q m j mask false = z) (hz : 0 < z)
    (g : t.Logged a n j (Spool.pending z) l k ms) :
    t.Logged a n i q (m+l) k (ms++[Spool.receipt z]) :=
  logged_next ((batch_same t a n i q m j mask false).symm.trans h) hz g

end
end ReciprocalSeed.Bridge.Tape
end
