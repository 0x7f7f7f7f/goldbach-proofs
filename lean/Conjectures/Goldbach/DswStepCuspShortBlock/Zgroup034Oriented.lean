import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup014ChargeWindow
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup001Basic

section zOriented

/-! A fixed row quotient and a fixed column quotient give an isometric
translate of the continued-fraction operator. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {n : ℕ}

namespace Cell
variable (e : Cell K n) (l : Kˣ) (A Z : K[X])

def coreM : Arr K[X] := ⟨e.z,e.p,e.B,e.w⟩
def pivot := kc l*e.B
def frame := upper A * Arr.dil (kc l⁻¹) * e.coreM * Arr.dil (kc l) * upper Z

@[simp] lemma det_coreM : e.coreM.det=1 := by
  change e.z*e.w-e.p*e.B=1
  rw [mul_comm e.p,e.det]
  ring

@[simp] lemma det_frame : (e.frame l A Z).det=1 := by simp [frame]

@[simp] lemma frame_a : (e.frame l A Z).a=e.z+e.pivot l*A := by
  simp [frame,coreM,upper,Arr.dil,pivot,mul_comm,mul_assoc]

@[simp] lemma frame_b : (e.frame l A Z).b=kc l⁻¹*e.p+e.z*Z+A*e.w+e.pivot l*(A*Z) := by
  simp only [frame,coreM,upper,Arr.dil,pivot,mul_a,mul_b,mul_zero,
    one_mul,mul_one,add_zero,zero_add,add_mul]
  rw [mul_assoc (kc l⁻¹) e.z, mul_comm e.z (kc l),inv_kc_mul]
  ring

@[simp] lemma frame_c : (e.frame l A Z).c=e.pivot l := by
  simp [frame,coreM,upper,Arr.dil,pivot,mul_comm]

@[simp] lemma frame_d : (e.frame l A Z).d=e.w+e.pivot l*Z := by
  simp [frame,coreM,upper,Arr.dil,pivot,mul_comm,add_comm]

lemma pivot_ne : e.pivot l ≠ 0 := mul_ne_zero (kc_ne _) e.monic.ne_zero
lemma pivot_deg : (e.pivot l).natDegree=n := by rw [pivot,deg_kc,e.deg]
lemma pivot_lc : (e.pivot l).leadingCoeff=(l:K) := by
  rw [pivot,leadingCoeff_mul,kc,leadingCoeff_C,e.monic, mul_one]

end Cell

namespace Plane
variable {R : Type} [CommRing R] (π : K[X] →+* R) {F : Vec R}

omit [Fintype K] in
lemma op_dil (l : Kˣ) (F : Vec R) : op π (Arr.dil (kc l)) F = D π l F := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp [op_eval,Arr.dil]

lemma op_core (e : Cell K n) (F : Vec R) :
    op π e.coreM F = W (pull (act π e) F) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp [op_eval,Cell.coreM,Plane.act,add_comm]

lemma op_frame_sum (l : Kˣ) (A Z : K[X]) (F : Vec R) :
    (∑ e : Cell K n, op π (e.frame l A Z) F) =
      T (π Z) (D π l (W ((Fintype.card K:ℂ)^n • U π n (D π l⁻¹ (T (π A) F))))) := by
  rw [U_def,smul_inv_smul₀ (pow_ne_zero _ (q_ne K))]
  simp only [Cell.frame,op_mul,op_dil,op_upper,op_core,map_sum]

variable [Fintype R]

lemma op_frame_norm (hg : Gap π) (h : Regular F) (ht : total F = 0) (l : Kˣ) (A Z : K[X]) :
    ‖∑ e : Cell K n, op π (e.frame l A Z) F‖ ≤
      (Fintype.card K:ℝ)^n * (((n:ℝ)+1)*(14*amplitude K)*‖F‖) := by
  rw [op_frame_sum,T_norm,D_norm,W_norm,norm_smul,norm_pow,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := U_energy_bound π (hg.energy π) ((h.T (π A)).D π l⁻¹)
    (by rw [total_D,total_T,ht]) n
  rwa [D_norm,T_norm] at hh

end Plane
end DSWBlock

end

end zOriented

section zFrameInv

/-! Uniqueness and existence of the quotient and cell coordinates. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K]
variable {n : ℕ} {l l' : Kˣ} {A Z A' Z' : K[X]} {e e' : Cell K n} {N : Arr K[X]}

omit [Fintype K] in
lemma arr_eq_of_acd {M : Arr K[X]} (h : M.det=N.det) (hn : N.c ≠ 0)
    (ha : M.a=N.a) (hc : M.c=N.c) (hd : M.d=N.d) : M=N := by
  rw [Arr.det,Arr.det,ha,hc,hd] at h
  exact Arr.ext ha (mul_right_cancel₀ hn (by linear_combination -h)) hc hd

lemma residue_unique {x y c : K[X]} (hc : c ≠ 0) (hx : x ∈ V K c.natDegree)
    (hy : y ∈ V K c.natDegree) (he : x+c*A=y+c*Z) : x=y ∧ A=Z := by
  have h : x=y := (dvd_sub_iff hc hx hy).mp ⟨Z-A,by linear_combination he⟩
  rw [h] at he
  exact ⟨h,mul_left_cancel₀ hc (add_left_cancel he)⟩

lemma frame_inj (he : e.frame l A Z=e'.frame l' A' Z') :
    l=l' ∧ A=A' ∧ Z=Z' ∧ e=e' := by
  have hc := congrArg Arr.c he
  have ha := congrArg Arr.a he
  have hd := congrArg Arr.d he
  rw [Cell.frame_c,Cell.frame_c] at hc
  rw [Cell.frame_a,Cell.frame_a,← hc] at ha
  rw [Cell.frame_d,Cell.frame_d,← hc] at hd
  obtain ⟨hz,hA⟩ := residue_unique (e.pivot_ne l)
    (by rw [e.pivot_deg]; exact e.hz) (by rw [e.pivot_deg]; exact e'.hz) ha
  obtain ⟨hw,hZ⟩ := residue_unique (e.pivot_ne l)
    (by rw [e.pivot_deg]; exact e.hw) (by rw [e.pivot_deg]; exact e'.hw) hd
  have hl : l=l' := Units.ext (by rw [← e.pivot_lc l,hc,e'.pivot_lc])
  subst l'
  exact ⟨rfl,hA,hZ,Cell.ext (mul_left_cancel₀ (kc_ne _) hc) hw hz⟩

lemma exists_frame (h : N.det=1) (hc : N.c ≠ 0) (he : N.c.natDegree=n) :
    ∃ (l : Kˣ) (A Z : K[X]) (e : Cell K n), e.frame l A Z=N := by
  let l := Units.mk0 _ (leadingCoeff_ne_zero.mpr hc)
  let B := kc l⁻¹*N.c
  have hb : B ∈ M K n := mem_M.mpr ⟨normalize_monic hc,by unfold B; rw [deg_kc,he]⟩
  have hu : kc l * B = N.c := kc_mul _ _
  have hd : B ∣ N.a % N.c * (N.d % N.c)-1 := by
    apply dvd_trans (show B ∣ N.c by rw [← hu]; exact dvd_mul_left _ _)
    have hs : N.c ∣ N.a*N.d-1 := ⟨N.b,by rw [Arr.det] at h; linear_combination h⟩
    convert dvd_add (dvd_mul_of_dvd_left (mod_dvd_sub N.a N.c) (N.d % N.c))
      (dvd_add (dvd_mul_of_dvd_right (mod_dvd_sub N.d N.c) N.a) hs) using 1
    ring
  let e : Cell K n := ⟨B,N.d % N.c,N.a % N.c,hb,he ▸ mod_mem hc _,he ▸ mod_mem hc _,hd⟩
  refine ⟨l,N.a/N.c,N.d/N.c,e,arr_eq_of_acd (by rw [Cell.det_frame,h]) hc ?_ ?_ ?_⟩
  · rw [Cell.frame_a,show e.pivot l=N.c from hu]
    exact EuclideanDomain.mod_add_div _ _
  · rw [Cell.frame_c]
    exact hu
  · rw [Cell.frame_d,show e.pivot l=N.c from hu]
    exact EuclideanDomain.mod_add_div _ _

end DSWBlock

end

end zFrameInv

section zFrameBound

/-! Degree constraints in the quotient coordinates. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] {n u v i j : ℕ} {A Z c : K[X]}

lemma slot_pivot (hc : c ≠ 0) (hd : c.natDegree=n) :
    Slot u i (c*A) ↔ Slot u (i+n) A := by
  by_cases hn : A=0
  · simp [hn]
  simp only [Slot,mul_ne_zero hc hn,hn,false_or,natDegree_mul hc hn,hd]
  omega

lemma rim_pivot (hd : c.natDegree=n) (h : Slot u (i+n) A) :
    rim u i (c*A) = c.leadingCoeff*rim u (i+n) A := by
  have hc' : Slot n 0 c := .inr (by omega)
  have hh := rim_times hc' h
  have he : rim n 0 c=c.leadingCoeff := rim_eq (by omega)
  rw [he] at hh
  rw [← hh]
  exact rim_shift _ (by omega)

lemma slot_cut (hc : Slot u i c) : Slot u i (c+A) ↔ Slot u i A :=
  ⟨fun h => by simpa using h.sub hc, fun h => hc.add h⟩

structure Tokens (u v i j n : ℕ) (A Z : K[X]) : Prop where
  left : Slot u (i+n) A
  right : Slot v (j+n) Z
  both : Slot u (j+n) (A*Z)

variable [Fintype K]
lemma slot_v {z : K[X]} (hz : z ∈ V K n) (h : n+i ≤ u) :
    Slot u i z ∧ rim u i z = 0 := by
  rcases mem_iff.mp hz with h₁|h₁
  · simp [h₁]
  exact ⟨.inr (by omega),rim_lt (by omega)⟩

namespace Cell
variable (e : Cell K n) (l : Kˣ)

lemma shift_parts (hu : v ≤ u) (hi : j ≤ i) (hn : n+i ≤ v)
    (ha : Slot u (i+n) A) (hz : Slot v (j+n) Z) :
    Slot u j (kc l⁻¹*e.p) ∧ Slot u j (e.z*Z) ∧ Slot u j (A*e.w) := by
  have h₁ := (slot_v e.hz (i := 0) (u := n) (by omega)).1
  have h₂ := (slot_v e.hw (i := 0) (u := n) (by omega)).1
  exact ⟨.inr (by rw [deg_kc]; have := e.deg_p; omega),
    (h₁.times hz).mono (by omega),(ha.times h₂).mono (by omega)⟩

lemma shape_frame (hu : v ≤ u) (hi : j ≤ i) (hn : n+i ≤ v) :
    Shape u v i j (e.frame l A Z) ↔ Tokens u v i j n A Z := by
  have ha : Slot u i (e.frame l A Z).a ↔ Slot u (i+n) A := by
    rw [frame_a,slot_cut (slot_v e.hz (by omega)).1,slot_pivot (e.pivot_ne l) (e.pivot_deg l)]
  have hd : Slot v j (e.frame l A Z).d ↔ Slot v (j+n) Z := by
    rw [frame_d,slot_cut (slot_v e.hw (by omega)).1,slot_pivot (e.pivot_ne l) (e.pivot_deg l)]
  have hb (h₁ : Slot u (i+n) A) (h₂ : Slot v (j+n) Z) :
      Slot u j (e.frame l A Z).b ↔ Slot u (j+n) (A*Z) := by
    obtain ⟨hp,hz,hw⟩ := e.shift_parts l hu hi hn h₁ h₂
    rw [frame_b,slot_cut ((hp.add hz).add hw),slot_pivot (e.pivot_ne l) (e.pivot_deg l)]
  constructor
  · intro h
    exact ⟨ha.mp h.a,hd.mp h.d,(hb (ha.mp h.a) (hd.mp h.d)).mp h.b⟩
  intro h
  exact ⟨ha.mpr h.left,(hb h.left h.right).mpr h.both,
    .inr (by rwa [frame_c,pivot_deg]),hd.mpr h.right⟩

end Cell
end DSWBlock

end

end zFrameBound

section zFrameEdge

/-! Inside a fixed quotient class, the leading matrix is independent of the
continued-fraction cell. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cell
variable {K : Type} [Field K] [Fintype K] {n u v i j : ℕ} {A Z : K[X]}
variable (e e' : Cell K n) (l : Kˣ)

lemma rim_short_mul {z b : K[X]} (hz : z ∈ V K n) (hb : Slot v (j+n) b) (h : v ≤ u) :
    rim u j (z*b) = 0 := by
  rcases mem_iff.mp hz with hh|hh
  · simp [hh]
  rcases hb with hb|hb
  · simp [hb]
  have hd : (z*b).natDegree ≤ z.natDegree+b.natDegree := natDegree_mul_le
  exact rim_lt (by omega)

lemma rim_p (hn : 0 < n) (ht : n+j ≤ u) : rim u j (kc l⁻¹ * e.p) = 0 := by
  have h : e.p ∈ V K n := V_subset (e.w_lt hn).le (e.short_p hn)
  exact (slot_v (V_scale h _) ht).2

lemma edge_frame (hu : v ≤ u) (hi : j ≤ i) (hn : n+i ≤ v)
    (h : Tokens u v i j n A Z) :
    edge u v i j (e.frame l A Z) = edge u v i j (e'.frame l A Z) := by
  by_cases hz : n=0
  · subst n
    rw [Subsingleton.elim e e']
  have hh (f : Cell K n) :
      rim u j (f.frame l A Z).b=(l:K)*rim u (j+n) (A*Z) := by
    have hw : rim u j (A*f.w) = 0 := by
      rw [mul_comm]
      exact rim_short_mul f.hw (h.left.mono (s := u) (by omega)) le_rfl
    rw [frame_b,rim_add,rim_add,rim_add,f.rim_p l (by omega) (by omega),
      rim_short_mul f.hz h.right hu,hw,rim_pivot (f.pivot_deg l) h.both,
      f.pivot_lc,zero_add,zero_add,zero_add]
  apply Arr.ext
  · change rim u i (e.frame l A Z).a = rim u i (e'.frame l A Z).a
    rw [frame_a,frame_a,rim_add,rim_add,(slot_v e.hz (by omega)).2,
      (slot_v e'.hz (by omega)).2,rim_pivot (e.pivot_deg l) h.left,
      rim_pivot (e'.pivot_deg l) h.left,e.pivot_lc,e'.pivot_lc]
  · exact (hh e).trans (hh e').symm
  · change rim v i (e.frame l A Z).c = rim v i (e'.frame l A Z).c
    rw [frame_c,frame_c]
    rcases hn.eq_or_lt with he|he
    · rw [rim_eq (p := e.pivot l) (by rwa [pivot_deg]),rim_eq (p := e'.pivot l)
        (by rwa [pivot_deg]),e.pivot_lc,e'.pivot_lc]
    rw [rim_lt (p := e.pivot l) (by rwa [pivot_deg]),rim_lt (p := e'.pivot l)
      (by rwa [pivot_deg])]
  · change rim v j (e.frame l A Z).d = rim v j (e'.frame l A Z).d
    rw [frame_d,frame_d,rim_add,rim_add,(slot_v e.hw (by omega)).2,
      (slot_v e'.hw (by omega)).2,rim_pivot (e.pivot_deg l) h.right,
      rim_pivot (e'.pivot_deg l) h.right,e.pivot_lc,e'.pivot_lc]

end DSWBlock.Cell

end

end zFrameEdge

section zQuotients

/-! Counting the admissible pairs of polynomial quotients with a bound on
their product. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {n u v i j m : ℕ} {A Z : K[X]} {P : Arr K → Prop}

def rectangles (K : Type) [Field K] [Fintype K] (m : ℕ) :=
  (range (m+1)).biUnion fun a => V K (a+1) ×ˢ V K (m-a+1)

lemma mem_rectangles (h : A.natDegree+Z.natDegree ≤ m) :
    (A,Z) ∈ rectangles K m := by
  refine mem_biUnion.mpr ⟨A.natDegree,mem_range.mpr (by omega),
    mem_product.mpr ⟨mem_iff.mpr (.inr (by dsimp; omega)),mem_iff.mpr (.inr (by dsimp; omega))⟩⟩

lemma Tokens.rect (h : Tokens u v i j n A Z) (hu : v ≤ u) (hi : j ≤ i) :
    (A,Z) ∈ rectangles K (u-(j+n)) := by
  apply mem_rectangles
  by_cases hA : A=0
  · rw [hA,natDegree_zero]
    rcases h.right with hh|hh
    · simp [hh]
    omega
  by_cases hZ : Z=0
  · rw [hZ,natDegree_zero]
    have hh := h.left.resolve_left hA
    omega
  have hh := h.both.resolve_left (mul_ne_zero hA hZ)
  rw [natDegree_mul hA hZ] at hh
  omega

lemma card_rectangles (K : Type) [Field K] [Fintype K] (m : ℕ) :
    (rectangles K m).card ≤ (m+1)*Fintype.card K^(m+2) := by
  unfold rectangles
  apply card_biUnion_le.trans
  conv_rhs => lhs; rw [← card_range (m+1)]
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  rw [card_product,CuspWindow.count,CuspWindow.count,← pow_add]
  have he := mem_range.mp ha
  rw [show a+1+(m-a+1)=m+2 by omega]

abbrev Key (K : Type) [Field K] := Kˣ × K[X] × K[X]

def keys (u v i j n : ℕ) (P : Arr K → Prop) : Finset (Key K) :=
  (univ ×ˢ rectangles K (u-(j+n))).filter fun k =>
    ∃ e : Cell K n, e.frame k.1 k.2.1 k.2.2 ∈ packet u v i j 1 P

lemma mem_keys (hu : v ≤ u) (hi : j ≤ i) (hn : n+i ≤ v)
    {l : Kˣ} (e : Cell K n) :
    (l,A,Z) ∈ keys u v i j n P ↔ e.frame l A Z ∈ packet u v i j 1 P := by
  constructor
  · intro h
    obtain ⟨_,f,hf⟩ := mem_filter.mp h
    change f.frame l A Z ∈ packet u v i j 1 P at hf
    obtain ⟨_,hs,hp⟩ := mem_packet.mp hf
    have ht := (f.shape_frame l hu hi hn).mp hs
    refine mem_packet.mpr ⟨e.det_frame l A Z,(e.shape_frame l hu hi hn).mpr ht,?_⟩
    rwa [e.edge_frame f l hu hi hn ht]
  intro h
  have ht := (e.shape_frame l hu hi hn).mp (mem_packet.mp h).2.1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,ht.rect hu hi⟩,e,h⟩

lemma card_keys (u v i j n : ℕ) (P : Arr K → Prop) :
    (keys u v i j n P).card ≤
      Fintype.card K*((u-(j+n)+1)*Fintype.card K^(u-(j+n)+2)) := by
  apply (card_filter_le _ _).trans
  rw [card_product,card_univ]
  exact Nat.mul_le_mul (Fintype.card_le_of_injective Units.val Units.val_injective)
    (card_rectangles K _)

end DSWBlock

end

end zQuotients

section zBands

/-! Layers of the determinant-one packet, indexed by the degree of the
lower-left entry. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {n u v i j : ℕ} {P : Arr K → Prop}

def zone (u v i j n : ℕ) (P : Arr K → Prop) :=
  (packet u v i j 1 P).filter (fun N => N.c ≠ 0 ∧ N.c.natDegree=n)

def triangular (u v i j : ℕ) (P : Arr K → Prop) :=
  (packet u v i j 1 P).filter (fun N => N.c = 0)

lemma zone_small {N : Arr K[X]} (h : N ∈ zone u v i j n P) : n+i ≤ v := by
  obtain ⟨h,hc,hd⟩ := mem_filter.mp h
  rw [← hd]
  exact (mem_packet.mp h).2.1.c.resolve_left hc

lemma card_triangular (u v i j : ℕ) (P : Arr K → Prop) :
    (triangular u v i j P).card ≤ Fintype.card K^(u-j+3) := by
  let S := V K 1 ×ˢ V K (u-j+1) ×ˢ V K 1
  have h : triangular u v i j P ⊆ S.image fun p => (⟨p.1,p.2.1,0,p.2.2⟩ : Arr K[X]) := by
    intro N hN
    obtain ⟨hN,hc⟩ := mem_filter.mp hN
    obtain ⟨hd,hs,_⟩ := mem_packet.mp hN
    rw [Arr.det,hc,mul_zero,sub_zero] at hd
    have he := congrArg natDegree hd
    have hz : N.a*N.d ≠ 0 := hd ▸ one_ne_zero
    rw [natDegree_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),natDegree_one] at he
    have ha : N.a ∈ V K 1 := mem_iff.mpr (.inr (by omega))
    have hb : N.b ∈ V K (u-j+1) := mem_iff.mpr (hs.b.imp_right (fun _ => by omega))
    have hd' : N.d ∈ V K 1 := mem_iff.mpr (.inr (by omega))
    exact mem_image.mpr ⟨(N.a,N.b,N.d),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hd'⟩⟩,
      Arr.ext rfl rfl hc.symm rfl⟩
  apply ((card_le_card h).trans card_image_le).trans
  simp only [S,card_product,CuspWindow.count,← pow_add]
  rw [show 1+(u-j+1+1)=u-j+3 by omega]

variable {E : Type} [AddCommMonoid E]

lemma sum_zone (hu : v ≤ u) (hi : j ≤ i) (hn : n+i ≤ v) (P : Arr K → Prop)
    (f : Arr K[X] → E) :
    (∑ N ∈ zone u v i j n P, f N) = ∑ k ∈ keys u v i j n P,
      ∑ e : Cell K n, f (e.frame k.1 k.2.1 k.2.2) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun x _ => x.2.frame x.1.1 x.1.2.1 x.1.2.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨⟨l,A,Z⟩,e⟩ h
    refine mem_filter.mpr ⟨(mem_keys hu hi hn e).mp (mem_product.mp h).1,?_⟩
    simp only [Cell.frame_c]
    exact ⟨e.pivot_ne _,e.pivot_deg _⟩
  · rintro ⟨⟨l,A,Z⟩,e⟩ _ ⟨⟨l',A',Z'⟩,e'⟩ _ h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := frame_inj (e := e) (e' := e') (l := l) (l' := l')
      (A := A) (A' := A') (Z := Z) (Z' := Z') h
    rfl
  intro N h
  obtain ⟨h,hc,hd⟩ := mem_filter.mp h
  obtain ⟨l,A,Z,e,rfl⟩ := exists_frame (mem_packet.mp h).1 hc hd
  exact ⟨((l,A,Z),e),mem_product.mpr ⟨(mem_keys hu hi hn e).mpr h,mem_univ _⟩,rfl⟩

lemma split_piece (u v i j : ℕ) (P : Arr K → Prop) (f : Arr K[X] → E) :
    (∑ N ∈ packet u v i j 1 P, f N) = (∑ N ∈ triangular u v i j P, f N) +
      ∑ n ∈ range (v-i+1), ∑ N ∈ zone u v i j n P, f N := by
  rw [← sum_filter_add_sum_filter_not (packet u v i j 1 P) (fun N => N.c=0)]
  congr 1
  let S := (packet u v i j 1 P).filter (fun N => ¬ N.c=0)
  have hm : ∀ N ∈ S, N.c.natDegree ∈ range (v-i+1) := by
    intro N hN
    obtain ⟨h,hc⟩ := mem_filter.mp hN
    have := (mem_packet.mp h).2.1.c.resolve_left hc
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun n _ => by simp only [S,zone,filter_filter,ne_eq]

end DSWBlock

end

end zBands

section zUnitPiece

/-! Control of every determinant-one packet by the gap at infinity. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F : Vec R} {n u v i j : ℕ}

lemma triangular_estimate (u v i j : ℕ) (P : Arr K → Prop) (F : Vec R) :
    ‖∑ N ∈ DSWBlock.triangular u v i j P, op π N F‖ ≤
      (Fintype.card K:ℝ)^(u-j+3)*‖F‖ := by
  apply (norm_sum_le _ _).trans
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_triangular u v i j P)
  rw [Nat.cast_pow] at h
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg F))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro N hn
  exact le_of_eq (op_norm π 
    (by rw [(mem_packet.mp (mem_filter.mp hn).1).1,map_one]
        exact isUnit_one) F)

lemma amp_pos (K : Type) [Field K] [Fintype K] : 0 < amplitude K :=
  lt_of_lt_of_le (by positivity) (amplitude_q K)

lemma zone_estimate (hg : Gap π) (h : Regular F) (ht : total F = 0)
    (hu : v ≤ u) (hi : j ≤ i) (n : ℕ) (P : Arr K → Prop) :
    ‖∑ N ∈ zone u v i j n P, op π N F‖ ≤
      (Fintype.card K:ℝ)^(u-j+3)*((u:ℝ)+1)^2*(14*amplitude K)*‖F‖ := by
  have ha := amp_pos K
  by_cases hn : n+i ≤ v
  · rw [sum_zone hu hi hn]
    apply (norm_sum_le _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ _ fun k _ =>
      op_frame_norm (n := n) π hg h ht k.1 k.2.1 k.2.2)
    rw [nsmul_eq_mul]
    have hc := Nat.cast_le (α := ℝ) |>.mpr (card_keys u v i j n P)
    push_cast at hc
    apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
    let q := (Fintype.card K:ℝ)
    calc
      _ = q^(u-j+3)*((↑(u-(j+n)):ℝ)+1)*((n:ℝ)+1)*(14*amplitude K)*‖F‖ := by
        rw [show u-j+3 = 1+(u-(j+n)+2)+n by omega,pow_add _ _ n,
          pow_add _ 1,pow_one]
        unfold q
        ring
      _ ≤ _ := by
        rw [sq,← mul_assoc (q^(u-j+3))]
        gcongr <;> omega
  have he : zone u v i j n P=∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx => hn (zone_small hx)
  rw [he,sum_empty,norm_zero]
  positivity

def unitCost (K : Type) [Field K] [Fintype K] (u : ℕ) :=
  (Fintype.card K:ℝ)^3 * (1+((u:ℝ)+1)^3*(14*amplitude K))

lemma unitCost_pos (K : Type) [Field K] [Fintype K] (u : ℕ) : 0 < unitCost K u := by
  have := amp_pos K
  unfold unitCost
  positivity

theorem piece_one_bound (hg : Gap π) (h : Regular F) (ht : total F = 0)
    (hu : v ≤ u) (hi : j ≤ i) (P : Arr K → Prop) :
    ‖piece π u v i j 1 P F‖ ≤ unitCost K u*(Fintype.card K:ℝ)^(u-j)*‖F‖ := by
  have ha := amp_pos K
  rw [piece,split_piece]
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add (triangular_estimate π u v i j P F)
    ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun n _ =>
      zone_estimate π hg h ht hu hi n P)))
  rw [card_range,nsmul_eq_mul, Nat.cast_add,Nat.cast_one]
  have hx : (↑(v-i):ℝ)+1 ≤ (u:ℝ)+1 := by gcongr; omega
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (by positivity)))
  rw [unitCost,pow_add]
  exact le_of_eq (by ring)

end DSWBlock.Plane

end

end zUnitPiece

section zHeckeFactor

/-! Separation of the two local bounds. Only the finite factor needs to
control the degree of the actual determinant. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F : Vec R} {u v s t i j : ℕ} {H : K[X]} {L : ℝ}

def LocalCap (s t : ℕ) (H : K[X]) (L : ℝ) : Prop :=
  ∀ (i j : ℕ), j ≤ i → ∀ D : Arr K, ∀ F : Vec R, Regular F → total F = 0 →
    ‖hecke π i j s t H D F‖ ≤ L*(Fintype.card K:ℝ)^i*‖F‖

lemma aut_cancel (K : Type) [Field K] [Fintype K] (hj : j ≤ i) (hv : j ≤ u) :
    invAut K (i,j)*(Fintype.card K:ℝ)^i*(Fintype.card K:ℝ)^(u-j) ≤ (Fintype.card K:ℝ)^u := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_autos K i j)
  rw [Nat.cast_pow] at hc
  rw [mul_assoc,← pow_add,show i+(u-j)=i-j+u by omega,pow_add]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by positivity))
    (show 0 ≤ invAut K (i,j) by unfold invAut; positivity))
  rw [invAut,inv_mul_cancel_left₀ (card_autos_pos K i j).ne']

lemma local_step (hg : Gap π) (h : Regular F) (ht : total F = 0)
    (hu : v ≤ u) (hl : 0 ≤ L) (hc : LocalCap π s t H L)
    (hp : (i,j) ∈ types u v) (P : Arr K → Prop) (D : Arr K) :
    invAut K (i,j) * ‖hecke π i j s t H D (piece π u v i j 1 P F)‖ ≤
      L*unitCost K u*(Fintype.card K:ℝ)^u*‖F‖ := by
  obtain ⟨_,hv,hj⟩ := mem_types.mp hp
  have hn : 0 ≤ invAut K (i,j) := by unfold invAut; positivity
  have ha := unitCost_pos K u
  apply (mul_le_mul_of_nonneg_left ((hc i j hj D _ (piece_regular π h _ _ _ _ _ _)
    (piece_total π ht _ _ _ _ _)).trans (mul_le_mul_of_nonneg_left
      (piece_one_bound π hg h ht hu hj _) (by positivity))) hn).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (aut_cancel K hj (hv.trans hu)) (by positivity)) (norm_nonneg F))
  exact le_of_eq (by ring)

lemma local_sum (hg : Gap π) (h : Regular F) (ht : total F = 0)
    (hu : v ≤ u) (hl : 0 ≤ L) (hc : LocalCap π s t H L)
    {p : ℕ × ℕ} (hp : p ∈ types u v) (P : Arr K → Prop) :
    ‖invAut K p • ∑ D : Arr K, hecke π p.1 p.2 s t H D
        (piece π u v p.1 p.2 1 (fun A => P (A*D)) F)‖ ≤
    (Fintype.card (Arr K):ℝ) * (L*unitCost K u*(Fintype.card K:ℝ)^u*‖F‖) := by
  obtain ⟨i,j⟩ := p
  rw [smul_sum,← card_univ,← nsmul_eq_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_card_nsmul _ _ _ fun D _ => ?_
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ invAut K (i,j) by unfold invAut; positivity)]
  exact local_step π hg h ht hu hl hc hp _ D

def globalCost (K : Type) [Field K] [Fintype K] (u : ℕ) :=
  ((u:ℝ)+1)^2 * (Fintype.card (Arr K):ℝ) * unitCost K u

lemma globalCost_nonneg (K : Type) [Field K] [Fintype K] (u : ℕ) : 0 ≤ globalCost K u := by
  have := unitCost_pos K u
  unfold globalCost
  positivity

theorem piece_bound (hg : Gap π) (h : Regular F) (ht : total F = 0)
    (hu : v ≤ u) (hH : H ≠ 0) (hl : 0 ≤ L) (hc : LocalCap π s t H L) (P : Arr K → Prop) :
    ‖piece π u v s t H P F‖ ≤ globalCost K u*L*(Fintype.card K:ℝ)^u*‖F‖ := by
  rw [decompose_piece π hu hH]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ _ (fun _ hp => local_sum π hg h ht hu hl hc hp P))
  have ha := unitCost_pos K u
  have hh : (types u v).card ≤ (u+1)^2 := by
    apply (card_filter_le _ _).trans
    rw [card_product,card_range,card_range,sq]
    exact Nat.mul_le_mul_left _ (by omega)
  have hx := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at hx
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hx (by positivity)).trans
  unfold globalCost
  exact le_of_eq (by ring)

end DSWBlock.Plane

end

end zHeckeFactor

section zUnsieve

/-! Divisor convolution and its inverse on monic associates. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] {a b c : K[X]}

lemma poly_cancel (ha : a ≠ 0) (b : K[X]) : a*b/a = b := by
  apply mul_left_cancel₀ ha
  exact EuclideanDomain.mul_div_cancel' ha (dvd_mul_right _ _)

lemma monic_quotient (hc : c.Monic) (hb : b.Monic) (hd : b ∣ c) :
    (c/b).Monic := by
  apply Monic.of_mul_monic_left hb
  rwa [EuclideanDomain.mul_div_cancel' hb.ne_zero hd]

lemma prod_dvd_iff (hb : b ≠ 0) (hd : b ∣ c) : b*a ∣ c ↔ a ∣ c/b := by
  have hh := mul_dvd_mul_iff_left hb (b := a) (c := c/b)
  rwa [EuclideanDomain.mul_div_cancel' hb hd] at hh

variable [Fintype K]

lemma divs_quotient (hc : c.Monic) (hb : b ∈ divs c) :
    (c/b).Monic ∧ b*(c/b) = c := by
  obtain ⟨hm,hd⟩ := (divs_mem hc.ne_zero).mp hb
  exact ⟨monic_quotient hc hm hd,EuclideanDomain.mul_div_cancel' hm.ne_zero hd⟩

lemma divs_product (hc : c.Monic) (hb : b ∈ divs c) (ha : a ∈ divs (c/b)) :
    b*a ∈ divs c ∧ a ∈ divs (b*a) := by
  obtain ⟨hm,hd⟩ := (divs_mem hc.ne_zero).mp hb
  obtain ⟨hn,he⟩ := (divs_mem (monic_quotient hc hm hd).ne_zero).mp ha
  have hprod := hm.mul hn
  exact ⟨(divs_mem hc.ne_zero).mpr ⟨hprod,(prod_dvd_iff hm.ne_zero hd).mpr he⟩,
    (divs_mem hprod.ne_zero).mpr ⟨hn,dvd_mul_left _ _⟩⟩

lemma sum_divs_prod (hc : c.Monic) (f : K[X] → K[X] → ℂ) :
    (∑ b ∈ divs c, ∑ a ∈ divs (c/b), f (b*a) a) =
    ∑ e ∈ divs c, ∑ a ∈ divs e, f e a := by
  rw [sum_sigma' (σ := fun _ => K[X]),sum_sigma' (σ := fun _ => K[X])]
  refine sum_bij (fun x _ => ⟨x.1*x.2,x.2⟩) ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    obtain ⟨hb,ha⟩ := mem_sigma.mp hx
    exact mem_sigma.mpr (divs_product hc hb ha)
  · rintro ⟨b,a⟩ hx ⟨e,u⟩ _ he
    obtain ⟨hb,ha⟩ := mem_sigma.mp hx
    have hn := ((divs_mem (divs_quotient hc hb).1.ne_zero).mp ha).1.ne_zero
    have h : b*a = e*u := congrArg Sigma.fst he
    have h' : a = u := congrArg (fun x : Σ _ : K[X], K[X] => x.2) he
    subst u
    have hb' : b = e := mul_right_cancel₀ hn h
    rw [hb']
  · rintro ⟨e,a⟩ hx
    obtain ⟨he,ha⟩ := mem_sigma.mp hx
    change e ∈ divs c at he
    change a ∈ divs e at ha
    obtain ⟨hm,hd⟩ := (divs_mem hc.ne_zero).mp he
    obtain ⟨hn,hu⟩ := (divs_mem hm.ne_zero).mp ha
    obtain ⟨b,rfl⟩ := hu
    have hb := Monic.of_mul_monic_left hn hm
    have hd' : b ∣ c := (dvd_mul_left b a).trans hd
    refine ⟨⟨b,a⟩,mem_sigma.mpr ⟨(divs_mem hc.ne_zero).mpr ⟨hb,hd'⟩,?_⟩,?_⟩
    · exact (divs_mem (monic_quotient hc hb hd').ne_zero).mpr
        ⟨hn,(prod_dvd_iff hb.ne_zero hd').mp (by rwa [mul_comm])⟩
    · simp [mul_comm]

def mu (a : K[X]) : ℂ := UniqueFactorizationMonoid.moebius a

lemma unsieve (hc : c.Monic) (f : K[X] → ℂ) :
    (∑ b ∈ divs c, ∑ a ∈ divs (c/b), mu a * f (b*a)) = f 1 := by
  rw [sum_divs_prod hc (fun e a => mu a * f e)]
  have h1 : (1:K[X]) ∈ divs c := (divs_mem hc.ne_zero).mpr ⟨monic_one,one_dvd _⟩
  rw [sum_eq_single_of_mem 1 h1]
  · simp only [mu,← sum_mul,← Int.cast_sum,OddEulerRemoval.sum_moebius_divs monic_one,
      ite_true,Int.cast_one,one_mul]
  · intro e he hn
    have hm := ((divs_mem hc.ne_zero).mp he).1
    simp only [mu,← sum_mul,← Int.cast_sum,OddEulerRemoval.sum_moebius_divs hm,
      ite_eq_right hn,Int.cast_zero,zero_mul]

end DSWBlock

end

end zUnsieve
