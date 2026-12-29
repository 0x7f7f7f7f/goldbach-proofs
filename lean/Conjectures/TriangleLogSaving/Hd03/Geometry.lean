import Conjectures.TriangleLogSaving.Hd03.Parameters
import Conjectures.TriangleLogSaving.Hd03.WalkSetup
import Mathlib.Data.Nat.ModEq

-- GraphUnique
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

private theorem edge_factor {Y X p a : ℕ} (hy : 0 < Y) (hx : 0 < X)
    (hp : p ≤ X^2*Y^6) (ha : X^3 ≤ p*a) : X ≤ Y^7*a := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hx 2)
  calc
    _ = X^3 := by ring
    _ ≤ p*a := ha
    _ ≤ X^2*Y^7*a := Nat.mul_le_mul_right _
      (hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))))
    _ = _ := mul_assoc _ _ _

theorem edge_valid {Y X n : ℕ} {h g : Slot → ℕ} {e : Edge} (hy : 100 ≤ Y) (hx : 5 ≤ X)
    (he : Admissible Y X n h g e) : Walk.Valid Y X n e.1.1 e.2.1 := by
  obtain ⟨hl,hr,hpl,hpu,hql,hqu,hn⟩ := he
  have hy0 : 0 < Y := lt_of_lt_of_le (by decide) hy
  have hx0 : 0 < X := lt_of_lt_of_le (by decide) hx
  have hp : e.1.1 ≤ X^2*Y^6 := hpu.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy0 (by decide)))
  have hq : e.2.1 ≤ X^2*Y^6 := hqu.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy0 (by decide)))
  have hqp : e.2.1 < e.1.1 := by
    apply lt_of_le_of_lt hqu
    apply lt_of_lt_of_le _ hpl
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀
      (lt_of_lt_of_le (by decide : 1 < (100:ℕ)) hy) (by decide)) (pow_pos hx0 2)
  refine ⟨hl.prime, hr.prime, (Nat.le_mul_of_pos_right _ (pow_pos hy0 3)).trans hpl,
    (Nat.le_mul_of_pos_right _ hy0).trans hql, hp, hq, hqp.ne', e.1.2, e.2.2,
    edge_factor hy0 hx0 hp hl.low, edge_factor hy0 hx0 hq hr.low, hl.bound, hr.bound, ?_⟩
  rw [mul_comm e.1.2, mul_comm e.2.2]
  exact hn

theorem edge_unique {Y X n : ℕ} {h g : Slot → ℕ} {e f : Edge} (hy : 100 ≤ Y) (hx : 5 ≤ X)
    (he : Admissible Y X n h g e) (hf : Admissible Y X n h g f)
    (hk : (e.1.1,e.2.1) = (f.1.1,f.2.1)) : e = f := by
  obtain ⟨hp,hq,hpl,_,_,_,hne,_⟩ := edge_valid hy hx he
  obtain ⟨h1,h2⟩ := Prod.mk.inj hk
  have hcp := (Nat.coprime_primes hp hq).mpr hne
  have heq : e.1.1*e.1.2 + e.2.1*e.2.2 = e.1.1*f.1.2 + e.2.1*f.2.2 := by
    have h' := he.2.2.2.2.2.2.trans hf.2.2.2.2.2.2.symm
    unfold val at h'
    rwa [← h1, ← h2] at h'
  have hm : e.2.1*e.2.2 ≡ e.2.1*f.2.2 [MOD e.1.1] := by
    have hh : e.1.1*e.1.2 + e.2.1*e.2.2 ≡ e.2.1*f.2.2 [MOD e.1.1] := by
      rw [heq]
      exact Nat.ModEq.modulus_mul_add
    exact Nat.ModEq.modulus_mul_add.symm.trans hh
  have hlt : 4*X < e.1.1 := by
    apply lt_of_lt_of_le _ hpl
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right hx (lt_of_lt_of_le (by decide) hx)
  have hb := (hm.cancel_left_of_coprime hcp.gcd_eq_one).eq_of_lt_of_lt
    (he.2.1.bound.trans_lt hlt) (hf.2.1.bound.trans_lt hlt)
  rw [hb] at heq
  have ha := Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel heq)
  exact Prod.ext (Prod.ext h1 ha) (Prod.ext h2 hb)

end HD03.Graph
end
end

-- GraphEdges
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

variable (L : Blocks Y X Z B M s 3 c) (R : Blocks Y X Z B M s 1 c)

def centers (X : ℕ) := (Icc (2*X^3) (16*X^3)).filter Even

def center (e : Edge) := val e.1 + val e.2

def pair (e : Edge) := (e.1.1,e.2.1)

def edges (n : ℕ) : Finset Edge := (L.points ×ˢ R.points).filter (fun z => center z = n)

def base (n : ℕ) : Finset Edge := (L.heavy ×ˢ R.heavy).filter (fun z => center z = n)

def load (e : Edge) : ℝ := L.wt e.1 * R.wt e.2

def mass (n : ℕ) := ∑ z ∈ base L R n, load L R z

theorem centers_size (hx : 0 < X) : (centers X).card ≤ 16*X^3 := by
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [Nat.card_Icc]
  have : 0 < X^3 := by positivity
  omega

theorem base_mem {n : ℕ} {z : Edge} (h : z ∈ base L R n) :
    z ∈ edges L R n ∧ L.tag z.1 = 1 ∧ R.tag z.2 = 1 := by
  obtain ⟨hm,he⟩ := mem_filter.mp h
  obtain ⟨hl,hr⟩ := mem_product.mp hm
  obtain ⟨l,lt⟩ := mem_filter.mp hl
  obtain ⟨r,rt⟩ := mem_filter.mp hr
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨l,r⟩,he⟩,lt,rt⟩

theorem admissible (a : Size Y X Z B M s P) {n : ℕ} {z : Edge} (h : z ∈ edges L R n) :
    Admissible Y X n L.tag R.tag z := by
  obtain ⟨hm,he⟩ := mem_filter.mp h
  obtain ⟨hl,hr⟩ := mem_product.mp hm
  obtain ⟨_,lp,lu,_⟩ := L.details hl
  obtain ⟨_,rp,ru,_⟩ := R.details hr
  exact ⟨L.fits a.z hl,R.fits a.z hr,lp,lu,by simpa using rp,ru,he⟩

theorem load_bound {n : ℕ} (z : Edge) (h : z ∈ edges L R n) :
    0 ≤ load L R z ∧ load L R z ≤ 1 := by
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨p,q⟩ := L.weight hl
  obtain ⟨r,t⟩ := R.weight hr
  exact ⟨mul_nonneg p r,(mul_le_mul q t r zero_le_one).trans_eq (one_mul _)⟩

theorem base_pair {n : ℕ} {z : Edge} (h : z ∈ base L R n) :
    pair z ∈ Icc 1 (X^2*Y^6) ×ˢ Icc 1 (X^2*Y^6) := by
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp (base_mem L R h).1).1
  have h1 := L.details hl
  have h2 := R.details hr
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1.1.pos,h1.2.2.2.2.1⟩,
    mem_Icc.mpr ⟨h2.1.pos,h2.2.2.2.2.1⟩⟩

end HD03.Graph
end
end

-- GraphMass
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

variable (L : Blocks Y X Z B M s 3 c) (R : Blocks Y X Z B M s 1 c)

theorem centers_map (a : Size Y X Z B M s P) :
    Set.MapsTo center ↑(L.heavy ×ˢ R.heavy) ↑(centers X) := by
  intro z hz
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  obtain ⟨l,lt⟩ := mem_filter.mp hl
  obtain ⟨r,rt⟩ := mem_filter.mp hr
  have h1 := L.scale l
  have h2 := R.scale r
  refine mem_filter.mpr ⟨mem_Icc.mpr ?_, (L.odd a.x a.zlow l lt).add_odd (R.odd a.x a.zlow r rt)⟩
  unfold center
  omega

theorem total_mass (a : Size Y X Z B M s P) :
    (∑ n ∈ centers X, mass L R n) = L.baseMass * R.baseMass := by
  unfold mass base
  rw [sum_fiberwise_of_maps_to (centers_map L R a),sum_product]
  simp only [load,Blocks.baseMass,sum_mul,mul_sum]
  exact sum_comm

theorem mass_lower (a : Size Y X Z B M s P) (hc : 0 < c) :
    (c/10000000000)^2 * (X:ℝ)^6 ≤ (s:ℝ)^2 * ∑ n ∈ centers X, mass L R n := by
  rw [total_mass L R a]
  have hh := mul_le_mul (L.mass_lower hc a.slow) (R.mass_lower hc a.slow)
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) L.mass_nonneg)
  linarith

end HD03.Graph
end
end

-- GraphCert
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

variable (L : Blocks Y X Z B M s 3 c) (R : Blocks Y X Z B M s 1 c)

def err (n : ℕ) (ψ : Vertex → ℝ) :=
  ∑ z ∈ edges L R n, load L R z * (ψ (src L.tag R.tag z) - ψ (dst L.tag R.tag z))

def cap (Y X : ℕ) : ℝ := 2 * ((X:ℝ)^2 * (Y:ℝ)^6)

structure Data (n H : ℕ) where
  F : Finset Edge
  sub : F ⊆ edges L R n
  bal : Flow.Balanced F (src L.tag R.tag) (dst L.tag R.tag)
  ψ : Vertex → ℝ
  bdd : ∀ v, |ψ v| ≤ cap Y X
  S : Finset (ℕ × ℕ)
  sparse : S ⊆ (base L R n).image pair
  count : S.card^4 ≤ (X^2*Y^6)^2 * ((X^2*Y^6)*(4*H)) * (Flow.quads S).card
  cost : (H:ℝ) * mass L R n ≤ 4*H*F.card + err L R n ψ + (H:ℝ) * S.card

theorem data (a : Size Y X Z B M s P) (n H : ℕ) : Nonempty (Data L R n H) := by
  let U := Icc 1 (X^2*Y^6)
  have he : U.card = X^2*Y^6 := by simp [U,Nat.card_Icc]
  have hb : base L R n ⊆ edges L R n := fun _ h => (base_mem L R h).1
  have hinj : Set.InjOn pair ↑(base L R n) := by
    intro e e' f f' hk
    exact edge_unique (by have := a.y; omega) a.x (admissible L R a (hb e'))
      (admissible L R a (hb f')) hk
  have hl (z) (hz : z ∈ base L R n) : src L.tag R.tag z = (true,(pair z).1,1) := by
    obtain ⟨_,l,r⟩ := base_mem L R hz
    simp [src,pos,sign,l,r,code,pair]
  have hr (z) (hz : z ∈ base L R n) : dst L.tag R.tag z = (false,(pair z).2,1) := by
    obtain ⟨_,l,r⟩ := base_mem L R hz
    simp [dst,pos,sign,l,r,code,pair]
  obtain ⟨F,hf,hbal,ψ,hψ,S,hS,hpow,hcost⟩ := Flow.certificate (P:=U) (Q:=U)
    (l:=fun p => (true,p,1)) (r:=fun q => (false,q,1))
    (s:=src L.tag R.tag) (t:=dst L.tag R.tag) H hb (load_bound L R) pair hinj
    (fun _ h => base_pair L R h) hl hr
  rw [he] at hpow hψ
  refine ⟨⟨F,hf,hbal,ψ,?_,S,hS,hpow,hcost⟩⟩
  intro v
  simpa only [cap,Nat.cast_mul,Nat.cast_pow] using hψ v

theorem rectangle (a : Size Y X Z B M s P) {n H : ℕ} (d : Data L R n H)
    (w) (hw : w ∈ Flow.quads d.S) : Walk.Rectangle Y X n w := by
  have hv (z) (hz : z ∈ d.S) : Walk.Valid Y X n z.1 z.2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (d.sparse hz)
    exact edge_valid (by have := a.y; omega) a.x (admissible L R a (base_mem L R hi).1)
  obtain ⟨hm,h1,h2⟩ := mem_filter.mp hw
  obtain ⟨l,r⟩ := mem_product.mp hm
  exact ⟨hv _ l,hv _ h1,hv _ h2,hv _ r⟩

end HD03.Graph
end
end
