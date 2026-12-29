import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Connected.Basic

private theorem cn_integral {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (b : B) (hb : b * b = b) : IsIntegral R b := by
  refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C (1 : R)),
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C _), ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_one, mul_sub, hb, mul_one, sub_self]

private theorem cn_cover {A I : Type} [CommRing A] [Fintype I] (a : I → A)
    (ha : (∑ i, a i) = 1) (x : PrimeSpectrum A) :
    ∃ i, x ∈ PrimeSpectrum.basicOpen (a i) := by
  by_contra hn
  apply x.isPrime.one_notMem
  rw [← ha]
  apply x.asIdeal.sum_mem
  intro i _
  by_contra hi
  exact hn ⟨i, (PrimeSpectrum.mem_basicOpen _ _).mpr hi⟩

private theorem cn_nonempty {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (sp : R →+* A) (η : R →+* B) (hη : Function.Injective η)
    (f : R) (x : PrimeSpectrum A) (hx : x ∈ PrimeSpectrum.basicOpen (sp f)) :
    (PrimeSpectrum.basicOpen (η f) : Set (PrimeSpectrum B)).Nonempty := by
  by_contra hn
  have he : PrimeSpectrum.basicOpen (η f) = ⊥ := by
    apply bot_unique
    intro y hy
    exact (hn ⟨y, hy⟩).elim
  obtain ⟨n, hpow⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff _).mp he
  have hf : f ^ n = 0 := hη (by rw [map_pow, hpow, map_zero])
  have he' : PrimeSpectrum.basicOpen (sp f) = ⊥ :=
    (PrimeSpectrum.basicOpen_eq_bot_iff _).mpr ⟨n, by rw [← map_pow, hf, map_zero]⟩
  rw [he', TopologicalSpace.Opens.mem_bot] at hx
  exact hx
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V210Part9ConnectedCoordinateNeighborhood : (by
  classical
  exact
    ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R B]
      (sp : R →+* A) (I J : Type) [Fintype I] [Fintype J]
      (a : I → A) (b : J → B),
      let η := algebraMap R B
      let D := fun {T : Type} [CommRing T] (t : T) =>
        (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum T))
      Function.Surjective sp → Function.Injective η →
      (∀ t : B, IsIntegral R t → t ∈ Set.range η) →
      (∑ i, a i) = 1 → (∑ j, b j) = 1 →
      (∀ i, IsIrreducible (D (a i))) →
      (∀ j, b j * b j = b j ∧ IsIrreducible (D (b j))) →
      ∀ (U : Set (PrimeSpectrum A)) (x : PrimeSpectrum A),
        IsOpen U → x ∈ U →
        ∃ f : R,
          x ∈ D (sp f) ∧ D (sp f) ⊆ U ∧
          IsIrreducible (D (sp f)) ∧ IsIrreducible (D (η f)) ∧
          IsConnected (D (sp f)) ∧ IsConnected (D (η f))) := by
  intro R A B _ _ _ _ sp I J _ _ a b η D hsp hη hint ha hb hia hib U x hU hx
  have hlift (j : J) : b j ∈ Set.range η := hint (b j) (cn_integral _ (hib j).1)
  let r : J → R := fun j => Classical.choose (hlift j)
  have hr (j : J) : η (r j) = b j := Classical.choose_spec (hlift j)
  have hrsum : (∑ j, r j) = 1 := by
    apply hη
    rw [map_sum, map_one]
    simp only [hr, hb]
  have hspsum : (∑ j, sp (r j)) = 1 := by rw [← map_sum, hrsum, map_one]
  obtain ⟨i, hi⟩ := cn_cover a ha x
  obtain ⟨j, hj⟩ := cn_cover (fun j => sp (r j)) hspsum x
  obtain ⟨_, ⟨t, rfl⟩, hxt, htU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU x hx
  obtain ⟨u, hu⟩ := hsp (a i)
  obtain ⟨w, hw⟩ := hsp t
  let f := u * w * r j
  have hf : sp f = a i * t * sp (r j) := by simp only [f, map_mul, hu, hw]
  have hf' : η f = η (u * w) * b j := by
    change η (u * w * r j) = _
    rw [map_mul, hr]
  have hxf : x ∈ PrimeSpectrum.basicOpen (sp f) := by
    rw [hf, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul]
    exact ⟨⟨hi, hxt⟩, hj⟩
  have hs : D (sp f) ⊆ D (a i) ∩ U := by
    intro y hy
    change y ∈ PrimeSpectrum.basicOpen (sp f) at hy
    rw [hf, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul] at hy
    exact ⟨hy.1.1, htU hy.1.2⟩
  have hs' : D (η f) ⊆ D (b j) := by
    rw [hf']
    exact PrimeSpectrum.basicOpen_mul_le_right (η (u * w)) (b j)
  have hA : IsIrreducible (D (sp f)) :=
    ⟨⟨x, hxf⟩, (hia i).2.open_subset (PrimeSpectrum.isOpen_basicOpen (a := sp f))
      (fun _ hy => (hs hy).1)⟩
  have hB : IsIrreducible (D (η f)) :=
    ⟨cn_nonempty sp η hη f x hxf,
      (hib j).2.2.open_subset (PrimeSpectrum.isOpen_basicOpen (a := η f)) hs'⟩
  exact ⟨f, hxf, fun _ hy => (hs hy).2, hA, hB, hA.isConnected, hB.isConnected⟩
