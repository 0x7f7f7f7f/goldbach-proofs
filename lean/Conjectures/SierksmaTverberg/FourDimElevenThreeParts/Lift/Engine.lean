import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Restoration

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}

def pack (x : View m) (i : ℕ) := packedRow x (Fin.ofNat 7 i)

lemma pack_eq (x : View m) (i : Index) : pack x i.val = packedRow x i := by
  have h : Fin.ofNat 7 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [pack,h]

def joinAt (m n a b c d : ℕ) :=
  forced a fun u => forced b fun v => forced d fun t => joint m n u v c t

def cutAll (f : ℕ → ℕ) (S : ℕ) : ℕ → ℕ
  | 0 => S
  | i+1 => let z := cutAll f S i
           if z = 0 then 0 else z &&& f i

lemma cutAll_bit {f : ℕ → ℕ} {S b i : ℕ} (h : S.testBit b = true)
    (hv : ∀ j < i, (f j).testBit b = true) : (cutAll f S i).testBit b = true := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have hh := ih (fun j hj => hv j (by omega))
    have hn : cutAll f S i ≠ 0 := by intro he; simp [he] at hh
    rw [cutAll,if_neg hn,Nat.testBit_and,hh,hv i (by omega)]
    rfl

def retained (x : View m) (n : ℕ) (ys : ℕ → ℕ) (S i w : ℕ) :=
  cutAll (fun k => joinAt m n (pack x i) (pack x k) w (ys k)) S i

lemma retained_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} {S : ℕ} (h : Extension x y s t u v)
    {ys : ℕ → ℕ} {i : Index} (hr : records y ys i.val) (hs : S.testBit (signCode s t) = true) :
    (retained x n ys S i.val (packedRow y i)).testBit (signCode s t) = true := by
  refine cutAll_bit hs (fun k hk => ?_)
  let j : Index := ⟨k,by omega⟩
  have ha : ys k = packedRow y j := hr j hk
  have hb : pack x k = packedRow x j := pack_eq x j
  have hn : i ≠ j := ne_of_gt hk
  rw [ha,hb,joinAt,forced_eq,forced_eq,forced_eq,pack_eq]
  exact joint_sound h hn

def view (n : ℕ) (ys : ℕ → ℕ) : View n := fun j i => readWord (ys i.val) j.val

def enter (ys : ℕ → ℕ) (i w : ℕ) : ℕ → ℕ := fun j => if j = i then w else ys j

lemma records.enter {ys : ℕ → ℕ} {y : View n} {i : Index} (h : records y ys i.val) :
    records y (Seven.enter ys i.val (packedRow y i)) (i.val+1) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simp [Seven.enter]
  have hn : j.val ≠ i.val := fun e => he (Fin.ext e)
  simp only [Seven.enter,if_neg hn,h j (by omega)]

lemma records.full {ys : ℕ → ℕ} {y : View n} (h : records y ys 7) : view n ys = y := by
  funext j i
  rw [view,h i i.isLt,packedRow_read]

def walk (x : View m) (n : ℕ) (finish : ℕ → View n → Bool) :
    ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, S, ys => finish S (view n ys)
  | d+1, S, ys =>
    let i := 7-(d+1)
    every (fun w =>
      if valid n ys i w then
        let b := retained x n ys S i w
        if b = 0 then true
        else forced b fun T => walk x n finish d T (enter ys i w)
      else true) (2^(2*n))

theorem walk_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    (hp : ∀ j, positive (y j)) (ho : sorted y)
    {finish : ℕ → View n → Bool} (hf : ∀ S : ℕ, S.testBit (signCode s t) = true → finish S y ≠ true)
    {d S : ℕ} {ys : ℕ → ℕ} (hd : d ≤ 7) (hr : records y ys (7-d))
    (hs : S.testBit (signCode s t) = true) (hw : walk x n finish d S ys = true) : False := by
  induction d generalizing S ys with
  | zero =>
    have he : view n ys = y := records.full hr
    rw [walk,he] at hw
    exact hf S hs hw
  | succ d ih =>
    let i : Index := ⟨7-(d+1),by omega⟩
    have hr' : records y ys i.val := hr
    rw [walk] at hw
    have hb := every_sound hw (packedRow_lt y i)
    have hv := valid_sound hp ho hr'
    have hc := retained_sound h hr' hs
    have hn : retained x n ys S i.val (packedRow y i) ≠ 0 := by
      intro h0
      simp [h0] at hc
    change (if valid n ys i.val (packedRow y i) then
        if retained x n ys S i.val (packedRow y i) = 0 then true else
        forced (retained x n ys S i.val (packedRow y i)) (fun T =>
          walk x n finish d T (enter ys i.val (packedRow y i))) else true) = true at hb
    rw [if_pos hv,if_neg hn,forced_eq] at hb
    have he : 7-d = i.val+1 := by simp only [i]; omega
    exact ih (by omega) (he.symm ▸ hr'.enter) hc hb

def testRows (x : View m) (n : ℕ) :=
  walk x n (fun _ => phaseFree x) 7 (board (2^(m+n))) (fun _ => 0)

theorem testRows_sound {x : View m} {n : ℕ} (h : testRows x n = true) : ¬ possible x n := by
  intro he
  obtain ⟨y,s,t,u,v,hx,hp,ho⟩ := he.ordered
  have hs : (board (2^(m+n))).testBit (signCode s t) = true :=
    board_read (encode_lt (fun j _ => signDigit_lt _ _))
  refine walk_sound hx hp ho (fun _ _ => hx.phase) (Nat.le_refl 7) ?_ hs h
  intro k hk
  omega

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

def route (p : ℕ) (i : Index) : Index :=
  ⟨cell 3 p i.val % 7,Nat.mod_lt _ (by decide)⟩

def ready (p : ℕ) :=
  collect (fun i => 1 <<< (cell 3 p i % 7)) 7 == board 7

lemma ready_sound {p : ℕ} (h : ready p = true) : Function.Bijective (route p) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_,rfl⟩
  intro i
  have hx := board_read i.isLt
  rw [ready,beq_iff_eq] at h
  rw [← h,collect_read] at hx
  obtain ⟨k,hk,he⟩ := hx
  exact ⟨⟨k,hk⟩,Fin.ext (by simpa [route,Nat.shiftLeft_eq,Nat.testBit_two_pow] using he)⟩

def routed (m n g p : ℕ) :=
  ready p && testRows (fun j => decode m g j ∘ route p) n

theorem routed_sound {m n g p : ℕ} (h : routed m n g p = true) :
    ¬ possible (decode m g) n := by
  intro he
  rw [routed,Bool.and_eq_true] at h
  exact testRows_sound h.2 (he.permute (Equiv.ofBijective _ (ready_sound h.1)))

def cover (m n : ℕ) : List ℕ → ℕ → Bool
  | [],_ => true
  | g :: rest, keys => routed m n g (keys &&& board 21) && cover m n rest (keys >>> 21)

theorem cover_sound {m n g keys : ℕ} {codes : List ℕ}
    (h : cover m n codes keys = true) (hg : g ∈ codes) : ¬ possible (decode m g) n := by
  induction codes generalizing keys with
  | nil => simp at hg
  | cons b bs ih =>
    rw [cover,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg with h'|h'
    · subst b
      exact routed_sound h.1
    exact ih h.2 h'

theorem cover_elim {C : Type} [Fintype C] {m n code keys : ℕ} {codes : List ℕ}
    (hc : cover m n codes keys = true) (hg : code ∈ codes)
    {s : C → ℤ} {v : C → Nine.X → K} (h : NineFrame s v)
    (e : Pair) (he : Nearest e v) (hn : Fintype.card C = m+n)
    (f : Fin m ≃ ↥(e.active v)) (r : Index ≃ Nine.B)
    (hz : ∀ i j, ElevenGeom.normalize (e.coeff s v) (e.column v) (f j) (r i) =
      Zhex m code i j) : False :=
  cover_sound hc hg (possible_of_frame h e he hn f r hz)

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

def isolate (v : ℕ) := (v &&& (v-1)) ^^^ v

def shortChoice (v : ℕ) :=
  cell 9 0xfe7fc1e0158841160310acb62127b23586049a88b96b44e6c8ba15b23e4648e68b15d606e14da7e25c873212b78d278e9b56a17c9e1788d9a8cfbef8d4c890ee34b1ec749bb15e08d57145938375031227b8e4eedce1f42e4eb922c7730a0f41d9c5b7a8b5ef8617e944fe19aec4bab69a4522b8fca8f808a36b899f4493ea77a20d48d64776c8b2a565aee102c7ea0a436b57dc62c8bdcd3a821c49543306295628c2dce47946fde4f5d0ac1073d0ddbca7e2bb719194f1f3be6fd8a3f47abdc7950393e5b8d0d48fad892dfd486226bf9d25260a03ee1a97d7b7b158575b4b6b1fd2ead4be757900febf54dbbe2cd11a5238bc5cf066817e955095c4f58cde1a0448a0d73747605939cef1daca1a59cae97e2cb98af1d508d08b208fdbf60d572243dae7ab0265c84d16ec63067ba3813dc741e3073699361d45ee98bb58d482b3522a3661edf741ec948796f33869f7b7d9f6b5d3a356a9c42b7e87a50e8cee2c72a0ffc90abc2bb9206492f2a307206e9e2af9ddafbdc0a53afafcded4f7c33c7a91a8894e65f7d259bb8468c7b55e61fafadacc49aef8016a9f0c659f13cdb019b3a86655e130f5282077e55a1c794c13360666ff1b1768c37b5d947698d76c1d903cb4d7cd66894cb6f422d600e208a9012e601b555d9b7ce7e54e67240485e4ae0e3be55eb2d7415e167a6b9a0c783a606aa9e09665e2d9fd9461a071e37bd0ad5140d14cb4d9d89c5351e5dc17919414cee67be053b992cd450dde9680c9675e985cf184f300431d12f20beb16c2403a1828b402048040000 (v % 509)

def longChoice (v : ℕ) :=
  let a := shortChoice v
  let b := cell 7 0x13000001e0000a0000000360034f8000000002b2002d006003b00c9b80012c70040000570000000002c0462cc248000257070000c800001e25006d9807000000000264f1e0004242f8052009ec5e0000012007400000d460000023ac2ee9880940005600005455e004060000024340000001380417b4535d0044e00680002b72000550110005008c0009b0285c200002a01521844401fdb00a69830169402b204000 (v % 191)
  a + 508 * (((b+570-a)*72) % 95)

def traverseSet (pick : ℕ → ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => v == 0
  | n+1, v =>
    if v = 0 then true
    else forced (pick (isolate v)) fun j =>
      test j && forced (v ^^^ (1 <<< j)) (traverseSet pick test n)

lemma traverseSet_sound {pick : ℕ → ℕ} {test : ℕ → Bool} {n v j : ℕ}
    (h : traverseSet pick test n v = true) (hj : v.testBit j = true) :
    test j = true := by
  induction n generalizing v with
  | zero =>
    rw [traverseSet,beq_iff_eq] at h
    simp [h] at hj
  | succ n ih =>
    have hv : v ≠ 0 := by intro he; simp [he] at hj
    rw [traverseSet,if_neg hv,forced_eq,Bool.and_eq_true,forced_eq] at h
    by_cases he : pick (isolate v) = j
    · exact he ▸ h.1
    exact ih h.2 (by simp [Nat.testBit_xor,hj,Nat.shiftLeft_eq,Nat.testBit_two_pow,he,Ne.symm he])

def imageTrit (f : ℕ → K) (n : ℕ) := encode 3 (fun j => (f j).val) n

def trit (w j : ℕ) := (w / 3^j) % 3

lemma encode_last {B : ℕ} {f : ℕ → ℕ} (hb : 0 < B)
    {n : ℕ} (hf : ∀ i < n, f i < B) :
    encode B f (n+1) / B^n = f n := by
  rw [encode,Nat.add_mul_div_right _ _ (pow_pos hb _),Nat.div_eq_of_lt (encode_lt hf),zero_add]

lemma encode_prefix {B : ℕ} {f : ℕ → ℕ}
    {n : ℕ} (hf : ∀ i < n, f i < B) :
    encode B f (n+1) % B^n = encode B f n := by
  rw [encode,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (encode_lt hf)]

lemma encode_read {B : ℕ} {f : ℕ → ℕ} (hb : 0 < B)
    {n : ℕ} (hf : ∀ i < n, f i < B) {j : ℕ} (hj : j < n) :
    encode B f n / B^j % B = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have prev := fun i (hi : i < n) => hf i (by omega)
    by_cases he : j = n
    · subst j
      rw [encode_last hb prev,Nat.mod_eq_of_lt (hf n (by omega))]
    have h : ∃ d, n = d + 1 + j := ⟨n-j-1,by omega⟩
    obtain ⟨d,hd⟩ := h
    have heq : f n * B^n = f n * B^d * B * B^j := by
      conv_lhs => rhs; rw [hd,pow_add,pow_succ]
      ring
    rw [encode,heq,Nat.add_mul_div_right _ _ (pow_pos hb _),Nat.add_mul_mod_self_right]
    exact ih prev (by omega)

lemma trit_read {f : ℕ → K} {n j : ℕ} (hj : j < n) :
    trit (imageTrit f n) j = (f j).val :=
  encode_read (by decide) (fun _ _ => ZMod.val_lt _) hj

lemma sign_read {s : ℕ → ℤ} {n j : ℕ} (hj : j < n) :
    (encode 2 (signDigit s) n).testBit j = decide (s j ≠ 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,encode_read (by decide) (fun _ _ => signDigit_lt _ _) hj]
  by_cases he : s j = 1 <;> simp [he,signDigit]

def rwCode {m : ℕ} (x : View m) (i : Index) :=
  imageTrit (pad (fun j => x j i) 0) m

lemma rwCode_read {m : ℕ} (x : View m) (i : Index) (j : Fin m) :
    trit (rwCode x i) j.val = (x j i).val := by
  rw [rwCode,trit_read j.isLt,pad_read]

def sgCode {m : ℕ} (s : Fin m → ℤ) :=
  encode 2 (signDigit (pad s 1)) m

lemma sgCode_read {m : ℕ} (s : Fin m → ℤ) (j : Fin m) :
    (sgCode s).testBit j.val = decide (s j ≠ 1) := by
  rw [sgCode,sign_read j.isLt,pad_read]

lemma imageTrit_lt (f : ℕ → K) (n : ℕ) : imageTrit f n < 3^n :=
  encode_lt (fun _ _ => ZMod.val_lt _)

lemma sgCode_lt {m : ℕ} (s : Fin m → ℤ) : sgCode s < 2^m :=
  encode_lt (fun _ _ => signDigit_lt _ _)

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

def cost4 (neg : Bool) (c b : ℕ) :=
  if (c+b) % 3 = 0 then if neg then 0 else 8
  else if neg then 6 else 2

lemma cost4_int {a : ℤ} (ha : a = 1 ∨ a = -1) (c b : K) :
    (cost4 (decide (a ≠ 1)) c.val b.val : ℤ) =
      2 * (a * realPart (c+b)) + 4 := by
  rcases ha with rfl|rfl <;> revert c b <;> decide

def unequal (a b : ℕ) : ℕ := if a = b then 0 else 1

def pool : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,h,target => if h = 0 ∧ target = 0 then 1 else 0
  | n+1,t,w,h,target =>
    let out (b : ℕ) :=
      let c := trit w n
      let a := cost4 (t.testBit n) c b
      if a ≤ target then
        forced (t % 2^n) fun p => forced (w % 3^n) fun q =>
        forced (h-unequal c b) fun e => forced (target-a) (pool n p q e)
      else 0
    tile (3^n) (out 0) (out 1) (out 2)

lemma pool_read {t : ℕ → ℤ} {w v : ℕ → K} {n h target : ℕ}
    (hd : h ≤ tally (fun i => unequal (w i).val (v i).val) n)
    (ht : target = tally (fun i =>
      cost4 (decide (t i ≠ 1)) (w i).val (v i).val) n) :
    (pool n (encode 2 (signDigit t) n) (imageTrit w n) h target).testBit
      (imageTrit v n) = true := by
  induction n generalizing h target with
  | zero =>
    simp only [tally] at hd ht
    simp [ht,Nat.eq_zero_of_le_zero hd,imageTrit,encode,pool]
  | succ n ih =>
    let s := encode 2 (signDigit t) (n+1)
    let p := imageTrit w (n+1)
    let out (b : ℕ) :=
      let c := trit p n
      let a := cost4 (s.testBit n) c b
      if a ≤ target then
        forced (s % 2^n) fun j => forced (p % 3^n) fun q =>
        forced (h-unequal c b) fun e => forced (target-a) (pool n j q e)
      else 0
    have hb : (out (v n).val).testBit (imageTrit v n) = true := by
      rw [tally] at hd ht
      have hs : s % 2^n = encode 2 (signDigit t) n :=
        encode_prefix (fun _ _ => signDigit_lt _ _)
      have hp : p % 3^n = imageTrit w n := encode_prefix (fun _ _ => ZMod.val_lt _)
      have hq : trit p n = (w n).val := trit_read (Nat.lt_succ_self _)
      have ht' : s.testBit n = decide (t n ≠ 1) := sign_read (Nat.lt_succ_self _)
      dsimp only [out]
      rw [hq,ht',if_pos (by omega),forced_eq,forced_eq,forced_eq,forced_eq,hs,hp]
      apply ih <;> omega
    have hq := imageTrit_lt v n
    have hx : (v n).val < 3 := ZMod.val_lt _
    rw [pool]
    change (tile _ (out 0) (out 1) (out 2)).testBit (imageTrit v n + (v n).val*3^n) = true
    rcases (show (v n).val = 0 ∨ (v n).val = 1 ∨ (v n).val = 2 by omega) with h|h|h
    · rw [h,zero_mul,add_zero,tile_zero hq]; rwa [h] at hb
    · rw [h,one_mul,tile_one hq]; rwa [h] at hb
    rw [h,two_mul,tile_two hq]; rwa [h] at hb

variable {m n : ℕ}

def threshold (m a b : ℕ) :=
  m - tally (fun j => unequal (trit a j) (trit b j)) m

def needed (m n s a b : ℕ) :=
  let c := tally (fun j => cost4 (s.testBit j) (trit a j) (trit b j)) m
  c/2 + 4*n - 2*m

lemma unequal_eq (a b : K) : unequal a.val b.val = if a ≠ b then 1 else 0 := by
  revert a b
  decide

lemma threshold_eq (x : View m) (i k : Index) :
    threshold m (rwCode x i) (rwCode x k) = m - gap x i k := by
  simp only [threshold,tally_eq,rwCode_read,unequal_eq,gap_sum]

lemma needed_eq {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    {i k : Index} (hi : i ≠ k) :
    needed m n (sgCode s) (rwCode x i) (rwCode x k) =
    tally (fun j => cost4 (decide (pad t 1 j ≠ 1))
      (pad (fun a => y a i) 0 j).val (pad (fun a => y a k) 0 j).val) n := by
  have aux {d : ℕ} (a : Fin d → ℤ) (ha : ∀ j, a j = 1 ∨ a j = -1) (z : View d) :
      (↑(∑ j : Fin d, cost4 (decide (a j ≠ 1)) (z j i).val (z j k).val) : ℤ) =
        2 * (∑ j : Fin d, a j * realPart (z j i + z j k)) + 4*d := by
    simp only [Nat.cast_sum,fun j => cost4_int (ha j),sum_add_distrib,← mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hx := aux s h.left x
  have hy := aux t h.right y
  rw [h.pairs _ _ hi] at hx
  simp only [needed,tally_eq,pad_read,rwCode_read,sgCode_read]
  omega

lemma pool_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    {i k : Index} (hi : i ≠ k) :
    (pool n (sgCode t) (rwCode y i)
      (threshold m (rwCode x i) (rwCode x k))
      (needed m n (sgCode s) (rwCode x i) (rwCode x k))).testBit (rwCode y k) = true := by
  refine pool_read ?_ (needed_eq h hi)
  simp only [threshold_eq,tally_eq,pad_read,unequal_eq]
  rw [← gap_sum]
  have hh := h.distance _ _ hi
  omega

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {n : ℕ} {y : View n} {t : Fin n → ℤ}

def inOrder (y : View n) (t : Fin n → ℤ) : Prop :=
  ∀ a b, a < b → t a = t b → ∀ i, (∀ k, k < i → y a k = y b k) → (y a i).val ≤ (y b i).val

def clean (y : View n) (t : Fin n → ℤ) (i z e : ℕ) : Prop :=
  (∀ j, z.testBit j = true → ∃ h : j < n, ∀ k : Index, k.val < i → y ⟨j,h⟩ k = 0) ∧
  (∀ j, e.testBit j = true → ∃ h : j+1 < n, t ⟨j,by omega⟩ = t ⟨j+1,h⟩ ∧
    ∀ k : Index, k.val < i → y ⟨j,by omega⟩ k = y ⟨j+1,h⟩ k)

def startTies (n code : ℕ) :=
  flagsFor (n-1) fun j => code.testBit j == code.testBit (j+1)

def zeroRow (n a : ℕ) := flagsFor n fun j => trit a j == 0
def tieRow (n a : ℕ) := flagsFor (n-1) fun j => trit a j == trit a (j+1)

lemma initial_clean (y : View n) (ht : ∀ j, t j = 1 ∨ t j = -1) :
    clean y t 0 (board n) (startTies n (sgCode t)) := by
  constructor
  · intro j hj
    have h : j < n := by simpa [board,Nat.shiftLeft_eq] using hj
    exact ⟨h,fun k hk => by omega⟩
  intro j hj
  obtain ⟨hj,he⟩ := flag_true hj
  let a : Fin n := ⟨j,by omega⟩
  let b : Fin n := ⟨j+1,by omega⟩
  refine ⟨b.isLt,?_,fun _ h => by omega⟩
  change t a = t b
  have hh : (sgCode t).testBit a.val = (sgCode t).testBit b.val := beq_iff_eq.mp he
  rw [sgCode_read,sgCode_read] at hh
  rcases ht a with h₁|h₁ <;> rcases ht b with h₂|h₂ <;> simp [h₁,h₂] at hh ⊢

lemma clean.next {i : Index} {z e : ℕ} (h : clean y t i.val z e) :
    clean y t (i.val+1) (z &&& zeroRow n (rwCode y i)) (e &&& tieRow n (rwCode y i)) := by
  constructor
  · intro j hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    obtain ⟨hj0,hz⟩ := h.1 _ hj.1
    obtain ⟨_,he⟩ := flag_true hj.2
    refine ⟨hj0,fun k hk => ?_⟩
    rcases (show k.val < i.val ∨ k.val = i.val by omega) with hk|hk
    · exact hz _ hk
    have heq : k = i := Fin.ext hk
    subst k
    have hz' : (y ⟨j,hj0⟩ i).val = 0 :=
      (rwCode_read y i ⟨j,hj0⟩).symm.trans (beq_iff_eq.mp he)
    exact (ZMod.val_eq_zero _).mp hz'
  intro j hj
  rw [Nat.testBit_and,Bool.and_eq_true] at hj
  obtain ⟨hj0,ht,he⟩ := h.2 _ hj.1
  obtain ⟨_,hh⟩ := flag_true hj.2
  refine ⟨hj0,ht,fun k hk => ?_⟩
  rcases (show k.val < i.val ∨ k.val = i.val by omega) with hk|hk
  · exact he _ hk
  have heq : k = i := Fin.ext hk
  subst k
  exact ZMod.val_injective _ ((rwCode_read y i ⟨j,by omega⟩).symm.trans
    ((beq_iff_eq.mp hh).trans (rwCode_read y i ⟨j+1,hj0⟩)))

def maskAt (n j c : ℕ) := variableMask 3 j (fun k => k == c) n

lemma maskAt_read (y : View n) (i : Index) (j : Fin n) (c : ℕ) :
    (maskAt n j.val c).testBit (rwCode y i) = true ↔ (y j i).val = c := by
  rw [maskAt,rwCode,imageTrit,variableMask_read (by decide) (fun _ _ => ZMod.val_lt _)
    j.isLt,pad_read,beq_iff_eq]

def available (n z e : ℕ) :=
  let full := board (3^n)
  let small := select (fun j =>
    if z.testBit j then maskAt n j 0 ||| maskAt n j 1 else full) full n
  let ordered := select (fun j =>
    if e.testBit j then maskAt n j 0 ||| maskAt n (j+1) 2 |||
      (maskAt n j 1 &&& maskAt n (j+1) 1)
    else full) full (n-1)
  small &&& ordered

lemma clean.available {i : Index} {z e : ℕ} (h : clean y t i.val z e)
    (hp : ∀ j, positive (y j)) (ho : inOrder y t) :
    (Seven.available n z e).testBit (rwCode y i) = true := by
  have hw : (board (3^n)).testBit (rwCode y i) = true := board_read (imageTrit_lt _ _)
  rw [Seven.available,Nat.testBit_and,Bool.and_eq_true,select_read,select_read]
  refine ⟨⟨hw,fun j _ => ?_⟩,hw,fun j _ => ?_⟩
  · split
    next hj =>
      obtain ⟨hj0,hz⟩ := h.1 _ hj
      let a : Fin n := ⟨j,hj0⟩
      have he := hp a i (fun k hk => hz k hk)
      change (maskAt n a.val 0 ||| maskAt n a.val 1).testBit _ = true
      rw [Nat.testBit_or,Bool.or_eq_true,maskAt_read,maskAt_read]
      omega
    exact hw
  split
  next hj =>
    obtain ⟨hj0,ht,he⟩ := h.2 _ hj
    let a : Fin n := ⟨j,by omega⟩
    let b : Fin n := ⟨j+1,hj0⟩
    have hv := ho a b (Fin.mk_lt_mk.mpr (by omega)) ht i (fun k hk => he k hk)
    change (maskAt n a.val 0 ||| maskAt n b.val 2 |||
      (maskAt n a.val 1 &&& maskAt n b.val 1)).testBit _ = true
    simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,maskAt_read]
    have hb : (y b i).val < 3 := ZMod.val_lt _
    omega
  exact hw

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

def plus27 (u v : ℕ) := cell 5 0xd639495c1f120ca1008e645ab79ca99c698e6a56a7c6032900209907aded2a4f1acb9ac5a93183ca41882041cd7b569396b38525707c5ac704023990419672a671ab56e95a9f1831cd0082641c6524a93c6b35bd96a4c60f735820810731483a4e5ace2f6ac1f16b1ca4ace64106508059c6ad5bce547c60c7352b51907194801071acd6f69527183dcd62d4941cc520c4106b38bdab49c8832840239916ade72a671a6b1ca4ae0f88ca40082641eb7b4a93c6b2c7352b53e30290620810735ed5a4e5ace1cd62d498c1e1008e6410659ca99c6ad5ba92b83e2d638020990719492a4f1acd6f64ad4f8c18e6882041cc520e9396b38bdaab526307b9ac39904194201671ab56f39520f8b58e5256641c6520041c6b35bda549be30639a95a907314831041ace2f6ad2728c1ee6b16a4dab79ca99c69ac7292b83e241942011cc8aded2a4f1acb1cd4ad4f8c06520041320f7b569396b387358b52630794831040839a72a671ab56ea4ae0f8b58e08047320832ca93c6b35bd92b53e30639a0104c838ca4a4e5ace2f6aad498c1ee6b041020e629079c6ad5bce5483e2d6394959cc820ca100b1acd6f69526f8c18e6a56a320e3290020eb38bdab49ca307b9ac5a928398a418820 (u*27+v)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma plus27_ok : every (fun u => every (fun v =>
    decide (plus27 u v < 27) && every (fun i =>
      trit (plus27 u v) i == (trit u i + trit v i) % 3) 3) 27) 27 = true := by
  decide +kernel

lemma plus27_facts (u v : ℕ) (hu : u < 27) (hv : v < 27) :
    plus27 u v < 27 ∧ ∀ j < 3, trit (plus27 u v) j = (trit u j + trit v j) % 3 := by
  have h := every_sound (every_sound plus27_ok hu) hv
  simp only [Bool.and_eq_true,decide_eq_true_eq,every_iff,beq_iff_eq] at h
  exact h

def rowSum (u v : ℕ) :=
  plus27 (u % 27) (v % 27) + plus27 (u/27 % 27) (v/27 % 27)*27

lemma trit_low (u j : ℕ) (hj : j < 3) : trit (u % 27) j = trit u j := by
  interval_cases j <;> norm_num [trit] <;> omega

lemma trit_hi (u j : ℕ) : trit (u/27) j = trit u (3+j) := by
  rw [trit,trit,Nat.div_div_eq_div_mul,pow_add]
  rfl

lemma rowSum_read {j : ℕ} (hj : j < 6) (u v : ℕ) :
    trit (rowSum u v) j = (trit u j + trit v j) % 3 := by
  have hl := plus27_facts _ _ (Nat.mod_lt u (by decide)) (Nat.mod_lt v (by decide))
  have hh := plus27_facts _ _ (Nat.mod_lt (u/27) (by decide)) (Nat.mod_lt (v/27) (by decide))
  by_cases h : j < 3
  · rw [← trit_low _ _ h,rowSum,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl.1,
      hl.2 _ h,trit_low _ _ h,trit_low _ _ h]
  obtain ⟨d,hd⟩ : ∃ d, j = 3+d := ⟨j-3,by omega⟩
  subst j
  have h3 : d < 3 := by omega
  rw [← trit_hi,rowSum,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hl.1,zero_add,
    hh.2 _ h3,trit_low _ _ h3,trit_low _ _ h3,trit_hi,trit_hi]

def queryCode (r : ℕ → ℕ) : Query → ℕ
  | .empty => 0
  | .single i => rowSum (r i.val) (r i.val)
  | .triple i j k _ _ _ => rowSum (rowSum (r i.val) (r j.val)) (r k.val)

variable {m n : ℕ}

def holdsRows (x : View n) (r : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ i : Index, i.val < d → r i.val = rwCode x i

lemma queryCode_read {x : View n} {r : ℕ → ℕ} (hn : n ≤ 6) (hr : holdsRows x r 7)
    (a : Query) (j : Fin n) :
    (trit (queryCode r a) j.val : K) = a.value (x j) := by
  have hj : j.val < 6 := by omega
  have add (u v : ℕ) :
      (trit (rowSum u v) j.val : K) = (trit u j.val : K) + trit v j.val := by
    rw [rowSum_read hj,ZMod.natCast_mod, Nat.cast_add]
  have elem (i : Index) :
      (trit (r i.val) j.val : K) = x j i := by
    rw [hr i i.isLt,rwCode_read,ZMod.natCast_zmod_val]
  cases a with
  | empty => simp [queryCode,trit,Query.value]
  | single i =>
    rw [queryCode,add,elem,Query.value]
    exact (show ∀ z : K, z+z = -z by decide) _
  | triple i k l _ _ _ => simp only [queryCode,add,elem,Query.value]

def sector (width p n r : ℕ) :=
  parity (fun j => forced (trit r j) (fun c => wrong width (p+j) (c : K))) n

def sectorQuery (width p n : ℕ) (r : ℕ → ℕ) (a : Query) :=
  forced (queryCode r a) (sector width p n)

lemma sector_read {x : View n} {r : ℕ → ℕ} (hn : n ≤ 6) (hr : holdsRows x r 7)
    (a : Query) (width p k : ℕ) :
    atBit (sectorQuery width p n r a) k =
      ∑ j : Fin n, atBit (wrong width (p+j.val) (a.value (x j))) k := by
  rw [sectorQuery,forced_eq,sector,parity_read]
  simp only [forced_eq,queryCode_read hn hr]

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}

def parityStep (m n : ℕ) (r h : ℕ → ℕ) (a : Query) :=
  sectorQuery (m+n) 0 m r a ^^^ sectorQuery (m+n) m n h a

lemma parityStep_read {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    {r q : ℕ → ℕ} (hm : m ≤ 6) (hn : n ≤ 6) (hr : holdsRows x r 7) (hq : holdsRows y q 7)
    (a : Query) :
    (parityStep m n r q a).testBit (ternary u v) = false := by
  rw [← false_of_zero,parityStep,atBit_xor,sector_read hm hr,sector_read hn hq]
  have he := fault_read h a
  rw [fault,parity_read,Fin.sum_univ_add (a := m) (b := n)] at he
  simp only [Fin.val_castAdd,Fin.val_natAdd,serial_left,serial_right] at he
  simpa only [zero_add] using he

def sift (m n : ℕ) (r h : ℕ → ℕ) : List Query → ℕ → ℕ
  | [],U => U
  | a :: l,U =>
    let V := U ||| parityStep m n r h a
    if V = board (3^(m+n)) then V
    else forced V (sift m n r h l)

lemma sift_read {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    {r q : ℕ → ℕ} (hm : m ≤ 6) (hn : n ≤ 6) (hr : holdsRows x r 7) (hq : holdsRows y q 7)
    {U : ℕ} (hU : U.testBit (ternary u v) = false) (l : List Query) :
    (sift m n r q l U).testBit (ternary u v) = false := by
  induction l generalizing U with
  | nil => exact hU
  | cons a l ih =>
    have hv : (U ||| parityStep m n r q a).testBit (ternary u v) = false := by
      rw [Nat.testBit_or,hU,parityStep_read h hm hn hr hq]
      rfl
    rw [sift]
    split
    · exact hv
    rw [forced_eq]
    exact ih hv

def decodeRows (n : ℕ) (h : ℕ → ℕ) : View n :=
  fun j i => (trit (h i.val) j.val : K)

lemma holdsRows.decode {x : View n} {h : ℕ → ℕ} (hh : holdsRows x h 7) : decodeRows n h = x := by
  funext j i
  rw [decodeRows,hh i i.isLt,rwCode_read,ZMod.natCast_zmod_val]

def surviving (m n : ℕ) (r h : ℕ → ℕ) :=
  board (3^(m+n)) ^^^ sift m n r h tests 0

lemma surviving_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    {r q : ℕ → ℕ} (hm : m ≤ 6) (hn : n ≤ 6) (hr : holdsRows x r 7) (hq : holdsRows y q 7) :
    (surviving m n r q).testBit (ternary u v) = true := by
  have ht : ternary u v < 3^(m+n) := encode_lt (fun _ _ => ZMod.val_lt _)
  rw [surviving,Nat.testBit_xor,board_read ht,sift_read h hm hn hr hq (by simp)]
  rfl

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}

def domains (m n s t : ℕ) (r q : ℕ → ℕ) (i z e : ℕ) :=
  let a := r i
  cutAll (fun j =>
    forced (threshold m (r j) a) fun d =>
    forced (needed m n s (r j) a) fun c =>
    forced (q j) (fun w => pool n t w d c))
    (available n z e) i

lemma domains_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    (hp : ∀ j, positive (y j)) (ho : inOrder y t)
    {r q : ℕ → ℕ} {i : Index} {z e : ℕ} (hr : holdsRows x r 7) (hq : holdsRows y q i.val)
    (hc : clean y t i.val z e) :
    (domains m n (sgCode s) (sgCode t) r q i.val z e).testBit (rwCode y i) = true := by
  refine cutAll_bit (hc.available hp ho) fun j hj => ?_
  let k : Index := ⟨j,by omega⟩
  have hx : r j = rwCode x k := hr k k.isLt
  have hy : q j = rwCode y k := hq k hj
  rw [forced_eq,forced_eq,forced_eq,hx,hy,hr i i.isLt]
  exact pool_sound h (ne_of_lt hj)

lemma holdsRows.enter {y : View n} {i : Index} {q : ℕ → ℕ} (h : holdsRows y q i.val) :
    holdsRows y (Seven.enter q i.val (rwCode y i)) (i.val+1) := by
  intro k hk
  by_cases he : k = i
  · subst k
    simp [Seven.enter]
  have hn : k.val ≠ i.val := fun h => he (Fin.ext h)
  simp only [Seven.enter,if_neg hn,h k (by omega)]

def rowTotal (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => rowSum (rowTotal q k) (q k)

lemma rowTotal_trit {j : ℕ} (hj : j < 6) (q : ℕ → ℕ) (k : ℕ) :
    (trit (rowTotal q k) j : K) = ∑ i ∈ range k, (trit (q i) j : K) := by
  induction k with
  | zero => simp [rowTotal,trit]
  | succ k ih =>
    rw [rowTotal,rowSum_read hj,ZMod.natCast_mod,Nat.cast_add,ih,sum_range_succ]

def lastRow (n : ℕ) (q : ℕ → ℕ) :=
  let a := rowTotal q 6
  rowSum a a % 3^n

lemma trit_encode (u n : ℕ) : encode 3 (trit u) n = u % 3^n := by
  induction n with
  | zero => simp [encode,Nat.mod_one]
  | succ n ih =>
    rw [encode,ih,trit,pow_succ,mul_comm (u / 3^n % 3)]
    have he := Nat.mod_add_div (u % (3^n * 3)) (3^n)
    rwa [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at he

lemma encode_trit_ext {u v n : ℕ} (hv : v < 3^n) (h : ∀ j < n, trit u j = trit v j) :
    u % 3^n = v := by
  have he {k : ℕ} (hk : k ≤ n) : encode 3 (trit u) k = encode 3 (trit v) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [encode,encode,ih (by omega),h k hk]
  simpa only [trit_encode,Nat.mod_eq_of_lt hv] using he (Nat.le_refl n)

lemma lastRow_eq {y : View n} {q : ℕ → ℕ} (hn : n ≤ 6) (hc : ∀ j, ∑ i, y j i = 0)
    (hq : holdsRows y q 6) : lastRow n q = rwCode y 6 := by
  refine encode_trit_ext (imageTrit_lt _ _) (fun j hj => ?_)
  let b : Fin n := ⟨j,hj⟩
  have hj' : j < 6 := by omega
  have he : (trit (rowTotal q 6) j : K) + y b 6 = 0 := by
    rw [rowTotal_trit hj',← Fin.sum_univ_eq_sum_range]
    have hh (k : Fin 6) : (trit (q k.val) j : K) = y b k.castSucc := by
      have hx : q k.val = rwCode y k.castSucc := hq k.castSucc k.isLt
      rw [hx]
      change (trit (rwCode y k.castSucc) b.val : K) = _
      rw [rwCode_read,ZMod.natCast_zmod_val]
    simp only [hh]
    have hb := hc b
    rw [Fin.sum_univ_castSucc,show Fin.last 6 = (6:Index) by decide] at hb
    exact hb
  change trit (rowSum _ _) j = trit (rwCode y 6) b.val
  rw [rwCode_read]
  have ht : trit (rowSum (rowTotal q 6) (rowTotal q 6)) j < 3 := Nat.mod_lt _ (by decide)
  rw [← ZMod.val_natCast_of_lt ht,rowSum_read hj',ZMod.natCast_mod,Nat.cast_add]
  exact congrArg ZMod.val ((show ∀ a b : K, a+b=0 → a+a=b by decide) _ _ he)

def fixedWalk (m n s t : ℕ) (r : ℕ → ℕ) (finish : (ℕ → ℕ) → Bool) :
    ℕ → ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0,z,e,q => forced (lastRow n q) fun w =>
      !(domains m n s t r q 6 z e).testBit w || finish (enter q 6 w)
  | d+1,z,e,q =>
      let i := 6-(d+1)
      traverseSet shortChoice (fun w =>
        forced (z &&& zeroRow n w) fun b => forced (e &&& tieRow n w) fun c =>
          fixedWalk m n s t r finish d b c (enter q i w))
        (3^n) (domains m n s t r q i z e)

lemma fixedWalk_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    (hp : ∀ j, positive (y j)) (ho : inOrder y t)
    {r q : ℕ → ℕ} {d z e : ℕ} (hn : n ≤ 6) (hd : d ≤ 6)
    (hr : holdsRows x r 7) (hq : holdsRows y q (6-d))
    (hc : clean y t (6-d) z e) {finish : (ℕ → ℕ) → Bool}
    (hf : ∀ k, holdsRows y k 7 → finish k ≠ true)
    (hw : fixedWalk m n (sgCode s) (sgCode t) r finish d z e q = true) : False := by
  induction d generalizing z e q with
  | zero =>
    have hq' : holdsRows y q (6:Index).val := hq
    have hb := domains_sound h hp ho hr hq' hc
    rw [fixedWalk,forced_eq,lastRow_eq hn h.centers hq] at hw
    change (!(domains _ _ _ _ _ _ (6:Index).val z e).testBit _ || _) = _ at hw
    rw [hb,Bool.not_true,Bool.false_or] at hw
    exact hf _ hq'.enter hw
  | succ d ih =>
    let i : Index := ⟨6-(d+1),by omega⟩
    have hq' : holdsRows y q i.val := hq
    have hc' : clean y t i.val z e := hc
    rw [fixedWalk] at hw
    have hc0 := domains_sound (i := i) h hp ho hr hq' hc'
    have hb := traverseSet_sound (j := rwCode y i)
      (v := domains m n (sgCode s) (sgCode t) r q i.val z e) hw hc0
    rw [forced_eq,forced_eq] at hb
    have he : 6-d = i.val+1 := by simp only [i]; omega
    exact ih (by omega) (he.symm ▸ hq'.enter) (he.symm ▸ hc'.next) hb

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ} {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K}

lemma Extension.neg (h : Extension x y s t u v) : Extension x y (-s) (-t) u v := by
  refine ⟨fun j => ?_,fun j => ?_,h.centers,?_,h.distance,?_⟩
  · rcases h.left j with h|h <;> simp [h]
  · rcases h.right j with h|h <;> simp [h]
  · intro i k hik
    simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,h.pairs i k hik,mul_neg]
  intro a
  simpa only [Pi.neg_apply,neg_mul,sum_neg_distrib,← neg_add,neg_eq_zero] using h.tests a

lemma Extension.recolumn (h : Extension x y s t u v) (r : Equiv.Perm (Fin m)) :
    Extension (x ∘ r) y (s ∘ r) t (u ∘ r) v := by
  refine ⟨fun j => h.left (r j),h.right,h.centers,?_,?_,?_⟩
  · intro i k hik
    rw [← h.pairs _ _ hik,← Equiv.sum_comp r (fun j => s j * realPart (x j i+x j k))]
    rfl
  · intro i k hik
    have he : gap (x ∘ r) i k = gap x i k := by
      rw [gap_sum,gap_sum]
      exact Equiv.sum_comp r (fun j => if x j i ≠ x j k then (1:ℕ) else 0)
    rw [he]
    exact h.distance _ _ hik
  intro a
  have he := h.tests a
  rw [← Equiv.sum_comp r (fun j => s j * cost a (x j) (u j))] at he
  exact he

lemma Extension.mirror (h : Extension x y s t u v) : Extension (-x) y s t (-u) v := by
  refine ⟨h.left,h.right,h.centers,?_,?_,?_⟩
  · intro i k hik
    simpa only [Pi.neg_apply,← neg_add,realPart,neg_eq_zero] using h.pairs i k hik
  · intro i k hik
    have hh : gap (-x) i k = gap x i k := by simp [gap]
    rw [hh]
    exact h.distance _ _ hik
  intro a
  have he (j : Fin m) : cost a ((-x) j) ((-u) j) = cost a (x j) (u j) := by
    change cost a (fun i => -x j i) (-u j) = _
    simpa only [neg_one_mul,Pi.neg_apply] using cost_mul a (x j) (u j)
      (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0))
  simp only [he,h.tests a]

lemma Further.mirror (h : Further x y s t u v) : Further (-x) y s t (-u) v := by
  have he : joined9 (-x) y s (-u) v = joined9 x y (-s) u v := by
    funext j i
    rcases j with j|j <;> rcases i with _|(_|i) <;>
      simp only [joined9,Sum.elim_inl,Sum.elim_inr,vec9,Pi.neg_apply,Int.cast_neg,← neg_add,neg_mul,mul_neg]
  refine ⟨?_,?_,?_⟩ <;> rw [he]
  · exact h.neg.cap
  · exact h.neg.distance
  · exact h.neg.missing

def negative {n : ℕ} (t : Fin n → ℤ) :=
  (univ.filter (fun j => t j = -1)).card

lemma negative_le {n : ℕ} (t : Fin n → ℤ) : negative t ≤ n := by
  simpa [negative] using card_le_univ (univ.filter (fun j => t j = -1))

lemma negative_neg {n : ℕ} {t : Fin n → ℤ} (ht : ∀ i, t i = 1 ∨ t i = -1) :
    negative (-t) = n - negative t := by
  have he : univ.filter (fun j => (-t) j = -1) =
      univ.filter (fun j => ¬t j = -1) := by
    ext j
    rcases ht j with h|h <;> simp [h]
  unfold negative
  rw [he]
  have hh := card_filter_add_card_filter_not (s := univ) (fun j => t j = -1)
  rw [card_univ,Fintype.card_fin] at hh
  omega

lemma negative_perm {n : ℕ} (t : Fin n → ℤ) (r : Equiv.Perm (Fin n)) :
    negative (t ∘ r) = negative t := by
  unfold negative
  simpa [sum_boole,Function.comp_apply] using Equiv.sum_comp r (fun j => if t j = -1 then (1:ℕ) else 0)

lemma negative_bit {n : ℕ} {t : Fin n → ℤ}
    (ht : ∀ i, t i = 1 ∨ t i = -1)
    (hs : ∀ i j, i < j → t j = -1 → t i = -1) :
    sgCode t = board (negative t) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [board,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < n
  · let a : Fin n := ⟨j,hj⟩
    have hv : a.val = j := rfl
    have hx : (sgCode t).testBit j = decide (t a ≠ 1) := sgCode_read t a
    rw [hx]
    by_cases ha : t a = -1
    · have hm : Iic a ⊆ univ.filter (fun i => t i = -1) := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ i,?_⟩
        rcases (mem_Iic.mp hi).eq_or_lt with he|he
        · rwa [he]
        exact hs _ _ he ha
      have hlt : j < negative t := by
        have hk := card_le_card hm
        rw [Fin.card_Iic,hv] at hk
        exact hk
      simp [ha,hlt]
    have hm : univ.filter (fun i => t i = -1) ⊆ Iio a := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      refine mem_Iio.mpr ?_
      by_contra! hge
      rcases hge.eq_or_lt with he|he
      · exact ha (he.symm ▸ hh)
      exact ha (hs _ _ he hh)
    have hle : negative t ≤ j := by
      have hk := card_le_card hm
      rwa [Fin.card_Iio,hv] at hk
    simp [(ht a).resolve_right ha,not_lt.mpr hle]
  have hn : negative t ≤ j := (negative_le t).trans (by omega)
  rw [Nat.testBit_lt_two_pow ((sgCode_lt t).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [not_lt.mpr hn]

lemma number_lt (q : Color) (k : ℕ) : number q k < 3^k := by
  induction k with
  | zero => simp [number]
  | succ k ih =>
    have hq : (q (Fin.ofNat 7 k)).val < 3 := ZMod.val_lt _
    rw [number,pow_succ]
    omega

def activeProblem (x : View m) (n a b : ℕ) :=
  ∃ y : View n, ∃ s t u v, Extension x y s t u v ∧ Further x y s t u v ∧
    sgCode s = a ∧ negative t = b

lemma activeProblem.ordered {a b : ℕ} (h : activeProblem x n a b) :
    ∃ y : View n, ∃ s t u v, Extension x y s t u v ∧ Further x y s t u v ∧
      sgCode s = a ∧ sgCode t = board b ∧ (∀ j, positive (y j)) ∧ inOrder y t := by
  obtain ⟨y,s,t,u,v,he,hf,rfl,rfl⟩ := h
  choose d hd hp using fun j => make_positive (y j)
  let z : View n := fun j i => d j * y j i
  let cost (j : Fin n) := (if t j = -1 then 0 else 3^7) + number (z j) 7
  obtain ⟨r,hr⟩ := arrangement cost
  have ht (i j : Fin n) (hij : i < j) (hj : t (r j) = -1) : t (r i) = -1 := by
    have hh : cost (r i) ≤ cost (r j) := hr hij.le
    simp only [cost,hj,ite_true] at hh
    have hu := number_lt (z (r j)) 7
    by_contra hn
    rw [if_neg hn] at hh
    omega
  refine ⟨z ∘ r,s,t ∘ r,u,_,(he.sign hd).sort r,(hf.sign hd).sort r,rfl,
    ?_,fun j => hp (r j),?_⟩
  · rw [negative_bit (t := t ∘ r) (fun i => he.right (r i)) ht,negative_perm]
  intro i j hij hsg k hk
  have hle : cost (r i) ≤ cost (r j) := hr hij.le
  change t (r i) = t (r j) at hsg
  simp only [cost,hsg,add_le_add_iff_left] at hle
  exact number_order hle k.isLt hk

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ} {x : View m} {a b : ℕ}

def pop (m a : ℕ) := tally (fun j => if a.testBit j then 1 else 0) m

lemma pop_eq {s : Fin m → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1) :
    pop m (sgCode s) = negative s := by
  rw [pop,tally_eq,negative]
  have h (j : Fin m) : (sgCode s).testBit j.val = true ↔ s j = -1 := by
    rcases hs j with hj|hj <;> simp [sgCode_read,hj]
  simp only [h,sum_boole,Nat.cast_id]

lemma total_signs {s : Fin m → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1) :
    ∑ j, s j = (m:ℤ) - 2*negative s := by
  have he (j : Fin m) : s j = 1 - 2*(if s j = -1 then 1 else 0) := by
    rcases hs j with h|h <;> simp [h]
  rw [sum_congr rfl (fun j (_ : j ∈ (univ : Finset (Fin m))) => he j),
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← mul_sum,sum_boole,negative]

lemma activeProblem.congruent (h : activeProblem x n a b) :
    (m+n) % 3 = (2*(pop m a+b)) % 3 := by
  obtain ⟨y,s,t,u,v,he,_,rfl,rfl⟩ := h
  have hc : ∀ r : K, (realPart r : K) = -1 := by decide
  have hh := congrArg (Int.cast (R := K)) (he.tests Query.empty)
  simp only [cost,Int.cast_add,Int.cast_sum,Int.cast_mul,hc,mul_neg_one,
    sum_neg_distrib,Int.cast_zero,← neg_add,neg_eq_zero] at hh
  rw [← Int.cast_sum,← Int.cast_sum,total_signs he.left,total_signs he.right] at hh
  push_cast at hh
  rw [pop_eq he.left]
  have eqn : ((m+n : ℕ) : K) = ((2*(negative s + negative t) : ℕ) : K) := by
    push_cast
    linear_combination hh
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eqn

def flipBits (m a : ℕ) := board m ^^^ a

lemma flipBits_eq {s : Fin m → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1) :
    sgCode (-s) = flipBits m (sgCode s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [flipBits,Nat.testBit_xor]
  by_cases hj : j < m
  · rw [board_read hj]
    let i : Fin m := ⟨j,hj⟩
    change (sgCode (-s)).testBit i.val = Bool.xor true ((sgCode s).testBit i.val)
    rcases hs i with h|h <;> simp [sgCode_read,h]
  have hh : (2:ℕ)^m ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((sgCode_lt _).trans_le hh),
    Nat.testBit_lt_two_pow ((sgCode_lt _).trans_le hh)]
  simp [board,Nat.shiftLeft_eq,hj]

lemma activeProblem.neg (h : activeProblem x n a b) :
    activeProblem x n (flipBits m a) (n-b) := by
  obtain ⟨y,s,t,u,v,he,hf,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,_,he.neg,hf.neg,flipBits_eq he.left,negative_neg he.right⟩

lemma activeProblem.mirror (h : activeProblem x n a b) :
    activeProblem (-x) n a b := by
  obtain ⟨y,s,t,u,v,he,hf,h₁,h₂⟩ := h
  exact ⟨_,_,_,_,_,he.mirror,hf.mirror,h₁,h₂⟩

lemma activeProblem.route (h : activeProblem x n a b) (r : Equiv.Perm Index)
    (p : Equiv.Perm (Fin m)) {c : ℕ} (hc : c < 2^m)
    (heq : ∀ j : Fin m, c.testBit j.val = a.testBit (p j).val) :
    activeProblem (fun j => x (p j) ∘ r) n c b := by
  obtain ⟨y,s,t,u,v,he,hf,rfl,hb⟩ := h
  refine ⟨_,_,_,_,_,(he.recolumn p).permute r,(hf.recolumn p).permute r,?_,hb⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · let i : Fin m := ⟨j,hj⟩
    change (sgCode (s ∘ p)).testBit i.val = c.testBit i.val
    rw [heq,sgCode_read,sgCode_read]
    rfl
  have hh : (2:ℕ)^m ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((sgCode_lt _).trans_le hh),Nat.testBit_lt_two_pow (hc.trans_le hh)]

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

lemma cell_ext {p q w : ℕ} (hp : p < 2^w) (hq : q < 2^w)
    (h : ∀ i < w, p.testBit i = q.testBit i) : p = q := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact h _ hi
  have hh : (2:ℕ)^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (hp.trans_le hh),Nat.testBit_lt_two_pow (hq.trans_le hh)]

lemma cell_assemble {w h i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < h, f j < 2^w)
    (hi : i < h) : cell w (assemble w f h) i = f i := by
  refine cell_ext (cell_size _ _ _) (hf i hi) fun b hb => ?_
  rw [cell_read hb,assemble_read hf hi hb]

lemma cell_xor (w x y i : ℕ) :
    cell w (x ^^^ y) i = cell w x i ^^^ cell w y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [cell,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
  cases x.testBit (w*i+b) <;> cases y.testBit (w*i+b) <;>
    cases (board w).testBit b <;> rfl

def copied (n a : ℕ) := a * assemble 64 (fun _ => 1) (3^n)

lemma copied_read {n i a : ℕ} (ha : a < 2^64) (hi : i < 3^n) :
    cell 64 (copied n a) i = a := by
  rw [copied,assemble_mul,cell_assemble (fun _ _ => by simpa using ha) hi,mul_one]

def pivot (n z code : ℕ) :=
  z ^^^ (cell 64 code 0 * flags 64 (3^n) z ((code >>> 64) % 64))

lemma pivot_read {n i : ℕ} (hi : i < 3^n) (z code : ℕ) :
    cell 64 (pivot n z code) i =
      cell 64 z i ^^^ (if (cell 64 z i).testBit ((code >>> 64) % 64) then cell 64 code 0 else 0) := by
  rw [pivot,cell_xor,flags_eq (by decide),assemble_mul,
    cell_assemble (fun _ _ => by split <;> simp <;> exact cell_size 64 code 0) hi,
    cell_read (Nat.mod_lt _ (by decide))]
  split <;> simp

def flatten (n z tape : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 => pivot n (flatten n z tape k) (cell 70 tape k)

lemma flatten_read {m n i j x y : ℕ} (hi : i < 3^m) (hj : j < 3^n)
    (he : cell 64 x i = cell 64 y j) (tape k : ℕ) :
    cell 64 (flatten m x tape k) i = cell 64 (flatten n y tape k) j := by
  induction k with
  | zero => exact he
  | succ k ih => rw [flatten,flatten,pivot_read hi,pivot_read hj,ih]

def smear (z : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 => let w := smear z k
           w ||| (w >>> (2^k))

lemma smear_clear {z j k : ℕ} (h : ∀ t < 2^k, z.testBit (j+t) = false) :
    (smear z k).testBit j = false := by
  induction k generalizing j with
  | zero => simpa only [smear,Nat.add_zero] using h 0 (by decide)
  | succ k ih =>
    rw [pow_succ] at h
    rw [smear,Nat.testBit_or,Nat.testBit_shiftRight,ih (fun t ht => h _ (by omega))]
    rw [add_comm _ j]
    have hh : (smear z k).testBit (j+2^k) = false := by
      apply ih
      intro t ht
      rw [add_assoc]
      exact h _ (by omega)
    rw [hh]
    rfl

def atZero (n z : ℕ) :=
  let ones := assemble 64 (fun _ => 1) (3^n)
  ones ^^^ (ones &&& smear z 6)

lemma atZero_read {n z i : ℕ} (hi : i < 3^n) (h : cell 64 z i = 0) :
    (atZero n z).testBit (64*i) = true := by
  have ht : (assemble 64 (fun _ => 1) (3^n)).testBit (64*i) = true := by
    have he := assemble_read (w := 64) (f := fun _ => 1) (fun _ _ => by decide) hi
      (show 0 < 64 by decide)
    exact he
  have hz : (smear z 6).testBit (64*i) = false := by
    apply smear_clear
    intro t hv
    have h' : t < 64 := hv
    rw [← cell_read h',h]
    simp
  rw [atZero,Nat.testBit_xor,Nat.testBit_and,ht,hz]
  rfl

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}

def columnCode (r : ℕ → ℕ) (j : ℕ) :=
  assemble 2 (fun i => trit (r i) j) 7

def word7 (z : ℕ) : Color := fun i => readWord z i.val

lemma columnCode_read {x : View n} {r : ℕ → ℕ} (hr : holdsRows x r 7) (j : Fin n) :
    word7 (columnCode r j.val) = x j := by
  funext i
  have hv : ∀ i < 7, trit (r i) j.val < 2^2 :=
    fun i _ => (Nat.mod_lt _ (show 0 < 3 by decide)).trans (by decide)
  rw [word7,readWord,columnCode,cell_assemble hv i.isLt,hr i i.isLt,rwCode_read,
    ZMod.natCast_zmod_val]

def signalQuery (k : ℕ) : Query := tests.getD k .empty

def signal (z c : ℕ) := flagsFor 43 fun k =>
  decide ((signalQuery k).value (word7 z) + (c:K) ≠ 0)

lemma flagsFor_iff {i n : ℕ} {f : ℕ → Bool} :
    (flagsFor n f).testBit i = true ↔ i < n ∧ f i = true := by
  refine ⟨flag_true,fun h => ?_⟩
  exact (collect_read _ _ _).mpr ⟨i,h.1,by simp [h.2,Nat.shiftLeft_eq]⟩

lemma signal_lt (z c : ℕ) : signal z c < 2^64 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra! hh
  have ht : (signal z c).testBit i = true := by simpa using hh
  have he := flag_true ht
  omega

lemma signal_val {k : ℕ} (z c : ℕ) :
    atBit (signal z c) k =
      if k < 43 then (cost (signalQuery k) (word7 z) (c:K) : Bit) else 0 := by
  simp only [atBit,signal,flagsFor_iff]
  by_cases hk : k < 43
  · simp only [hk,true_and,decide_eq_true_eq,ite_true,cost]
    exact (show ∀ a : K, (if a ≠ 0 then (1:Bit) else 0) = (realPart a : Bit) by decide) _
  simp [hk]

def slices (n j c : ℕ) :=
  assemble 64 (fun p => if trit p j = c then 1 else 0) (3^n)

def sectorMask (n j z : ℕ) :=
  signal z 0 * slices n j 0 ^^^ signal z 1 * slices n j 1 ^^^ signal z 2 * slices n j 2

def phCode (u : Fin n → K) := imageTrit (pad u 0) n

lemma phCode_lt (u : Fin n → K) : phCode u < 3^n := imageTrit_lt _ _

lemma slice_cell (j : Fin n) (u : Fin n → K) (z c : ℕ) :
    cell 64 (signal z c * slices n j.val c) (phCode u) =
      if (u j).val = c then signal z c else 0 := by
  have hv : trit (phCode u) j.val = (u j).val := by
    rw [phCode,trit_read j.isLt,pad_read]
  rw [slices,assemble_mul,cell_assemble (fun i _ => ?_) (phCode_lt u),hv]
  · split <;> simp
  split <;> simp <;> exact signal_lt z c

lemma sectorMask_cell (j : Fin n) (u : Fin n → K) (z : ℕ) :
    cell 64 (sectorMask n j.val z) (phCode u) = signal z (u j).val := by
  rw [sectorMask,cell_xor,cell_xor,slice_cell,slice_cell,slice_cell]
  have hv := ZMod.val_lt (u j)
  interval_cases h : (u j).val <;> simp

def queryPack (n : ℕ) (r : ℕ → ℕ) :=
  parity (fun j => forced (columnCode r j) (sectorMask n j)) n

lemma queryPack_cell {x : View n} {r : ℕ → ℕ} (hr : holdsRows x r 7)
    (u : Fin n → K) {k : ℕ} (hk : k < 64) :
    atBit (cell 64 (queryPack n r) (phCode u)) k =
      ∑ j, if k < 43 then (cost (signalQuery k) (x j) (u j) : Bit) else 0 := by
  have atcell (w i : ℕ) :
      atBit (cell 64 w i) k = atBit w (64*i+k) := by rw [atBit,atBit,cell_read hk]
  rw [atcell,queryPack,parity_read]
  refine sum_congr rfl fun j _ => ?_
  rw [← atcell,forced_eq,sectorMask_cell,signal_val,columnCode_read hr,ZMod.natCast_zmod_val]

lemma queryPair {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    {r q : ℕ → ℕ} (hr : holdsRows x r 7) (hq : holdsRows y q 7) :
    cell 64 (queryPack m r) (phCode u) =
      cell 64 (queryPack n q) (phCode v) := by
  refine cell_ext (cell_size _ _ _) (cell_size _ _ _) fun k hk => ?_
  apply Bool.eq_iff_iff.mpr
  rw [← atBit_iff,← atBit_iff,queryPack_cell hr u hk,queryPack_cell hq v hk]
  by_cases hlt : k < 43
  · have hc := congrArg (Int.cast (R := Bit)) (h.tests (signalQuery k))
    simp only [Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_zero,fun j => bit_unit (h.left j),
      fun j => bit_unit (h.right j),one_mul] at hc
    have hh := eq_neg_of_add_eq_zero_left hc
    rw [show ∀ a : Bit, -a = a by decide] at hh
    simp only [hlt,ite_true,hh]
  simp [hlt]

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {A : Type} {m n : ℕ}

lemma encode_serial (B : ℕ) (map : A → ℕ) (u : Fin m → A) (v : Fin n → A) (d : A) :
    encode B (fun j => map (serial u v d j)) (m+n) =
      encode B (fun j => map (pad u d j)) m + B^m * encode B (fun j => map (pad v d j)) n := by
  let f (j : ℕ) := map (serial u v d j)
  let g (j : ℕ) := map (pad u d j)
  let h (j : ℕ) := map (pad v d j)
  have init {i : ℕ} (hi : i ≤ m) : encode B f i = encode B g i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [encode,encode,ih (by omega)]
      simp [f,g,serial,show i < m by omega]
  have cat (i : ℕ) : encode B f (m+i) = encode B g m + B^m * encode B h i := by
    induction i with
    | zero => simpa [encode] using init (Nat.le_refl m)
    | succ i ih =>
      have hs : f (m+i) = h i := by simp [f,h,serial]
      rw [Nat.add_succ,encode,ih,encode,hs,pow_add]
      ring
  exact cat n

lemma ternary_split (u : Fin m → K) (v : Fin n → K) :
    ternary u v = phCode u + 3^m * phCode v := encode_serial 3 ZMod.val u v 0

lemma sign_split (s : Fin m → ℤ) (t : Fin n → ℤ) :
    signCode s t = sgCode s + 2^m * sgCode t :=
  encode_serial 2 (fun a => if a = 1 then 0 else 1) s t 1

def crossScan (m n X tape pivots : ℕ) (q : ℕ → ℕ) (finish : ℕ → Bool) :=
  forced (queryPack n q) fun Y =>
    traverseSet longChoice (fun v =>
      let j := v / 64
      let hits := X ^^^ copied m (cell 64 Y j)
      traverseSet longChoice (fun u => finish (u/64 + 3^m*j))
        (3^m) (atZero m hits))
      (3^n) (atZero n (flatten n Y tape pivots))

lemma crossScan_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v)
    {r q : ℕ → ℕ} (hr : holdsRows x r 7) (hq : holdsRows y q 7)
    {tape pivots : ℕ} (ht : flatten m (queryPack m r) tape pivots = 0)
    {finish : ℕ → Bool} (hc : crossScan m n (queryPack m r) tape pivots q finish = true) :
    finish (ternary u v) = true := by
  have he := queryPair h hr hq
  have hf := flatten_read (phCode_lt u) (phCode_lt v) he tape pivots
  rw [ht] at hf
  simp only [cell,Nat.zero_shiftRight,Nat.zero_and] at hf
  have hv := atZero_read (phCode_lt v) hf.symm
  rw [crossScan,forced_eq] at hc
  have hh := traverseSet_sound hc hv
  rw [Nat.mul_div_cancel_left _ (show 0 < 64 by decide)] at hh
  have hx : cell 64 (queryPack m r ^^^ copied m (cell 64 (queryPack n q) (phCode v))) (phCode u) = 0 := by
    rw [cell_xor,copied_read (cell_size _ _ _) (phCode_lt u),he,Nat.xor_self]
  have hh' := traverseSet_sound hh (atZero_read (phCode_lt u) hx)
  rw [Nat.mul_div_cancel_left _ (show 0 < 64 by decide),← ternary_split] at hh'
  exact hh'

def crossWalk (m n s t tape pivots : ℕ) (r : ℕ → ℕ) (finish : (ℕ → ℕ) → ℕ → Bool) :=
  forced (queryPack m r) fun X =>
    flatten m X tape pivots == 0 &&
      fixedWalk m n s t r (fun q => crossScan m n X tape pivots q (finish q))
        6 (board n) (startTies n t) (fun _ => 0)

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

def halfTable (hi : Bool) : ℕ :=
  if hi then 0xfffffffffffffffffffffc000000000077fffffffffd99b36e6dde6cc99232443666cdb9b77f7fffffffff3664c919221fffffffffffffffffffff80000000000bffffffffffaaad5bab77daaa548a91046efdffbffff33264cc99efddbb676cc2eeeddbbb77f3bb76eeddf5ccd9b336617ffffffffff555ab756efb554a915220d556add5bbf7fffffffffdaaa548a91073bb76eeddfbbbb76eeddeb99b3666cc3ccc9933267c6efdffbfff7eeddb3b661aaad5bab77effffffffffb554a915220fffffffffffffffffffffc000000000077fffffffffd99b36e6dde6cc99232443666cdb9b77f7fffffffff3664c919221fffffffffffffffffffff800000000007ffffffffffa65cb796efeb34690d22025dfbff7ffff54a92d255f7debda7b541f76edbdb77f3b76dedbbf9ab56d2daa0fffffffffff4cb96f2ddfd668d21a440177effdfffff30e13c267fbbe7d8fb30108f1fe3fffffe3c0f811fbdfbfe7fdc0ddebdb7b77e7f3e4fc99ff89d3f27ee02efdffbffffe61c2784cff77cfb1f6607dd7adf5bbf775eb7d6eff19e3d87b3035dbb6f6ddf9febd2fa55fe8b97e2fdc17fcf93f267d6e7cdf9bbff23c7f0fee0fbaf5beb77eeebd6faddfe33c7b0f6607ffffffffffa65cb796efeb34690d22025dfbff7ffff54a92d255f7debda7b541f76edbdb77f3b76dedbbf9ab56d2daa0fffffffffff4cb96f2ddfd668d21a440d32e5bcb77effffffffffeb34690d22073b76dedbbf7ddbb6f6ddf356ada5b543d52a4b4957a5dfbff7fffbef5ed3daa1a65cb796efdffffffffffd668d21a440bbaf5beb77efbaf5beb77f19e3d87b3056e7cdf9bbf5ff3e4fc99fe478fe1fdc27faf4be957b5dbb6f6ddff45cbf17ee1775eb7d6efdf75eb7d6efe33c7b0f660f98709e133e2efdffbffffbbe7d8fb3067f3e4fc99f377af6deddff13a7e4fdc3ff8f03e047908f1fe3fffdefdff3fee1f30e13c267c5dfbff7ffff77cfb1f660d32e5bcb77effffffffffeb34690d22073b76dedbbf7ddbb6f6ddf356ada5b543d52a4b4957a5dfbff7fffbef5ed3daa1a65cb796efdffffffffffd668d21a440fffffffffffffffffffffc000000000077fffffffffd99b36e6dde6cc99232443666cdb9b77f7fffffffff3664c919221fffffffffffffffffffff80000000000bffffffffffaaad5bab77daaa548a91046efdffbffff33264cc99efddbb676cc2eeeddbbb77f3bb76eeddf5ccd9b336617ffffffffff555ab756efb554a915220d556add5bbf7fffffffffdaaa548a91073bb76eeddfbbbb76eeddeb99b3666cc3ccc9933267c6efdffbfff7eeddb3b661aaad5bab77effffffffffb554a915220fffffffffffffffffffffc000000000077fffffffffd99b36e6dde6cc99232443666cdb9b77f7fffffffff3664c919221fffffffffffffffffffff80000000000 else 0xfffffffffffffffffffffc00000000007fffffffffdffffffc00060000007fffbffffff0001ffffffffffd0000003fffdfffffffffffffffffffff80000000000ffffffbfffffffc00ffe0c0007ff003e7fffffdff81fffe00400fe0003ffffffbfffffe003fffff003fffd0001fffff05ffffff7fffffff801ffc18000ffe007cfffe007ff07ffffff7fffc0007ff003e7fff003fffdffffff800fe0003ffffe0bfff801003fffffffdff810001ffffffdfffc00ffe0ffffffeffff8000ffe007cfffffffffffffffffffffc00000000007fffffffffdffffffc00060000007fffbffffff0001ffffffffffd0000003fffdfffffffffffffffffffff80000000000fffdffffffffe07f0fe1ec03f81e03c27ffeffff879ff03f840f0e01fc0f7fffbfff7ff03c3ff81fc3fffd00fe07bf0f5fffbffffffffc0fe1fc3d807f03c0784fffdf83fff7fe040ffe01c03ffff03fe7ffefc1f805ff0207c0ffe01fffffffebfff7e003ffff8103ffff900ffffff00dfffbf07ffeffc081ffc03807fffe07fcfffc07fff0ffe07ff7e1fc03ffe103fc7ffe03ff87dff03ff80ff601fff0ffe1bfff01f03fdff81ffdff8500fff87f0fdfff80fffe1ffc0ffefc3f807ffc207f8fffdffffffffe07f0fe1ec03f81e03c27ffeffff879ff03f840f0e01fc0f7fffbfff7ff03c3ff81fc3fffd00fe07bf0f5fffbffffffffc0fe1fc3d807f03c0784ff03f87f0f7fffbffffffc03f81e03c27f81fc3fffdfffdffc0f0e01fc0f7e1ebfc0fe103c3fffeffff87900fe07bfffdfe07f0fe1effff7ffffff807f03c0784ff03ffbf0fffff80fffe1c03ffe103fc7f81ffdff85fffc07c0ff601fff0fe1fbfc0ffe03fdfffe03ff87d00fff87ff0dfe07ff7e1fffff01fffc3807ffc207f8ff0207ff00ffffbf07ffec03ffff03fe7f8103ffff9fffdf800ffe01fffffe01bfc081f03fffffefc1f80500ffffffff5fe040ffe01ffff7e0fffd807fffe07fcff03f87f0f7fffbffffffc03f81e03c27f81fc3fffdfffdffc0f0e01fc0f7e1ebfc0fe103c3fffeffff87900fe07bfffdfe07f0fe1effff7ffffff807f03c0784fffffffffffffffffffffc00000000007fffffffffdffffffc00060000007fffbffffff0001ffffffffffd0000003fffdfffffffffffffffffffff80000000000ffffffbfffffffc00ffe0c0007ff003e7fffffdff81fffe00400fe0003ffffffbfffffe003fffff003fffd0001fffff05ffffff7fffffff801ffc18000ffe007cfffe007ff07ffffff7fffc0007ff003e7fff003fffdffffff800fe0003ffffe0bfff801003fffffffdff810001ffffffdfffc00ffe0ffffffeffff8000ffe007cfffffffffffffffffffffc00000000007fffffffffdffffffc00060000007fffbffffff0001ffffffffffd0000003fffdfffffffffffffffffffff80000000000fefffffffffe3c78ef1ddc3c70e21c447f7ffffc775f1e3c7471161e38717fffbfbffff1c45f8f1e3bfffd0f1c38b8eedfdfffffffffc78f1de3bb878e1c43888feffc73ffefe3c471f1c2c3c77ff1c7e7f7fe39c709f1e238c71fe1e3bfffffdbfbff1c1c7ff8f11c7fff50f1dfff8e15fdff8e7ffdfc788e3e385878effe38fcfefe38fff17e3c7ff71dfc3c771d1c7a7f7f1c7c77df1e3ff871ee1e3b8effe2bfbf8e31c7bf8f1ffdff890f1dc778efdfdfc71ffe2fc78ffee3bf878ee3a38f4fefffffffffe3c78ef1ddc3c70e21c447f7ffffc775f1e3c7471161e38717fffbfbffff1c45f8f1e3bfffd0f1c38b8eedfdfffffffffc78f1de3bb878e1c43888fee1ff7feffe23f81f03cc3ff8fe1fc67f70ffbc0f1f11fc0c7f1e1ffc7f7fdfbfb87fd1fc7f88fe07ff7d0ffe3fb81e5fdc3feffdffc47f03e07987ff1fc3f8cfee1c0bfee7e23c7ff023c3ffffd1ffe7f70e05c08df11e3fc7ffe1ffffeffdcbfb87021ffff88f1ffff710fffff7811dfdc3817fdcfc478ffe04787ffffa3ffcfee03fffe1fe23ffe703fc3fff031ff87f701ffc0fdf11fff07fe61fff81ffc3bfb80ff1ff9f88fff9ff0d0fffc0f81fdfdc07fffc3fc47ffce07f87ffe063ff0fee1ff7feffe23f81f03cc3ff8fe1fc67f70ffbc0f1f11fc0c7f1e1ffc7f7fdfbfb87fd1fc7f88fe07ff7d0ffe3fb81e5fdc3feffdffc47f03e07987ff1fc3f8cfe1ff8ff1f7e3fb8ff1fdc3f88fc1f867f0ffc7c7f5f1fdc7c7e1e1fc47e7e3ebf87fe31f87f8fee3ff8f90fe23f38fedfc3ff1fe3efc7f71fe3fb87f11f83f0cfe1fc7bf1efe3f87ef1e3c3f8fe31fbc7f0fe3dc78df1fc3f47ef61fc7f1fe3dbf87f1e1fbdf8fe1fbf8f50fe3f8f8f1dfc3f8f7e3dfc7f0fde3c787f1fc63f78fe1e3f7f11fe3fbf171fec3f8f1f1fba7f0f1fbc7f9f1fdf887eee1fc78ffe23bf878fd1fbbf8fefc5f88d0fe3c7f8ff5fc3c7efe23fc7f7e2e3fd87f1e3e3f74fe1ff8ff1f7e3fb8ff1fdc3f88fc1f867f0ffc7c7f5f1fdc7c7e1e1fc47e7e3ebf87fe31f87f8fee3ff8f90fe23f38fedfc3ff1fe3efc7f71fe3fb87f11f83f0cfefffffffffe3c78ef1ddc3c70e21c447f7ffffc775f1e3c7471161e38717fffbfbffff1c45f8f1e3bfffd0f1c38b8eedfdfffffffffc78f1de3bb878e1c43888feffc73ffefe3c471f1c2c3c77ff1c7e7f7fe39c709f1e238c71fe1e3bfffffdbfbff1c1c7ff8f11c7fff50f1dfff8e15fdff8e7ffdfc788e3e385878effe38fcfefe38fff17e3c7ff71dfc3c771d1c7a7f7f1c7c77df1e3ff871ee1e3b8effe2bfbf8e31c7bf8f1ffdff890f1dc778efdfdfc71ffe2fc78ffee3bf878ee3a38f4fefffffffffe3c78ef1ddc3c70e21c447f7ffffc775f1e3c7471161e38717fffbfbffff1c45f8f1e3bfffd0f1c38b8eedfdfffffffffc78f1de3bb878e1c43888f1e3c778eeffdffffffffc3c70e21c4478f1e3bfffdfeffffc71161e387171ddbc78f1d1c45ff7ffffc7750f1c38bfffde3c78ef1ddffbffffffff878e1c43888f1e3ffb8efffdfc71ffe2c3c771d1c7a78f1ffdff89fefe38c71ee1e3b8ef1dfbc78ffe1c7bff7f1c7c77d0f1dc77ff15e3c7ff71dfffbf8e3ffc5878ee3a38f4f1e238f8e17fdff8e7ffdc3c77ff1c7e78f11c7fff5feffc7071fe1e3bfff1c2bc788e31c7fff7fe39c7090f1dfffffede3c471f1c2ffbff1cfffb878effe38fcf1e3c778eeffdffffffffc3c70e21c4478f1e3bfffdfeffffc71161e387171ddbc78f1d1c45ff7ffffc7750f1c38bfffde3c78ef1ddffbffffffff878e1c43888f1fdc7f8feffc3ff1fe3ec3f88fc1f8678fee3ff8f9fe1ff8c7e1e1fc47e71fdbc7f71f1f87ff0ffc7c7f50fe23f3f1f5e3fb8ff1fdff87fe3fc7d87f11f83f0cf1fdf8b8ff7fc3c7efe23c3f8f1f1fba78fefc5f88dfe1e3f47eee1fc78ff1febc7f7e21fbbff0f1fbc7f90fe3c7ff11de3fbf171feff878fdfc4787f1e3e3f74f1fc3f78f1ffc3f8f7e3dc3f8fe31fbc78fe1fbf8f5fe1fc787ef61fc7f1f1e3bc7f0fd1fbdff0fe3dc78d0fe3f8ff1ede3f87ef1e3ff87f1efc7b87f1fc63f78f1fdc7f8feffc3ff1fe3ec3f88fc1f8678fee3ff8f9fe1ff8c7e1e1fc47e71fdbc7f71f1f87ff0ffc7c7f50fe23f3f1f5e3fb8ff1fdff87fe3fc7d87f11f83f0cf11fc0f81e7fdc3feffdfc3ff8fe1fc6788fe07ff7dfee1ff47f1e1ffc7f703cbc47f031fc7ff70ffbc0f10ffe3fbfefde23f81f03cffb87fdffbf87ff1fc3f8cf11fff381fffdc07fffc3c3fff031ff8788fff9ff0dfee03fc7fe61fff81f03fbc47ffc1ff9ff701ffc0fd0fffc0ffe1de23ffe703fffb80ffff8787ffe063ff0f11e3ff811ffdc3817fdcc3ffffd1ffe788f1ffff71fee1c087ffe1ffffef023bc478ff1fffff70e05c08d0fffff7fee5e23c7ff023ffb8702ffb987ffffa3ffcf11fc0f81e7fdc3feffdfc3ff8fe1fc6788fe07ff7dfee1ff47f1e1ffc7f703cbc47f031fc7ff70ffbc0f10ffe3fbfefde23f81f03cffb87fdffbf87ff1fc3f8cf1e3c778eeffdffffffffc3c70e21c4478f1e3bfffdfeffffc71161e387171ddbc78f1d1c45ff7ffffc7750f1c38bfffde3c78ef1ddffbffffffff878e1c43888f1e3ffb8efffdfc71ffe2c3c771d1c7a78f1ffdff89fefe38c71ee1e3b8ef1dfbc78ffe1c7bff7f1c7c77d0f1dc77ff15e3c7ff71dfffbf8e3ffc5878ee3a38f4f1e238f8e17fdff8e7ffdc3c77ff1c7e78f11c7fff5feffc7071fe1e3bfff1c2bc788e31c7fff7fe39c7090f1dfffffede3c471f1c2ffbff1cfffb878effe38fcf1e3c778eeffdffffffffc3c70e21c4478f1e3bfffdfeffffc71161e387171ddbc78f1d1c45ff7ffffc7750f1c38bfffde3c78ef1ddffbffffffff878e1c43888fffffffffffffffffffffc00000000007fffffffffdffffffc00060000007fffbffffff0001ffffffffffd0000003fffdfffffffffffffffffffff80000000000ffffffbfffffffc00ffe0c0007ff003e7fffffdff81fffe00400fe0003ffffffbfffffe003fffff003fffd0001fffff05ffffff7fffffff801ffc18000ffe007cfffe007ff07ffffff7fffc0007ff003e7fff003fffdffffff800fe0003ffffe0bfff801003fffffffdff810001ffffffdfffc00ffe0ffffffeffff8000ffe007cfffffffffffffffffffffc00000000007fffffffffdffffffc00060000007fffbffffff0001ffffffffffd0000003fffdfffffffffffffffffffff80000000000fffdffffffffe07f0fe1ec03f81e03c27ffeffff879ff03f840f0e01fc0f7fffbfff7ff03c3ff81fc3fffd00fe07bf0f5fffbffffffffc0fe1fc3d807f03c0784fffdf83fff7fe040ffe01c03ffff03fe7ffefc1f805ff0207c0ffe01fffffffebfff7e003ffff8103ffff900ffffff00dfffbf07ffeffc081ffc03807fffe07fcfffc07fff0ffe07ff7e1fc03ffe103fc7ffe03ff87dff03ff80ff601fff0ffe1bfff01f03fdff81ffdff8500fff87f0fdfff80fffe1ffc0ffefc3f807ffc207f8fffdffffffffe07f0fe1ec03f81e03c27ffeffff879ff03f840f0e01fc0f7fffbfff7ff03c3ff81fc3fffd00fe07bf0f5fffbffffffffc0fe1fc3d807f03c0784ff03f87f0f7fffbffffffc03f81e03c27f81fc3fffdfffdffc0f0e01fc0f7e1ebfc0fe103c3fffeffff87900fe07bfffdfe07f0fe1effff7ffffff807f03c0784ff03ffbf0fffff80fffe1c03ffe103fc7f81ffdff85fffc07c0ff601fff0fe1fbfc0ffe03fdfffe03ff87d00fff87ff0dfe07ff7e1fffff01fffc3807ffc207f8ff0207ff00ffffbf07ffec03ffff03fe7f8103ffff9fffdf800ffe01fffffe01bfc081f03fffffefc1f80500ffffffff5fe040ffe01ffff7e0fffd807fffe07fcff03f87f0f7fffbffffffc03f81e03c27f81fc3fffdfffdffc0f0e01fc0f7e1ebfc0fe103c3fffeffff87900fe07bfffdfe07f0fe1effff7ffffff807f03c0784fffffffffffffffffffffc00000000007fffffffffdffffffc00060000007fffbffffff0001ffffffffffd0000003fffdfffffffffffffffffffff80000000000ffffffbfffffffc00ffe0c0007ff003e7fffffdff81fffe00400fe0003ffffffbfffffe003fffff003fffd0001fffff05ffffff7fffffff801ffc18000ffe007cfffe007ff07ffffff7fffc0007ff003e7fff003fffdffffff800fe0003ffffe0bfff801003fffffffdff810001ffffffdfffc00ffe0ffffffeffff8000ffe007cfffffffffffffffffffffc00000000007fffffffffdffffffc00060000007fffbffffff0001ffffffffffd0000003fffdfffffffffffffffffffff80000000000

def halfSignal (hi : Bool) (z c : ℕ) :=
  cell 43 (halfTable hi) (3*z+c)

def halfValid (hi : Bool) (r : ℕ) := every (fun z =>
  every (fun c =>
    halfSignal hi (z+r) c == signal ((z+r)*(if hi then 256 else 1)) c) 3) 64

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma halfHigh : halfValid true 0 = true := by decide +kernel

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma halfLow0 : halfValid false 0 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma halfLow1 : halfValid false 64 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma halfLow2 : halfValid false 128 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma halfLow3 : halfValid false 192 = true := by decide +kernel

lemma halfSignal_ok {hi : Bool} {z c : ℕ}
    (hz : z < if hi then 64 else 256) (hc : c < 3) :
    halfSignal hi z c = signal (z*(if hi then 256 else 1)) c := by
  have piece {d : ℕ} (hp : halfValid hi d = true) (hs : d ≤ z) (hl : z < 64+d) :
      halfSignal hi z c = signal (z*(if hi then 256 else 1)) c := by
    have hv := every_sound (every_sound hp (show z-d < 64 by omega)) hc
    rwa [Nat.sub_add_cancel hs,beq_iff_eq] at hv
  cases hi
  · simp only [Bool.false_eq_true,ite_false] at hz
    by_cases h0 : z < 64
    · exact piece halfLow0 (by omega) (by omega)
    by_cases h1 : z < 128
    · exact piece halfLow1 (by omega) (by omega)
    by_cases h2 : z < 192
    · exact piece halfLow2 (by omega) (by omega)
    exact piece halfLow3 (by omega) (by omega)
  exact piece halfHigh (by omega) hz

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

lemma cell_splice (z : ℕ) (i : Fin 7) :
    cell 2 z i.val = cell 2 (z % 256) i.val + cell 2 (z/256*256) i.val := by
  simp only [cell,Nat.shiftRight_eq_div_pow,board,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  fin_cases i <;> norm_num <;> omega

lemma word7_splice (z : ℕ) :
    word7 z = word7 (z % 256) + word7 (z/256*256) := by
  funext i
  simp only [word7,readWord,Pi.add_apply]
  rw [cell_splice z i,Nat.cast_add]

lemma value_add (q : Query) (a b : Color) : q.value (a+b) = q.value a + q.value b := by
  cases q <;> simp only [Query.value,Pi.add_apply] <;> ring

lemma mmInc (a b c : K) :
    (realPart (a+b+c) : Bit) =
      (realPart (a+1) : Bit) * (realPart (b+(c+1)) : Bit) +
      (realPart (a+2) : Bit) * (realPart (b+(c+2)) : Bit) := by
  revert a b c
  decide

def simpleSignal (z c : ℕ) :=
  let lo := z % 256
  let hi := z/256
  (halfSignal false lo 1 &&& halfSignal true hi ((c+1) % 3)) ^^^
    (halfSignal false lo 2 &&& halfSignal true hi ((c+2) % 3))

lemma simpleSignal_ok {z : ℕ} (hz : z < 2^14) (c : ℕ) :
    simpleSignal z c = signal z c := by
  have hl : z % 256 < if false then 64 else 256 := Nat.mod_lt _ (by decide)
  have hh : z/256 < if true then 64 else 256 := by norm_num at hz ⊢; omega
  rw [simpleSignal,halfSignal_ok hl (by decide),halfSignal_ok hh (Nat.mod_lt _ (by decide)),
    halfSignal_ok hl (by decide),halfSignal_ok hh (Nat.mod_lt _ (by decide))]
  simp only [Bool.false_eq_true,ite_false,ite_true,mul_one]
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [← atBit_iff,← atBit_iff,atBit_xor,atBit_and,atBit_and]
  simp only [signal_val]
  by_cases hk : k < 43
  · simp only [hk,ite_true,cost,word7_splice z,value_add,ZMod.natCast_mod,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [← mmInc]
  simp [hk]

def thinMask (n j z : ℕ) :=
  simpleSignal z 0 * slices n j 0 ^^^ simpleSignal z 1 * slices n j 1 ^^^
    simpleSignal z 2 * slices n j 2

def slimPack (n : ℕ) (r : ℕ → ℕ) :=
  parity (fun j => forced (columnCode r j) (thinMask n j)) n

lemma thinMask_eq (n j : ℕ) (r : ℕ → ℕ) :
    thinMask n j (columnCode r j) = sectorMask n j (columnCode r j) := by
  have hz : columnCode r j < 2^14 :=
    assemble_lt (w := 2) (h := 7)
      (fun i _ => (Nat.mod_lt _ (show 0 < 3 by decide)).trans (by decide))
  simp only [thinMask,sectorMask,simpleSignal_ok hz]

lemma slimPack_eq (n : ℕ) (r : ℕ → ℕ) : slimPack n r = queryPack n r := by
  simp only [slimPack,queryPack,forced_eq,thinMask_eq]

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

def slimScan (m n X tape pivots : ℕ) (q : ℕ → ℕ) (finish : ℕ → Bool) :=
  forced (slimPack n q) fun Y =>
    traverseSet longChoice (fun v =>
      let j := v / 64
      let hits := X ^^^ copied m (cell 64 Y j)
      traverseSet longChoice (fun u => finish (u/64 + 3^m*j))
        (3^m) (atZero m hits))
      (3^n) (atZero n (flatten n Y tape pivots))

def slimWalk (m n s t tape pivots : ℕ) (r : ℕ → ℕ) (finish : (ℕ → ℕ) → ℕ → Bool) :=
  forced (slimPack m r) fun X =>
    flatten m X tape pivots == 0 &&
      fixedWalk m n s t r (fun q => slimScan m n X tape pivots q (finish q))
        6 (board n) (startTies n t) (fun _ => 0)


lemma slimScan_eq (m n X tape pivots : ℕ) (q : ℕ → ℕ) (finish : ℕ → Bool) :
    slimScan m n X tape pivots q finish = crossScan m n X tape pivots q finish := by
  rw [slimScan,crossScan,slimPack_eq]

lemma slimWalk_eq (m n s t tape pivots : ℕ) (r : ℕ → ℕ) (finish : (ℕ → ℕ) → ℕ → Bool) :
    slimWalk m n s t tape pivots r finish = crossWalk m n s t tape pivots r finish := by
  simp only [slimWalk,crossWalk,slimPack_eq,slimScan_eq]

end ElevenGeom.Recovery.Seven
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n a b g : ℕ}

def shuffle (m p : ℕ) (i : Fin m) : Fin m :=
  ⟨cell 3 p i.val % m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def fullCols (m p : ℕ) :=
  collect (fun i => 1 <<< (cell 3 p i % m)) m == board m

lemma fullCols_bijective {m p : ℕ} (h : fullCols m p = true) :
    Function.Bijective (shuffle m p) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_,rfl⟩
  intro i
  have hx := board_read i.isLt
  rw [fullCols,beq_iff_eq] at h
  rw [← h,collect_read] at hx
  obtain ⟨k,hk,he⟩ := hx
  exact ⟨⟨k,hk⟩,Fin.ext (by simpa [shuffle,Nat.shiftLeft_eq,Nat.testBit_two_pow] using he)⟩

def dest (w : ℕ) := w >>> 9
def sigA (w : ℕ) := w % 64
def sigB (w : ℕ) := (w >>> 6) % 8

def reached (m n w : ℕ) :=
  activeProblem (decode m (dest w)) n (sigA w) (sigB w)

def phys (m g i j : ℕ) : K := (((g >>> (2*(i*m+j))) % 4 : ℕ) : K)

def shapeCheck (m g c transform : ℕ) :=
  let rp := transform >>> 1
  let cp := transform >>> 22
  ready rp && fullCols m cp &&
    every (fun i => every (fun j =>
      let x := phys m g (cell 3 rp i % 7) (cell 3 cp j % m)
      decide ((if transform.testBit 0 then -x else x) = phys m c i j)) m) 7

def numeralCheck (m a b c transform : ℕ) :=
  decide (sigA c < 2^m) && (sigB c == b) &&
    every (fun j => (sigA c).testBit j == a.testBit (cell 3 (transform >>> 22) j % m)) m

def directed (m g a b c transform : ℕ) :=
  forced (dest c) (fun d => shapeCheck m g d transform) && numeralCheck m a b c transform

lemma directed_sound {c transform : ℕ} (h : activeProblem (decode m g) n a b)
    (hd : directed m g a b c transform = true) : reached m n c := by
  simp only [directed,forced_eq,shapeCheck,numeralCheck,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at hd
  obtain ⟨⟨⟨hr,hp⟩,hw⟩,⟨hc,hb⟩,he⟩ := hd
  let r := Equiv.ofBijective _ (ready_sound hr)
  let p := Equiv.ofBijective _ (fullCols_bijective hp)
  have hs (j : Fin m) : (sigA c).testBit j.val = a.testBit (p j).val :=
    beq_iff_eq.mp (every_sound he j.isLt)
  let z := fun j => decode m g (p j) ∘ r
  have hv : activeProblem z n (sigA c) b := h.route r p hc hs
  have hx (i : Index) (j : Fin m) :
      (if transform.testBit 0 then -z j i else z j i) = decode m (dest c) j i :=
    of_decide_eq_true (every_sound (every_sound hw i.isLt) j.isLt)
  rw [reached,hb]
  by_cases hsg : transform.testBit 0
  · have hh : -z = decode m (dest c) := by
      funext j i
      simpa only [Pi.neg_apply,hsg,ite_true] using hx i j
    rw [← hh]
    exact hv.mirror
  have hh : z = decode m (dest c) := by
    funext j i
    simpa only [hsg,Bool.false_eq_true,ite_false] using hx i j
  rwa [← hh]

structure Register where
  count : ℕ
  cells : ℕ

def Register.item (z : Register) (j : ℕ) := cell 93 z.cells j

def Register.clear (z : Register) (m n : ℕ) := ∀ i < z.count, ¬ reached m n (z.item i)

def hook (m n g a b : ℕ) (z : Register) (maps step : ℕ) :=
  let j := step >>> 13
  let move := cell 40 maps ((step >>> 1) % 4096)
  let x := if step.testBit 0 then flipBits m a else a
  let y := if step.testBit 0 then n-b else b
  decide (j < z.count) &&
    forced (z.item j) fun c => forced move (fun u => directed m g x y c u)

lemma hook_sound {z : Register} {maps step : ℕ}
    (hc : z.clear m n) (hh : hook m n g a b z maps step = true)
    (h : activeProblem (decode m g) n a b) : False := by
  simp only [hook,Bool.and_eq_true,forced_eq,decide_eq_true_eq] at hh
  apply hc _ hh.1
  by_cases he : step.testBit 0
  · simp only [he,ite_true] at hh
    exact directed_sound h.neg hh.2
  simp only [he,ite_false] at hh
  exact directed_sound h hh.2

def indexBy (m n g : ℕ) (z : Register) (maps steps : ℕ) :=
  every (fun a => every (fun b =>
    ((m+n) % 3 != (2*(pop m a+b)) % 3) ||
    forced (cell 25 steps (a*(n+1)+b)) (hook m n g a b z maps)) (n+1)) (2^m)

lemma indexBy_sound {z : Register} {maps steps : ℕ}
    (hc : z.clear m n) (hi : indexBy m n g z maps steps = true) :
    ¬ pending (decode m g) n := by
  rintro ⟨y,s,t,u,v,he,hf⟩
  have hv : activeProblem (decode m g) n (sgCode s) (negative t) := ⟨_,_,_,_,_,he,hf,rfl,rfl⟩
  have hs := every_sound (every_sound hi (sgCode_lt s)) (Nat.lt_succ_of_le (negative_le t))
  simp only [hv.congruent,bne_self_eq_false,Bool.false_or,forced_eq] at hs
  exact hook_sound hc hs hv

def indexAll (m n : ℕ) (z : Register) (maps : ℕ) : List ℕ → ℕ → Bool
  | [],_ => true
  | g :: gs, data =>
      let w := 25 * (2^m * (n+1))
      forced (data &&& board w) (indexBy m n g z maps) &&
        forced (data >>> w) (indexAll m n z maps gs)

lemma indexAll_sound {z : Register} {maps data : ℕ} {codes : List ℕ}
    (hc : z.clear m n) (hi : indexAll m n z maps codes data = true) :
    ∀ g ∈ codes, ¬ pending (decode m g) n := by
  induction codes generalizing data with
  | nil => simp
  | cons c cs ih =>
    rw [indexAll,forced_eq,forced_eq,Bool.and_eq_true] at hi
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact indexBy_sound hc hi.1
    exact ih hi.2 _ hw

end ElevenGeom.Recovery.Seven
end
