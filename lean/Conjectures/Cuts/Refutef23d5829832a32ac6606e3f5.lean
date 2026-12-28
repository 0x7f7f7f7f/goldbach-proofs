import Conjectures.TriangleLogSaving.Rg02

/- SPDX-License-Identifier: Apache-2.0
  Uses JR11, JG11 and RG02 in the verified library.
  References include JG11 projected_slice and RGTwo stripeIndicator. -/

/- SPDX-License-Identifier: Apache-2.0
   Linear inversion for the JG11 tag and RG02 label, based on the
   dual formula of JG11.Decoder and RGTwo.stripeIndicator. -/
noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace RQ

def weights : List (ℕ × ℕ) :=
  [(166,0x1a95922c47460d718964eabab011ca1d4945c9476bb),
   (168,0x34e2b06a76907f0a8256f4cecd5542ecb8ca147358a),
   (164,0x1f578d8045a311421d8f623ce419a3c0fecc858f57c),
   (165,0x346b2efc6b75866e82f0ff8b11dec4fb4c1fe0fa30),
   (169,0x10),
   (170,0x30),
   (163,0x1fff5f58944f6fc1dccd4557e1becefc2597d196e4),
   (158,0x3a2d627ff3d52f77de43822d943ef7b81f2db159197),
   (162,0xcf6a9e327c0d4bb163fb69976744ad7021f6c171fb),
   (161,0x233802efcd1bee0462bfcca89468bf673564108e6b0),
   (160,0x1f9211c2c9f1e79865d6f05dbad18f05db20d7efef4),
   (159,0x1721760c71e139e9f00cedc27146a90f32d7738a85f),
   (156,0x13f06ffdb1ac83635ae443e970a8d48ea6d3d47c13d),
   (155,0x2c191f84f90d456e38d1567779324bbe1fdcfd0e5e0),
   (154,0x308868c4910766f05a401b879c46975a1ee41134c5f),
   (148,0x3949cdbf07340d20dd30db60923d7944b08aa2fb8fa),
   (157,0x80cf2fda3107eb765b84fc296c139fcf6f218a6420),
   (151,0x36adca5ee6bdba8ceb03c6f7438c756f248f6abd3d),
   (152,0x3217a774c0b631df570b9ea4654cb0923245f0d6fd2),
   (150,0x976ad15e402807c13f43fd0c2b6476b23653d17b43),
   (147,0x139417eeabb8c313f644a3381fa181d23e269b7d3c8),
   (153,0x397e487fdd7476a98f55dcd894e33c5bb9ba6a1c3a9),
   (149,0x5fcef8f99602c5562064095f6f9d5d0aaa317a28fb),
   (142,0x2a4fd657b0b3c4de04a91ae7a6b8075898e6e6bc14f),
   (146,0x2fb319d6e68ccddb23ef5c71adef477471d6c751628),
   (145,0x22dd7f38ca4bef7d237e5391e02db4c9879b080d16f),
   (141,0x35086153b583efb42d0ef832ccfa33561d07a974ea1),
   (144,0x53d0f0b86eb732c239f254aef65260e3d93e5a9e88),
   (136,0x1f7c70627a09b8f0bdae94ac9e69060f6c22f7f4c64),
   (143,0x380063ab1d79d591a442147712afb9166d047166b32),
   (137,0x1db49b267170aaf3383868d9c10c93d2986e9efdc4f),
   (138,0xf77ef793ab8c237885e664880ff91cf7dc56cb1829),
   (139,0x19318f5a0419e2d64f775bda397e7e9c501f8a67b93),
   (140,0x29e83deeda061208e680c286eeef4a106757f182726),
   (133,0xfdcdeb77ed42e5a919184d916caf10019bf800b5d3),
   (134,0x3dabbadd415cf28452660446190d5e092001a36eacd),
   (135,0x2665e32bb1f2bb540ec848219f54d247cfbf66a8337),
   (131,0xea35f76319e0cb5b7db1f44e2277edd90e8729c95a),
   (129,0x34e8fcf57e2d3e03795d75f8486083dc066a28ba526),
   (128,0x3d64cdc91dfd01e992130d26cd7f8c900289eb73ca1),
   (127,0xfa7cb384d564c5122105247bf55dcbaeb2c9292438),
   (132,0x148beb5f6c2eb3ad310c59294ebb903bd03d11fac8f),
   (124,0x183c35888fc8ac4ed751e4b30efef711083a56050f4),
   (130,0x3fef414fdb170b866717c2e7b4c217c9e91fbb6a1e3),
   (126,0x116cc6bf867896320a005dfe35833a46b38dc5a8305),
   (119,0x26fc600290c48dfcd199b3b772e46d9e5c633501b75),
   (123,0xda74a1461e3fd58c7a697ec7396022bb1b65cce02b),
   (120,0x1006d13f92c0957e85f5267b3875519b8a317ff0e76),
   (116,0x2740ad28c575feef438f0354d14cba1165f83132bcf),
   (118,0x3cc8be2e66c9fe30737c3e131a11aaf29fe83580be6),
   (125,0x20c1b0f6a10e1ab264e94009492791053be877d4736),
   (122,0x30bcd351b51c3ae911ca4d42b452731a2e5dc6e1cd9),
   (121,0x13c3ac66834e7b49dbb62c416c33636ce9dd32422),
   (111,0x3552a269a0b6477e61b7a9820fb8d45fb924960d00),
   (117,0x20163361ce61d574e6bcc7ad1cb80b8b345566ce0a3),
   (115,0x299b17784259050e28389f860f6e8aa9f078c82a821),
   (114,0x38438ccd920572fb1905f2c6db24b61decbfdf15b8a),
   (112,0x26d6028c7154f24feeae1bfa667392fcb336c088cf),
   (113,0x26879dadc10ac0fb0390abc7b99625872857314dcf5),
   (110,0xd8929fe8467496ffd68ce179d4ddd7e688d4855aca),
   (108,0x3dec144c146ca31566ba2b45c2699d9201e72d998bb),
   (107,0x145d2b93f94d355b7bb3cb4822cf3a1727e9d358083),
   (109,0x234e02a5c5bd132bdac782ce58d9e88c93392a3187d),
   (106,0x294c3811e8fdc691dd4de277dba0835d87d440f5920),
   (104,0xf7ad48df348e663f2be6dbffff6082d1691b900822),
   (103,0x287b62cf2d59d4bdc129cb5c7f1b1f39c7e7a825a6),
   (102,0x2895090f26fa5b933fa9a989d79e463847163e62d63),
   (105,0x1b49710f173675b3b9637bceba615f6fa74a715c0b4),
   (100,0x2c632da4c178c9ec3535e6b1d14c2a13f9b74f332d5),
   (99,0xbd5195cee458e325bc4cf414375e3593b978695ee),
   (101,0x3b1dca4f896bf8f25ea889281276d953e89bb3bc2ca),
   (98,0x34134adc162b80bc33dc65eaab92d909748644f93b9),
   (97,0x15b3f83f0a6157a2b4d2319dc617a7371107c12b27b),
   (94,0x3547d778524104b61b23e3dc1677c05eb4b215e6b89),
   (96,0x2f14cb2c16b54f0b036f75ece3948c1241bae6d56cb),
   (95,0x1ff0993bc7c638ab608a39f18a62ce11bf306015fb8),
   (93,0x244d8502da1b064131fa38234c976606e0355992093),
   (91,0x21159162a42aa0cd0188e3b5de470dcb54e38a3e88a),
   (90,0x3ad3e90fd9436eb1aae0cc2d6fed45c4e9195de82e6),
   (89,0x1d4453265848ab643329f7a5c2b737d46804e67f90c),
   (87,0x63c53dab9d02bb8a9c55def4b991166586893357d5),
   (92,0x5a1b29b7d28a26b61bb7815484193f8aa6637d23b3),
   (88,0x17717298707eceb6755d8ab31a692432b21af7e39f8),
   (85,0x15c51e3357c3531e0cd111fe618b9d7f72f1a0210bc),
   (86,0x46f1ab2338b10efa3b6679a09f976992d7b5d3c760),
   (83,0x2e1351e4d1e1f9270992863b932728efe2484b1677f),
   (84,0x4a2d60864bc61a207ea5d6bfa63bf9df2dc93a962),
   (78,0x1404c7b9317e839a5a58a8eeca9aa1ab176835866b),
   (82,0x104cd37b6f89115ce8f871f7e45a20f48a8d4c98808),
   (79,0x380588a8bbe8e880366e12e68fac011d258e19841b),
   (81,0x356e09d09188564f18d530d44ad3d067a3731cf5b86),
   (80,0x4bb29de2e5a3455d69c10aaf7d5b3b065d40dc2d9c),
   (77,0xbe13061196b8af9e52a7e077d13c5b4952ed12884a),
   (75,0x145ba1c19bfdb06963f2206743329963db98f79eb30),
   (76,0x26142a05cd488cae9e22cc0d00e17deecc399777111),
   (71,0x513ed2c634d4ad7e2bbb4c008300f05676a847ea3b),
   (73,0x260948023b2fb7125a50ff0521f823a8ecee747c464),
   (70,0x26a69349bdc7a2f04ca1a41c6594b9b9b528dd6178b),
   (74,0x19a4c35934e058ecec9dbf344557a275b0aea770dcf),
   (72,0x374360c557ffadaecedccc4951cce5186279d878a24),
   (69,0x281cb2a73d21bdd33dc2c3ea34d72689909d79c21ef),
   (68,0x4ac8f870a8c7e2acc8ecc83e0b7df859e073d8daae),
   (66,0x29880ac6fef252fec9b531f1409c1e4ee2fcec8095a),
   (65,0x10441d7197fe514e336e23c93e0da5876cf4d326ed),
   (67,0x17acdb5419ad32135f2fb02002451d89577c6378e14),
   (64,0x32ae2495fba48476733e4c962706d9fe5448a1247a6),
   (63,0x1d444c942874c2f2a891fa0f386e5943a8a2393f83e),
   (60,0xe173a0832c49d54be3d0d051c8c5dfb4c4913a4663),
   (59,0x23c92a9cab552e03c69bb219c1d5b640b0389f07f1e),
   (62,0xc9adcd53a478ad7705437736df3831c11ad15c6fb6),
   (58,0x2d68061036b959e331f0c4e18985e2c9f0ba4d0f3ed),
   (61,0x32779db29bcb1b0ea8ba55fcafe39a502b82ecd0e7b),
   (56,0x35583093b758e898d36f453bc45d41ad1e42cd949b9),
   (51,0x1b70dc05dfb1798fd941c61b88d7a8a449b333491f9),
   (57,0x2c4916c46e51f0a97d14ad323341037aadf72524df8),
   (55,0x1ebaae59101f62f0a2e4fd97f67b909196ad3af4062),
   (49,0x372a0eb4abe623a517e0a4483c1b74a7da6ea6e3394),
   (53,0x1bae2de50135c20a4d06ac762ca881c792162db3fc4),
   (50,0x21dca33b4c26dd3588affdf0803f816a2bf3720af72),
   (52,0x1dcc2c68fcec81e2fbfcc3b00802cc1e8d0f4a441cf),
   (48,0x38aca8ef7f6f7c80f5ca34dd63fb6366b1543a27da0),
   (54,0x3279f9f8f2c08cc2da0cf289121e96599da7de300cc),
   (43,0x18fa0ad65a99324cf43b389c233a5ada7d935f1d951),
   (47,0x36341820bf7f129d8de9093e995b7096ba14569caf3),
   (45,0x215595cbb73e71f2ed1d2465446ec976b59693d597e),
   (42,0xae1b1866e942bdc31c65a34747be4801f0ec96a85e),
   (41,0xd8034618e10b03ce0a8f5b8aa3ed6116ac673e02d7),
   (46,0x368646a6d8a43532c58b3f7d3f6688607362fd1cc9c),
   (44,0x1ba118a0c22d2b0f5fc9c8b28af7cc71e932b587981),
   (40,0x3fbc4e0d9f22efce3c01111c85704d0e82e31f37a10),
   (38,0x30fcaa6de7e9684d4be5b124f0727f7e13516aa1c21),
   (39,0x3e88862eeb74ede1418fc24b2193c56906f2048bc01),
   (37,0x106ebce22f31ccede7881463c7d0090ce2de5154070),
   (35,0xc4523a3e1ed03c20f37aa580e1b95fc23b06f0580d),
   (36,0x8ee5f81d00dc36f2bd300f71ac8e6418afa3cd7a4a),
   (33,0xd09470be61faab46b2a78ad137f092095ca8157a87),
   (34,0x22f5094fe19a444b7741df41927963c2bef38ade545),
   (32,0x6efbbad2a1b70cc7ef6cd4ccfdd27c347391ba38b8),
   (30,0x35554de674e89b1fe3435bb5888c5e5e521a2d04119),
   (25,0xb1452eac4da7cd0d9d560f5ecee0f601db713312f0),
   (31,0x2d63928ca548a7ecf121d993a36486e69e02fc6df01),
   (29,0x3cc328f0d582a47713ff0ff1c121886254174748872),
   (28,0x22552d8d2a9b0e4f0f814b1c21e24ea56d8912daa8b),
   (27,0x370d079f8c9d1e761187b19402c6817aba5c5136a14),
   (24,0xd3903d5e68d2e789b8735e4fd8a1797cd0d0fe6785),
   (20,0x1197fde15337c1d0f1f2aff2f0e0a7a94f16ae2da90),
   (26,0x2c14ec97812496ccc53eb5fc9bc991b685175bdc8a6),
   (21,0x30f65ca716f6260f008a83f57c10a70127445fd0a2),
   (18,0x3d1194763edd29bc61feefaaa7e8e6f33a318f257fa),
   (23,0x28d53fb4da0633b58a2a27031ac08ef35c0af793c2b),
   (17,0x2579c1e32df7781517f326a2ff697bee9a490c1f6c1),
   (19,0x150e1f740fab495fba39e8e448558b15d0375433ad8),
   (16,0x1229a3034e49295198ab3ca96e618d0603f7ab3f351),
   (22,0x3dd5e174f1e55dc0402b0f5ead7569c9df074e8348e),
   (11,0xddc9f10cc8de47aea934375470dae10e04664b692b),
   (15,0x105117d526c5b644b31e0bb173af9169ed6b93076b),
   (12,0x3a39d4ab3d7492c9a8ff2f558ef5d402ef34596379b),
   (14,0x367b4cea4e98dd25dbe3d951f475aaf5361d122227f),
   (13,0x3b08c1fca7370b5b70f413f44f22a7af36e537cbe08),
   (9,0x3992ebca5ed3c45d159f9e66ee5cc2119f0b783e498),
   (10,0x18f249c7702c31c60c7add807bdb7d1c267c92ac9e8),
   (8,0x382a2d3ff4dc0bcb2d01b4a5b85aac3b18bdba43cc3),
   (7,0x1f08970dd356b14477d3f7b790f6318ff9ac254e598),
   (4,0xe358d26f564d5334b6c02abb22508d58dd27afdcdc),
   (6,0xb184a4ffb6aeb043cd606bcb47e6c5a8f4996305a5),
   (5,0x380e0d7edb096191dfd90ce9b43bb88233b6c7474dc),
   (2,0x2bf777ea8727afeaf7e7bdf72be6da5c6ff975ecd74),
   (0,0xa357ce76eaa02504135a33340c47970260a2c54cf6),
   (3,0x3f9b2bf9c0f255c1d79c339fb4cc3a47c0e28c37292),
   (1,0x25236aab594b99587c837922c663f4aaf432d506d34)]

def feature (x k : ℕ) : Bool :=
  if k < 169 then (tag x).testBit k else (RGTwo.code x).testBit (k-169)

def scatter (x : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun a z => (if feature x a.1 then a.2 else 0) ^^^ z) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
lemma basis : ∀ x ∈ D, scatter x weights = if x = 170 then 2^170-1 else unit x := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma zero167 : ∀ x ∈ D, (tag x).testBit 167 = false := by decide +kernel

lemma kern : ker.testBit 167 = true := by decide +kernel

def cells (i : ℕ) := (List.range 171).filter fun x => (incident x).testBit i

lemma cells_set (i : ℕ) : (cells i).toFinset = row i := by
  ext x
  rw [List.mem_toFinset,cells,List.mem_filter,List.mem_range]
  exact ⟨fun h => (incident_iff (mem_range.mpr h.1) i).mp h.2,
    fun h => ⟨mem_range.mp (mem_filter.mp h).1,(incident_iff (mem_filter.mp h).1 i).mpr h⟩⟩

lemma cells_nd (i : ℕ) : (cells i).Nodup := List.nodup_range.filter _

def codeList (σ : ℕ → ℕ) (l : List ℕ) := l.foldr (fun x a => tag (σ x) ^^^ a) 0
def raw (σ : ℕ → ℕ) (i : ℕ) := codeList σ (cells i)
def price (σ : ℕ → ℕ) (i : ℕ) :=
  min (decode (raw σ i)).card (decode (raw σ i ^^^ ker)).card

lemma digits (σ : ℕ → ℕ) (i : ℕ) (l : List ℕ) (h : l.Nodup) :
    dig (codeList σ l) i = ∑ x ∈ l.toFinset, dig (tag (σ x)) i := by
  induction l with
  | nil => simp [codeList,digit_zero]
  | cons x l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    change dig (tag (σ x) ^^^ codeList σ l) i = _
    rw [digit_xor, ih hl]

lemma raw_digits (σ : ℕ → ℕ) (i k : ℕ) :
    dig (raw σ i) k = ∑ x ∈ row i, dig (tag (σ x)) k := by
  rw [raw,digits σ k _ (cells_nd i),cells_set]

end RQ
end

noncomputable section
open Finset PhaseRows JR11Code
open JG11 (K dig digit_xor digit_zero digit_unit)
open scoped Classical
namespace RQ

variable {A B : Finset ℕ}

def stat (A : Finset ℕ) (i : ℕ) := ∑ x ∈ A, if feature x i then (1 : K) else 0

lemma scatter_eval (A : Finset ℕ) (a : ℕ × ℕ) (l : List (ℕ × ℕ)) (j : ℕ) :
    (∑ x ∈ A, dig (scatter x (a :: l)) j) =
      stat A a.1 * dig a.2 j + ∑ x ∈ A, dig (scatter x l) j := by
  rw [stat,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change dig ((if feature x a.1 then a.2 else 0) ^^^ scatter x l) j = _
  rw [digit_xor]
  split <;> simp [digit_zero]

lemma equal_scatter (ab : ∀ i, stat A i = stat B i) (l : List (ℕ × ℕ)) (j : ℕ) :
    (∑ x ∈ A, dig (scatter x l) j) = ∑ x ∈ B, dig (scatter x l) j := by
  induction l with
  | nil => simp [scatter,digit_zero]
  | cons a l ih => rw [scatter_eval,scatter_eval,ab,ih]

def occ (A : Finset ℕ) (j : ℕ) : K := if j ∈ A then 1 else 0

lemma at_digit (j : ℕ) (hj : j < 170) (sa : A ⊆ D) :
    (∑ x ∈ A, dig (scatter x weights) j) = occ A j + occ A 170 := by
  have total (y : ℕ) : (∑ x ∈ A, if x = y then (1:K) else 0) = occ A y := by
    rw [sum_ite_eq',occ]
  rw [← total,← total,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  rw [basis x (sa hx)]
  by_cases e : x = 170
  · subst x
    have nj : 170 ≠ j := by omega
    rw [ite_eq_left rfl,dig,Nat.testBit_two_pow_sub_one]
    simp [hj,nj]
  · simp [e,digit_unit]

lemma occEq {j : ℕ} : occ A j = occ B j ↔ (j ∈ A ↔ j ∈ B) := by
  by_cases a : j ∈ A <;> by_cases b : j ∈ B <;> simp [occ,a,b]

lemma determines (sa : A ⊆ D) (sb : B ⊆ D) (ab : ∀ i, stat A i = stat B i) :
    A = B ∨ A = D \ B := by
  have digit (j : ℕ) (hj : j < 170) : occ A j + occ A 170 = occ B j + occ B 170 := by
    rw [← at_digit j hj sa,← at_digit j hj sb,equal_scatter ab]
  by_cases t : occ A 170 = occ B 170
  · left
    ext j
    by_cases dj : j ∈ D
    · have h : j < 171 := mem_range.mp dj
      apply occEq.mp
      by_cases e : j = 170
      · rwa [e]
      have u := digit j (by omega)
      rw [t] at u
      exact add_right_cancel u
    · exact iff_of_false (fun m => dj (sa m)) (fun m => dj (sb m))
  right
  ext j
  rw [mem_sdiff]
  by_cases dj : j ∈ D
  · rw [and_iff_right dj]
    have h : j < 171 := mem_range.mp dj
    by_cases e : j = 170
    · subst j
      by_cases aa : 170 ∈ A <;> by_cases bb : 170 ∈ B <;> simp [occ,aa,bb] at t ⊢
    have bad : occ A j ≠ occ B j := by
      intro v
      have u := digit j (by omega)
      rw [v] at u
      exact t (add_left_cancel u)
    rw [ne_eq,occEq] at bad
    tauto
  · exact iff_of_false (fun m => dj (sa m)) (fun m => dj m.1)

lemma images (sa : A ⊆ D) (sb : B ⊆ D) (ab : ∀ i, stat A i = stat B i) :
    A.image q = B.image q ∨ A.image q = rowset \ B.image q := by
  rcases determines sa sb ab with h|h
  · left; rw [h]
  · right
    rw [h,← imageQ]
    ext y
    constructor
    · intro a
      obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      obtain ⟨xd,nb⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ xd,?_⟩
      intro b
      obtain ⟨z,hz,v⟩ := mem_image.mp b
      exact nb (distinct (sb hz) xd v ▸ hz)
    · intro a
      obtain ⟨m,n⟩ := mem_sdiff.mp a
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,fun u => n (mem_image_of_mem _ u)⟩)

end RQ
end

noncomputable section
namespace RQ
open Finset PhaseRows JR11Code
open JG11 (row)

def codeRow (i : ℕ) := ∑ x ∈ (cells i).toFinset, (2:ℕ)^x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
lemma rowCert : ((range 175).image codeRow).card = (range 175).card ∧
    ∀ i ∈ range 175, (cells i).length ≤ 60 := by decide +kernel

lemma tiny (i : ℕ) (hi : i ∈ range 175) : (row i).card ≤ 60 := by
  rw [← cells_set,List.toFinset_card_of_nodup (cells_nd i)]
  exact rowCert.2 i hi

lemma rowInj : Set.InjOn row (↑(range 175) : Set ℕ) := by
  intro i hi j hj e
  apply injOn_of_card_image_eq rowCert.1 hi hj
  rw [codeRow,codeRow,cells_set,cells_set,e]

def fits (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) :=
  cut V = (row i).image f ∨ cut V = rowset \ (row i).image f

def valid (f : ℕ → ℕ) (m : ℕ → Finset ℕ) :=
  (D.image f = rowset ∧ Set.InjOn f (↑D : Set ℕ)) ∧
  (∀ i ∈ range 175, m i ∈ (range 169).powerset ∧ fits f i (m i)) ∧
  ((range 175).image m).card = 175

def short (f : ℕ → ℕ) (J : Finset ℕ) :=
  ∃ m, valid f m ∧ ∀ i ∈ J, (m i).card ≤ 73

lemma different {f : ℕ → ℕ} {m : ℕ → Finset ℕ} (eq : D.image f = rowset)
    (inj : Set.InjOn f (↑D : Set ℕ)) (ok : ∀ i ∈ range 175, fits f i (m i)) :
    ((range 175).image m).card = 175 := by
  refine (card_image_of_injOn ?_).trans (card_range _)
  intro i hi j hj e
  have out : ¬ D ⊆ row i ∪ row j := by
    intro h
    have h' := (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add (tiny i hi) (tiny j hj)))
    rw [D,card_range] at h'
    omega
  obtain ⟨x,hx,n⟩ := not_subset.mp out
  rw [mem_union,not_or] at n
  have atX (k y : ℕ) (hy : y ∈ D) : f y ∈ (row k).image f ↔ y ∈ row k := by
    refine ⟨?_,mem_image_of_mem _⟩
    intro h
    obtain ⟨z,hz,ze⟩ := mem_image.mp h
    exact inj (mem_filter.mp hz).1 hy ze ▸ hz
  have inQ (y : ℕ) (hy : y ∈ D) : f y ∈ rowset := eq ▸ mem_image_of_mem _ hy
  have a := ok i hi
  rw [e] at a
  have membership (y : ℕ) (hy : y ∈ D) : y ∈ row i ↔ y ∈ row j := by
    rcases a with a|a <;> rcases ok j hj with b|b <;> rw [b] at a
    · rw [← atX i _ hy, ← atX j _ hy,a]
    · have hm : f x ∈ rowset \ (row j).image f := mem_sdiff.mpr
        ⟨inQ x hx, fun u => n.2 ((atX _ _ hx).mp u)⟩
      rw [a] at hm
      exact False.elim (n.1 ((atX _ _ hx).mp hm))
    · have hm : f x ∈ rowset \ (row i).image f := mem_sdiff.mpr
        ⟨inQ x hx, fun u => n.1 ((atX _ _ hx).mp u)⟩
      rw [← a] at hm
      exact False.elim (n.2 ((atX _ _ hx).mp hm))
    · apply not_iff_not.mp
      have t : f y ∈ rowset \ (row j).image f ↔ f y ∈ rowset \ (row i).image f := by rw [a]
      simpa only [mem_sdiff,and_iff_right (inQ y hy),atX _ _ hy] using t.symm
  apply rowInj hi hj
  ext y
  by_cases hy : y ∈ D
  · exact membership _ hy
  exact iff_of_false (fun t => hy (mem_filter.mp t).1) (fun t => hy (mem_filter.mp t).1)

end RQ
end

noncomputable section
open Finset JR11Code
open PhaseRows (rowset)
open JG11 (K dig tag digit_xor digit_zero slice decode ker row slsub sleven dual projected_slice)
open scoped Classical
namespace RQ

variable {A B : Finset ℕ} {σ : ℕ → ℕ}

lemma tagSum (sa : A ⊆ D) (i : ℕ) :
    (∑ x ∈ A,dig (tag x) i) = ((slice i ∩ A.image q).card : K) := by
  have hh : slice i ∩ A.image q =
      (A.image q).filter (· ∈ slice i) := by ext x; simp [and_comm]
  rw [hh,← sum_boole,sum_image (show Set.InjOn q (↑A : Set ℕ) from distinct.mono sa)]
  exact sum_congr rfl fun x hx => (RGTwo.stripeIndicator (sa hx) i).symm

lemma stripe_eq {x : ℕ} (hx : x ∈ D) (j : ℕ) :
    (if q x ∈ RGTwo.stripe j then (1 : K) else 0) = dig (RGTwo.code x) j := by
  have he : q x ∈ RGTwo.stripe j ↔ (RGTwo.code x).testBit j = true := by
    constructor
    · intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      rwa [← distinct hz hx e]
    exact fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  simp only [he,dig]

lemma colourSum (sa : A ⊆ D) {u : Finset ℕ} (hu : u ⊆ range 169)
    (hc : cut u = A.image q ∨ cut u = rowset \ A.image q) (i : ℕ) :
    (∑ x ∈ A,dig (RGTwo.code x) i) = 0 := by
  have hh : RGTwo.stripe i ∩ A.image q =
      (A.image q).filter (· ∈ RGTwo.stripe i) := by ext x; simp [and_comm]
  have h := RGTwo.nullCut hu hc i
  rw [hh,← sum_boole,sum_image (show Set.InjOn q (↑A : Set ℕ) from distinct.mono sa)] at h
  exact (sum_congr rfl fun x hx => (stripe_eq (sa hx) i).symm).trans h

lemma moved (perm : D.image σ = D) {x : ℕ} (hx : x ∈ D) : σ x ∈ D :=
  by
  have h := mem_image_of_mem σ hx
  rw [perm] at h
  exact h

lemma perm_inj (perm : D.image σ = D) : Set.InjOn σ (↑D : Set ℕ) :=
  injOn_of_card_image_eq (congrArg Finset.card perm)

lemma clean (perm : D.image σ = D) (i : ℕ) : (raw σ i).testBit 167 = false := by
  have d : dig (raw σ i) 167 = 0 := by
    rw [raw_digits]
    apply sum_eq_zero
    intro x hx
    simp only [dig,zero167 _ (moved perm (mem_filter.mp hx).1),Bool.false_eq_true,↓reduceIte]
  cases h : (raw σ i).testBit 167
  · rfl
  · simp [dig,h] at d

lemma rebuild {a : ℕ} (z : a.testBit 167 = false) {u : Finset ℕ}
    (ch : u = decode a ∨ u = decode (a ^^^ ker)) {k : ℕ} (hk : k < 169) :
    (if k ∈ u then (1:K) else 0) + (if 167 ∈ u then dig ker k else 0) = dig a k := by
  rcases ch with rfl|rfl
  · simp [decode, hk,z,dig]
  · simp only [decode,mem_filter,mem_range,hk,true_and,Nat.testBit_xor,z,kern,dig]
    cases a.testBit k <;> cases ker.testBit k <;>
      decide

def balanced (τ : ℕ → ℕ) := ∀ i ∈ range 175, ∀ k : ℕ,
    (∑ x ∈ row i, dig (RGTwo.code (τ x)) k) = 0

lemma balanced_of (color : ∀ x ∈ D, RGTwo.code (σ x) = RGTwo.code x) : balanced σ := by
  intro i hi k
  have sr : row i ⊆ D := filter_subset _ _
  refine Eq.trans ?_ (colourSum sr (filter_subset _ _) (JG11.realizes i hi) k)
  apply sum_congr rfl
  intro x hx
  rw [color _ (sr hx)]

lemma realizes (perm : D.image σ = D) (color : balanced σ)
    (i : ℕ) (hi : i ∈ range 175) {u : Finset ℕ}
    (ch : u = decode (raw σ i) ∨ u = decode (raw σ i ^^^ ker)) :
    cut u = (row i).image (q ∘ σ) ∨ cut u = rowset \ (row i).image (q ∘ σ) := by
  have sm : u ⊆ range 169 := by rcases ch with rfl|rfl <;> exact filter_subset _ _
  let C := D.filter fun x => q x ∈ cut u
  have sc : C ⊆ D := filter_subset _ _
  have ec : cut u = C.image q := by
    ext y
    constructor
    · intro hy
      have hq : y ∈ D.image q := by rw [imageQ]; exact (mem_filter.mp hy).1
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      exact mem_image_of_mem q (mem_filter.mpr ⟨hx,hy⟩)
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
  have sr : row i ⊆ D := filter_subset _ _
  have st : (row i).image σ ⊆ D := by
    rw [← perm]
    exact image_mono σ sr
  have ii : Set.InjOn σ (↑(row i) : Set ℕ) := (perm_inj perm).mono sr
  rw [ec,←image_image]
  apply images sc st
  intro k
  by_cases hk : k < 169
  · simp only [stat,feature,ite_eq_left hk]
    change (∑ x ∈ C,dig (tag x) k) = ∑ x ∈ (row i).image σ,dig (tag x) k
    rw [tagSum sc,projected_slice ker slice slsub sleven dual sm (Or.inl ec) k,
      rebuild (clean perm i) ch hk,raw_digits,sum_image ii]
  · simp only [stat,feature,ite_eq_right hk]
    change (∑ x ∈ C,dig (RGTwo.code x) (k-169)) =
      ∑ x ∈ (row i).image σ,dig (RGTwo.code x) (k-169)
    rw [colourSum sc sm (Or.inl ec),sum_image ii]
    exact (color i hi (k-169)).symm

end RQ
end

noncomputable section
namespace RQ
open Finset PhaseRows JR11Code
open JG11 (row decode ker)

def dataRows : List (List ℕ) := [
  [3,8,14,26,58,59,69,73,88,100,168],
  [3,5,17,58,60,69,74,76,86,88,149,151],
  [6,15,29,30,34,36,38,65,67,107,138,146,148,153,155,158,164],
  [32,35,37,40,66,68,77,78,79,81,94,101,115,118,122,145,156,162,163],
  [2,16,19,21,23,28,31,48,52,70,102,114,119,121,136,160,165],
  [42,44,49,54,55,71,75,82,97,103,106,111,125,128,130,134,142,147,150],
  [43,62,72,90,95,98,108,110,112,113,133,139,140,152,157,166,169],
  [0,1,7,18,20,41,45,61,83,87,92,96,99,116,120,126,132,170],
  [10,13,22,24,27,33,47,50,51,64,84,85,93,105,124,127,129,131,135,141,143,144,154],
  [4,9,11,12,25,39,46,53,56,57,63,80,89,91,104,109,117,123,137,159,161,167],
  [25,26,27,28,41,43,47,65,78,119,141],
  [25,27,31,36,40,54,62,66,74,78,114,126,129],
  [1,2,12,13,15,38,39,44,50,59,63,71,73,77,89,90,102,106,134,136,138,140,144,147,168,170],
  [14,16,51,53,92,99,101,112,113,115,120,124,130,132,143,145,146,148,159,160,165,169],
  [0,8,24,52,56,75,97,98,100,104,105,127,131,142,152,153,158,161,163,164,166],
  [17,22,23,29,30,49,64,68,79,87,135,137,139,149,154,155,167],
  [4,7,18,19,32,33,34,35,48,76,81,83,84,93,103,109,110,111,117,118,121],
  [9,42,57,60,67,70,72,82,85,86,91,95,107,116,122,125,151,156],
  [5,6,10,11,20,21,37,45,46,55,61,80,94,96,108,123,128,133,150,157,162],
  [5,12,22,52,53,65,72,83,89,113,140,150,153,156,162],
  [13,21,26,28,30,33,35,38,43,50,86,92,109,117,119,134,135,142,164],
  [6,18,47,100,102,104,111,120,123,133,136,141,149,163,169],
  [7,9,11,16,34,37,41,46,64,69,77,84,87,93,97,112,121,122,128,132,152],
  [14,19,31,42,63,74,79,81,105,108,114,118,126,127,131,146,148,157],
  [3,44,45,54,56,57,61,67,70,75,85,90,96,101,106,107,110,115,139,145,147,158,159,166],
  [1,20,40,48,66,73,76,82,94,98,103,125,129,130,137,138,151,154,167,168],
  [8,17,24,29,32,36,39,55,59,60,71,80,88,91,95,99,144,155,160,161,165],
  [0,2,4,10,15,23,49,51,58,62,68,116,124,143,170],
  [5,11],
  [5,12],
  [6,18],
  [6,20],
  [0,1],
  [0,2],
  [3,8],
  [3,17],
  [25,28],
  [25,31],
  [22,24],
  [22,29],
  [4,7],
  [4,9],
  [14,16],
  [14,19],
  [10,13],
  [10,15],
  [21,23],
  [21,30],
  [26,27],
  [26,33],
  [32,40],
  [32,48],
  [34,35],
  [34,37],
  [43,47],
  [43,50],
  [42,44],
  [42,57],
  [58,59],
  [58,60],
  [49,51],
  [49,64],
  [52,53],
  [52,56],
  [36,38],
  [36,39],
  [69,73],
  [69,76],
  [41,45],
  [41,46],
  [77,81],
  [77,84],
  [54,55],
  [54,61],
  [85,90],
  [85,95],
  [98,105],
  [98,108],
  [62,66],
  [62,68],
  [110,113],
  [110,115],
  [116,120],
  [116,124],
  [63,71],
  [63,80],
  [70,75],
  [70,82],
  [126,127],
  [126,129],
  [130,134],
  [130,138],
  [139,140],
  [139,147],
  [83,87],
  [83,93],
  [86,88],
  [86,91],
  [92,96],
  [92,101],
  [149,151],
  [149,154],
  [163,166],
  [163,169],
  [65,67],
  [65,72],
  [74,78],
  [74,79],
  [88,100,168],
  [29,107,146,164],
  [15,30,148,153],
  [138,155,158],
  [35,94,145,156],
  [37,68,78,101,118],
  [66,79,115,122,162],
  [2,19,28,165],
  [31,102,121,160],
  [16,48,114,119,136],
  [71,75,111,125],
  [82,97,147,150],
  [103,106,128,142],
  [72,90,152,157,169],
  [95,112,133,166],
  [18,61,132,170],
  [7,20,99],
  [27,50,93,127,143,154],
  [33,64,124,129,131,141,144],
  [47,51,84,105,135],
  [11,89,109,159,161,167],
  [12,56,91,123,137],
  [39,46,53,57,104,117],
  [78,119,141],
  [27,40,114],
  [12,15,73,90,102,134],
  [1,50,59,106],
  [2,38,89,144,147,168],
  [13,39,44,136,138,140,170],
  [51,113,120,145,165],
  [53,99,112,115,143,148],
  [124,132,146,159,160,169],
  [8,104,127,142,152,153],
  [24,75,100,164],
  [97,131,158,161],
  [17,30,68,87,167],
  [23,79,135,137,155],
  [18,33,118,121],
  [19,84,103,117],
  [76,81,109,111],
  [9,67,151,156],
  [60,72,107,122,125],
  [37,61,80,133,150],
  [45,108,123,128,162],
  [46,55,94,96,157],
  [89,113,162],
  [140,150,153,156],
  [13,28,35,142],
  [38,109,135],
  [117,119,134,164],
  [47,100,111,123,136],
  [102,104,120,133,141],
  [7,11,16,64,152],
  [9,87,112,121,128],
  [93,97,122,132],
  [31,81,108,131,148],
  [105,114,118,146,157],
  [44,56,101,107],
  [45,57,145,158],
  [67,96,106,159,166],
  [20,40,103,137,151,168],
  [1,66,76,82,154],
  [48,73,94,125,129,167],
  [8,60,80,99,144,155],
  [17,24,55,59,91,160],
  [29,71,88,95,161,165],
  [23,143,170]]

def quick (i : ℕ) : List ℕ := if i < 175 then dataRows.getD i [] else cells i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 36000000 in
lemma quick_eq : quick = cells := by
  have checked : ∀ i ∈ range 175, quick i = cells i := by decide +kernel
  funext i
  by_cases h : i < 175
  · exact checked _ (mem_range.mpr h)
  simp [quick,h]

def tab (i : ℕ) := (quick i).toFinset
lemma full : row = tab := by
  funext i
  rw [tab,quick_eq,cells_set]

def E := (range 175).filter fun i => (row i).card = 2
def U := E.biUnion row
def B := (range 175).filter fun i => (row i \ U).card ≤ 2
def T := (range 175).filter fun i => (row i \ U).card = 3
def H := T.filter fun i => (row i).card = 4

def eSet := Ico 28 108
def uSet : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,90,91,92,93,95,96,98,101,105,108,110,113,115,116,120,124,126,127,129,130,134,138,139,140,147,149,151,154,163,166,169}
def bSet : Finset ℕ := {0,1,10,11,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,110,111,113,114,115,118,119,121,122,123,124,125,127,129,130,131,132,133,134,136,137,141,143,145,146,147,148,150,152,153,155,156,160,163,165,166,167,169,172,173,174}
def tSet : Finset ℕ := {7,109,112,116,117,126,135,144,149,151,154,157,161,162,168,170,171}
def hSet : Finset ℕ := {109,112,116,154,157,162}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma edge_eq : E = eSet := by
  rw [E,full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma fixed_eq : U = uSet := by
  rw [U,edge_eq,full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma cheap_eq : B = bSet := by
  rw [B,fixed_eq,full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma trio_eq : T = tSet := by
  rw [T,fixed_eq,full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma four_eq : H = hSet := by
  rw [H,trio_eq,full]
  decide +kernel

def unpack (m x : ℕ) : ℕ := (m >>> (8*x)) % 256

def fastPrice (σ : ℕ → ℕ) (i : ℕ) :=
  let a := codeList σ (quick i)
  min (decode a).card (decode (a ^^^ ker)).card

lemma fast_eq : price = fastPrice := by
  funext σ i
  simp only [fastPrice,quick_eq,price,raw]

end RQ
end

/- SPDX-License-Identifier: Apache-2.0
   Duplicate the low 169 bits eight times, take every eighth bit,
   and sum the resulting base-256 digits modulo 255. -/
namespace RQ
open Finset

def pack (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => 2^b * pack b n (fun i => f (i+1)) + f 0

lemma pack_bit (b n : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < 2^b) (i j : ℕ) (hj : j < b) :
    (pack b n f).testBit (b*i+j) = if i < n then (f i).testBit j else false := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [Nat.mul_succ,ite_eq_right (show ¬ b*i+b+j < b by omega),
        show b*i+b+j-b = b*i+j by omega,ih _ (fun k => hf (k+1)) i]
      simp only [Nat.succ_lt_succ_iff]

lemma scale (b n x : ℕ) :
    x * pack b n (fun _ => 1) = pack b n (fun _ => x) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,ih]

def multi : ℕ := 0x80000000000000000000000000000000000000000040000000000000000000000000000000000000000020000000000000000000000000000000000000000010000000000000000000000000000000000000000008000000000000000000000000000000000000000004000000000000000000000000000000000000000002000000000000000000000000000000000000000001
def selectBits : ℕ := 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
def weight (x : ℕ) := (((x % 2^169) * multi) &&& selectBits) % 255

lemma multi_eq : multi = pack 169 8 (fun _ => 1) := by decide +kernel
set_option maxRecDepth 2048 in
lemma select_eq : selectBits = pack 8 169 (fun _ => 1) := by decide +kernel

def offset (i : ℕ) := 8*i % 169
def tagBit (x i : ℕ) : ℕ := if x.testBit (offset i) then 1 else 0

lemma sample (x i : ℕ) (hi : i < 169) :
    ((x % 2^169) * multi).testBit (8*i) = x.testBit (offset i) := by
  have e : 169 * (8*i / 169) + offset i = 8*i := Nat.div_add_mod (8*i) 169
  have t : offset i < 169 := Nat.mod_lt _ (by decide)
  have h := pack_bit 169 8 (fun _ => x % 2^169) (fun _ => Nat.mod_lt _ (by decide)) (8*i/169) (offset i) t
  rw [e,ite_eq_left (show 8*i / 169 < 8 by omega),Nat.testBit_mod_two_pow] at h
  rw [multi_eq,scale,h]
  simp [t]

lemma spread (x : ℕ) :
    (((x % 2^169) * multi) &&& selectBits) = pack 8 169 (tagBit x) := by
  have hh (k : ℕ) : tagBit x k < 2^8 := by unfold tagBit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro u
  obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 8 ∧ u = 8*i+j :=
    ⟨u/8,u % 8,Nat.mod_lt _ (by decide),(Nat.div_add_mod u 8).symm⟩
  rw [Nat.testBit_and,select_eq,pack_bit 8 169 _ (fun _ => by decide) i j hj,
    pack_bit 8 169 _ hh i j hj]
  by_cases hi : i < 169
  · rw [ite_eq_left hi,ite_eq_left hi]
    by_cases e : j = 0
    · subst j
      rw [Nat.add_zero,sample x i hi]
      unfold tagBit
      cases x.testBit (offset i) <;> decide
    · have z : (1:ℕ).testBit j = false := Bool.eq_false_iff.mpr fun a =>
        e (Nat.testBit_one_eq_true_iff_self_eq_zero.mp a)
      simp only [z,Bool.and_false,tagBit]
      split <;> simp [z]
  · rw [ite_eq_right hi,ite_eq_right hi,Bool.and_false]

lemma pack_mod (n : ℕ) (f : ℕ → ℕ) :
    pack 8 n f % 255 = (∑ i ∈ range n,f i) % 255 := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ',Nat.add_mod,Nat.mul_mod,ih]
    rw [show 2^8 % 255 = 1 by decide,one_mul,Nat.mod_mod,Nat.add_mod (∑ i ∈ range n,f (i+1))]

set_option maxRecDepth 2048 in
lemma offsets : (range 169).image offset = range 169 := by decide +kernel

lemma weight_eq (a : ℕ) : (JG11.decode a).card = weight a := by
  have inj : Set.InjOn offset (↑(range 169) : Set ℕ) :=
    injOn_of_card_image_eq (congrArg Finset.card offsets)
  have eq : (JG11.decode a).card = ∑ i ∈ range 169, tagBit a i := by
    unfold JG11.decode
    rw [Finset.card_filter]
    let f (i : ℕ) := if a.testBit i then (1 : ℕ) else 0
    have e : (∑ i ∈ (range 169).image offset, f i) =
        ∑ j ∈ range 169, f (offset j) := sum_image inj
    rw [offsets] at e
    exact e
  have small : (JG11.decode a).card < 255 :=
    lt_of_le_of_lt (card_le_card (filter_subset _ _)) (by rw [card_range]; decide)
  rw [weight,spread,pack_mod,← eq,Nat.mod_eq_of_lt small]

end RQ

noncomputable section
open Finset JR11Code
open PhaseRows (rowset)
open JG11 (decode ker row)
open scoped Classical
namespace RQ

def pick (σ : ℕ → ℕ) (i : ℕ) :=
  let a := raw σ i
  if (decode a).card ≤ (decode (a ^^^ ker)).card then decode a else decode (a ^^^ ker)

lemma price_pick (σ : ℕ → ℕ) (i : ℕ) : (pick σ i).card = price σ i := by
  simp only [pick,price]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

lemma by_rows {σ : ℕ → ℕ} (perm : D.image σ = D)
    (color : balanced σ)
    (J : Finset ℕ) (bound : ∀ i ∈ J, price σ i ≤ 73) : short (q ∘ σ) J := by
  have rev : D.image (q ∘ σ) = rowset := by rw [← image_image,perm,imageQ]
  have inj : Set.InjOn (q ∘ σ) (↑D : Set ℕ) := by
    intro x hx y hy e
    exact perm_inj perm hx hy (distinct (moved perm hx) (moved perm hy) e)
  have chosen (i : ℕ) : pick σ i = decode (raw σ i) ∨ pick σ i = decode (raw σ i ^^^ ker) := by
    simp only [pick]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have correct (i : ℕ) (hi : i ∈ range 175) : fits (q ∘ σ) i (pick σ i) :=
    realizes perm color i hi (chosen i)
  refine ⟨pick σ,⟨⟨rev,inj⟩,?_,different rev inj correct⟩,?_⟩
  · intro i hi
    refine ⟨mem_powerset.mpr ?_,correct i hi⟩
    rcases chosen i with h|h <;> rw [h] <;> exact filter_subset _ _
  · intro i hi
    rw [price_pick]
    exact bound i hi

lemma short_of {σ : ℕ → ℕ} (perm : D.image σ = D)
    (color : ∀ x ∈ D, RGTwo.code (σ x) = RGTwo.code x)
    (J : Finset ℕ) (bound : ∀ i ∈ J, price σ i ≤ 73) : short (q ∘ σ) J :=
  by_rows perm (balanced_of color) J bound


def flip (s : Bool) (x : ℕ) :=
  if s then RGTwo.code x ^^^ (2 * (RGTwo.code x % 2)) else RGTwo.code x

def colorList (s : Bool) (l : List ℕ) := l.foldr (fun x a => flip s x ^^^ a) 0

lemma colorDigits (s : Bool) (k : ℕ) (l : List ℕ) (h : l.Nodup) :
    JG11.dig (colorList s l) k = ∑ x ∈ l.toFinset, JG11.dig (flip s x) k := by
  induction l with
  | nil => simp [colorList,JG11.digit_zero]
  | cons x l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    change JG11.dig (flip s x ^^^ colorList s l) k = _
    rw [JG11.digit_xor, ih hl]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma flipZero : ∀ i ∈ range 175, colorList true (quick i) = 0 := by decide +kernel

lemma transfer {σ : ℕ → ℕ} {s : Bool}
    (hf : ∀ x ∈ D, RGTwo.code (σ x) = flip s x) : balanced σ := by
  cases s
  · exact balanced_of hf
  intro i hi k
  have qz := flipZero i hi
  rw [quick_eq] at qz
  have z := colorDigits true k (cells i) (cells_nd i)
  rw [qz,JG11.digit_zero,cells_set] at z
  refine Eq.trans ?_ z.symm
  exact sum_congr rfl fun x hx => congrArg (fun a => JG11.dig a k) (hf _ (mem_filter.mp hx).1)

def marked (σ : ℕ → ℕ) (l : List ℕ) : ℕ := l.foldr (fun x t => (2^σ x) ||| t) 0

lemma marked_iff (σ : ℕ → ℕ) (l : List ℕ) (j : ℕ) :
    (marked σ l).testBit j = true ↔ j ∈ l.toFinset.image σ := by
  induction l with
  | nil => simp [marked]
  | cons x l ih =>
    rw [List.toFinset_cons,image_insert,mem_insert]
    change ((2^σ x) ||| marked σ l).testBit j = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,(show σ x = j ↔ j = σ x from eq_comm)]

lemma covers {σ : ℕ → ℕ} (h : marked σ (List.range 171) = 2^171-1) :
    D.image σ = D := by
  ext j
  rw [D,← List.toFinset_range,← marked_iff,h,Nat.testBit_two_pow_sub_one,List.toFinset_range,
    mem_range,decide_eq_true_eq]

def certified (m : ℕ) (s : Bool) : Bool :=
  decide (marked (unpack m) (List.range 171) = 2^171-1 ∧
    ∀ x ∈ D, RGTwo.code (unpack m x) = flip s x)

lemma correct {m : ℕ} {s : Bool} (c : certified m s = true)
    (J : Finset ℕ) (bound : ∀ i ∈ J, price (unpack m) i ≤ 73) :
    short (q ∘ unpack m) J := by
  have h := of_decide_eq_true c
  exact by_rows (covers h.1) (transfer h.2) J bound

end RQ
end

noncomputable section
namespace RQ
open Finset JR11Code
open JG11 (tag ker)

def tagTable : ℕ := 0x15bdc42bb72d4d337907931d23a077c688d702a31464ca469a9336b359cec1ab2c6be96e556a43f916ab641b2d24a1f8cd9b27cbb3fc23c208b08b4ad57654031709fb0c9e25b22753f3e42837a88d300a1add13cc6f6ea8cb322387f301bc1c0ffa0c491cb518da36ccdc9d006d756599bdd80fc0c1aed30e6ac386bd19ee66f5f79adcc9b2318a9029e36c685c22b17c906f3f95040ca928fce185c2d109a6ea99bb0bda98f197120be5420d6e4ece5d0752477b147c59072e41c73bb34dfa5f24bec6f84acc3305e64e49ee0541d9a9d47407ba1b3123461cbd00e98a1df716a0263aaa0df21fe943377b11c6595180cd5db5fc70daf92dfd85b440f849c1a0bceeb09ab7c6be49b2bd2428faf9393fd84a939c2d84bf46c2229d0e21504e9a4c29d9b55edd366f9cdbfaf56bf225eb7b8768a7176bd82a0f53be6f914f90966828b8a14bdbcb9c0cd9fd182564fe3030c33525df4e0b5fdd3157f5305a1f51a3942b7818ac69b2fcc843a9016c3caecde2d1e8a8c580ea72eba827d0062bcbb04b54d6f07dc74e530ed5d0598d26a9615865a7ce82a37465dc4633f19b091babe8de484770b05f5beb394e38280d065f13ecb4d3b4c7999d8cbc61b2d32e86a910bb6bfa8b5fd0e023ecec60eeb0bf61a1880edc170aa589f688186889c6b09bf0acf93981c0107945282f6760d260b47a1962bc09fd26a3d143166a2e1bd631f7a8cf6c164292c38ab37a0e71e5e464d23d4b5839787310bf866f83c7c12128eebb9d565ea102cd3f3a1bdd30e816a5d26f91b542123e6be20b8887bcfe788c85983f62e07e752745472f1b56e4c04d1d1261380168f32f1eb07899dbf2423d429d7aa3ceeeb4ccf56cbc68be9f4cfcc3e20a50fc93a6f358f822224bdeffebcd1993245a45f6453857cdf1861410bf9e320adaba5e4a5f0ea617eaa6c2fb19df9754650e42d288ff17b2131c17f1adf9d9614c4efd9ae85d2e0ce46a4dc63c14d35c0f192ec3a80ed4c1da345ae8a34f02bd200c529acc8e30a0ea2169bf500e2b1684eed79ba53c44781002b4ba44cd80984bbcc229709039e0b7920365b86613a1510428e0c2f6958e6ce1f44276755070a279f6e2b5c272dd3a3460fbf3393b1f22d6a4f154013f121f5bc0353384114f81d9a63d01ecc0375f4f3c7f6f1b673c7df9d6b08bf7fafe041e3433c554254d1590ff724ed66be9c4e0b4317e4f4ee6f9766903ce787a517c0ca17873493a7da892718ec52c0c873908c5a1a3d53d3cbf3ae480805867a8f4f85509f8a2c0a6b4972ccd2f94efdfdad740b30d2e4f69633d8076ea99e0bfa0e40f3cf861d257572af00c6d20cc54ac50e06ad17c24ca5e7da5afc6b382191567989d34533f08234c847c0222958851252fc8252f67d7cbb97ac63ec3360643b4482dd2be4f814088ca7244ad534c2dcc8d9397b9cb2f302ce9fde72f8bf687b722817302a042f9eca8743f20565c5ae94886536e22c0765c4e098166ca57ff86bfc80ebdb46bc1b14ca92e7d804025a8f33635d577fe49a824934af877a1d547565d6e4cc80096fedb3366f75ae17a74a0a3cc6c29d16d065b10243f3ef99831f7b827a542b842609cbd16a000c972bd7681546fca1a7ce4f051a49ac2de7a92fac95d9e5a15a4025b02d9bea1c1c67b0991c17c1bbea682980538228efc4f29509185e5924728cc32634d98e7df8942a6e94f1345c0d099735e06ad41a3c7fbb94f77c22518d47d1d77db2a05aea531132fbfabb9f8a4a5415627b990c9b9da464a4c750cce2fd7c36a0876cfc70ddd67fe5e18063e45942c14827f59ee04a5bce19e3123501cb8f41f74c1e39fd310146e91553e2b267048f85cd38fe6ecdf627dceee15e5100a7f4fbb20b744be40bf0fdce72086ca7e1bcab29ab066efecc6663bdffbabb6f73e310a1077514ece40e874ffbf118c72e09775787aee8aa25ab64f34beabdae08ea862cf5d9df036ffad91a5743d462f4260c255dae41ab2715e61a74438f48f0587a1ee529552cb769c4e092e420d19af3781fce070665c33876a8faf84812a9bcc26360db1945c40f6b38f124320a55cd5c23b5bc79874e692a6fa9bc474f44affefc8c032f260204066ccc680d466febd52a05d3d8da7b75c45f8329c2190ec91998f34edf1316bdcd8406fe611cabe15c771c842a3ef67d75dfed6dac8e533da5a91e10b0653abcdbe8a157cf119abe6e5e7326fa140f471289fce12eeb70fc366ba15331dd2d9f8cf06c0a250ef961499f539d580f600b1c95b9225105eaa22355a22115fc10ebd2225e1b96ddee00b09fa96febf9e7842d76707bf0c7c18375731cf6efd1ea7f08625f6b62e3095f7b77601c9c67fb17f9f701145b1cbe91e41da8e9dff6f5fcde02f5e7195751a163d3a7b6c6d68462b7caeed27f9d5989596d6befc054372678884309003d5425f963a17efb8a0c705184b39d0500a234891d9590c18ce2054bb4af1c8044890ee77e0812b81f4cfbfe144537d7344b36fbbcfa0b2457dd25193f16af91d1faa59698bf420c299cdeefef8496f13cf7e4b65c2ea57eb0f6d73d1ae57ec25fc1d20a3e33b32369c72b7d28af91d4d4bfadd33efbd5acf563b7d6c5c8c9395b2091ea8d3235cfa17e45c566f3ecc3d074924a39a08ea7319ccef5fac5524b335b02ad96675af65dc2be9afe323aba2c47dc2a0b7774144c3c95a15ea2498fcecbdf7b4d2b08ccec0bff9ee2088f21a69f54f79614323256961dc0830e8bbef99547ad31f00da79f9e944ce3ac546e3415545285903a1a8216b48746e9104af98f072fa50c3e79d959c5184d2e5022c5689af2ef0de0683a07fb951c3df10707e626de3e7485c007712678fc1a8c5d0cc37bfe80061566ecb5f8aec73704d5bb185b7c1b2a25463cc82bf75f42bbaa263b7f731b86bc9720c2ffc9eef768f1824572cdfabb983e31ae41c53176c7f2145cfc6afe2f97774e882e156b60d5c1f59cf84e9ab8fe44e50f2f68e6a1b1df22a297752f1f0d8d20f02c9de8a2a914734ba1d5b770db022a54bd23a83c0227566efa227d7127ec03f70b8d509706c71cec40f1587408e759a059afb9861dc1f72493e31ecb14d5ea3989e3113d18cfeebc4681080116f600ae1f5827d8c319f0e6633818e171c8edde3245b960f6a942590b0eebae06974da14745f184ec31b3d0e93d4abd061360b7a756ee13a3ab568308dd88d4ae5b62159c7c9a108d1ff2063ba3dbe39afd652732250e9150da1309f7264e8639a2bd1a540a2525f42e6ecd5d85e139ce1620dc86f5791224c8297733f8f2cbc157fc5ff857c10ac66d66de3da0cd36bf7c7990829f390b6e8fab19a6c5a2c976dbd834d349067e135a40c2d65bad8739bdfb93d9c7353faf2de7636916bbd1f130e98f08ce3538e88e4e0918a7cf7ffc76938f09c8349dee01d247e4b1324aacb82a62286768cef15169e0c9d0f0fbcaf3073de55e578ffb69b6bcee646f4dc549fe2c41af9ea0be36396990f72e9d4d36ea7d818061ccf1d7984523be75d6ae802cdfa752aaf4ef59fb60a5b57d8c4ccf15eb163458cd9b93f83d2f743237a17dd92472b4f56407f1393a82a820cd888caabd78026522d7acee36b763cd836bcdb7289a04380bf21b3b55c5d5049650bd441701ec2387bc28e31d2750e1b688d9892544b7ef2c1ba85875780fbbce139f7ec8ee4dc8974dd9040790564358449c191084a4a482922eee788215504559263428b72a75e6933614ec1c6b3389bffb31071f0ea9c3e1559225cf90bc288f94f2f1d81f92fec968e3b80cd5ea6e361b8b92089fa6c0f9cdae6edd82bd02afea8342f225d13d552e07da6d7b6bcb1416d0646430fcb13ebcbbad14781f64a86a952acfa5cf742f918fbd85a01f01e75c811932d7e9ee8941ff5b593f08b1450521675b4781e2878bf4ff4dfa70d69f572c77135ed1167a881acd3cebedf7d60fe6c6658cad344885b738fb7fb1d45a7e60c1380b3048df8436e3d99e4f5c3fa8a6567f614120e116a9ce72b5cb912800a50e655a9d74a55f07eecdb849d3fc1a44cb808e66cbe24c038cdef4f7572f3e32ddf29bb8231116a1c4bcd1692835d652e637960bf2496304f9a8d8c926d2d6e290ec6aa6727b6c3456b1a9972dd8a97047a22e59f5f48e092b2a9c6efb73fb8fe47df57c5491efd32eaeee6ddd8d29a2eae4454eabbfa25cf4ce3b53daf2f716b7ff2b33c5e69cf911e2eeab9b41caccfb9281e6e9dbda517d260127fc05082680025ee8fa40b78a3f143036836d77ca85274f31b765823777d151a8a12c279b950b8b99c77bd9ccbe1f55814db01e4f755418f312215ea9144639ad93fe4fdd283355f9d0aeb17ac0699b46ec9152ec161da2a750001e3a24c55a4c90b9aee2dfd0f1df35219ea1d62e0f484fb8160e6a73db711ecf776a34b61e7569e2ac50550c8b297b6321775d5d7a74f4049dadddff46a3fb92e3421de0181e2b1a15ed51bc456347739db1ba531a4bed12f4a590c2472846a60f9bd5aa0140e0400d7d73cfc232d413406af284b8a4f88411640528509a9c532b04e01f9a86e8b42ec4b67e5f340933f17b89d562b3e50cd3e244dcdec0956c71981fe4cc66073045daafe16a7910da975b8e2ae33f7fb9d01af59c3b4cd8eab2f1bc602f7c003e8b41b21b5701e916eefd8a7f42dd2c2f93083ed9d18558fbe23be289c455d0078a491767687f3b1087871ee0b1c61c047e3a93b0c267ec82e8f6a9fdf1d0d978bb7a2c1782922a55e4ed5dcfdab581e9c3ed249cb3f14537fb0c2fa63aac49491de73e276ebf5de4d0d36bd4955723266a5c1e3115e3178bb8fb3c422a06c910a25e7342a602b106558b51bbd1379d8e49cb6c764ea411ee3e8cb0bf174bb063af45f47b022b1f4dd6befe9dc847dae4b9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000084cb0fa9ed43dc20e0464eca4bbd9a9789d2471f879a24c5d9c13172f6a6f3d423c2453b1465c8fd3c072b0ae975e3c39711122b5c85c62765b1712ea550cce7f0d2725ecb1e2b4626a0a3b2d73683b992b1fdb65

def packedTag (x : ℕ) := if x < 171 then (tagTable >>> (169*x)) % (2^169) else tag x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma tag_eq : tag = packedTag := by
  have h : ∀ x ∈ D, tag x = packedTag x := by decide +kernel
  funext x
  by_cases xt : x < 171
  · exact h x (mem_range.mpr xt)
  simp [packedTag,xt]

def cheap (m i : ℕ) : Bool :=
  let a := (quick i).foldr (fun x u => packedTag (unpack m x) ^^^ u) 0
  decide (weight a ≤ 73) || decide (weight (a ^^^ ker) ≤ 73)

lemma cheap_spec (m i : ℕ) : cheap m i = true ↔ price (unpack m) i ≤ 73 := by
  rw [fast_eq]
  simp only [cheap,fastPrice,codeList,weight_eq,tag_eq,min_le_iff,Bool.or_eq_true,decide_eq_true_eq]

lemma witness {m : ℕ} {s : Bool} {J : Finset ℕ} (c : certified m s = true)
    (b : ∀ i ∈ J, cheap m i = true) : short (q ∘ unpack m) J :=
  correct c J (fun i hi => (cheap_spec m i).mp (b i hi))

end RQ
end

/- SPDX-License-Identifier: Apache-2.0
   Counterexample using the verified RQ08 decoder.  Row 11 consists of
   nine fixed points and two edges from different paths. -/
noncomputable section
namespace RQ.Two
open Finset JR11Code
open JG11 (row tag ker dig decode)
open PhaseRows (rowset)

def m := 0xaa8ca8a449a7a1a69f918f8e837d7679409e721f6a459b7396856b806f66620097614e4b7f4a6867936c48088a448243356511412b2231515b032e29541ba9165ca31a0e0663563f553959810d9d94646e0a2190997e7c427a74a57b77864d381528a0139c9a180f321e4c37233b3d0b36925717704675018d33711d472c4f530c60302a09873a2f5258205f845d0288046912053e2d3498147889a26d273c07265e19102550241c955a8b
def v := unpack m
def f := q ∘ v
def zone : Finset ℕ := {0, 1, 2, 3, 8, 17, 25, 28, 31, 49, 51, 64, 69, 73, 76, 77, 81, 84, 85, 90, 95, 98, 105, 108, 110, 113, 115, 116, 120, 124, 126, 127, 129, 130, 134, 138, 139, 140, 147, 149, 151, 154, 163, 166, 169}
def choices : Finset ℕ := {32,33,34,35,36,37,60,61,66,67,70,71,74,75,76,77,80,81,82,83,88,89,90,91,92,93,100,101,102,103}
def locks : List ℕ := [27,36,40,54,62,66,74,78,114]
def rest := locks.toFinset
def base : ℕ := 0x16573ccfc8dfd64e847a73ed697a3f4fdf3bc1ad33e
def words : ℕ := 0x2191c40843ab0f0b86bb4a13d26372010a88fdbe1a9e100a1604413310b37e85683839c1ef20b9dad62824ea205931ca25c60191f1e8287040a05ba31fe52ae463ae0182a18e32d5b328f0659071ef6a280f84a4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002951137a19288e01ebdbc42e6538adb11c8d138af2768eded556af250f20456d98ce9b6c748f82aa0432294464a05ad0218213d16038b63a9f306b770c227a60747ca94ed5101b685cd893c54701620fa28295470c8300af343e3baef1700910062a700312b4a68c710b4fa52ce85da844a5f40e5a590fa7453bf6739df4da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b16c7398a31022fc01a7349455fb7097aaca2447d9b860425652c385906cd1bc069a126a2b25064353e881bc7421712f462956a66a8a00cb6143ea50113e9a6c54f5043188d5321122ca78b287280fb047b50d390000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5b976036a02be68ccd82b0b50681d1fcb2c5e14fc568696877d4d06f195c35fab224c0a3302b804910198f276c9be1401e4b2d552042e04065228d3bc48ac9e060bea0578800255eed62c71a5124fe5f97c37b3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000002298b4f0586869f3331d643614219456dc76402629879124b14ed1200407293c9a400bb0089316554c8fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000181431efaf980eebda7fbf31fe28e3af425eaae3459a1f3f7a04b8b6aeec5c1153b57e39a45452af38ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026019df21e9c988abc294fcfe51fd2e1f96ace0a6a206caa09072080e2720d37dcc8c59eb0090c658f960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6c3fd03f45632e81e808c3b90f3189699e41b4c661ee11024a3383356f8585434a2d73b25c23121426525ee2dcc0de485acd804011c612ebe17707cd2437648501e44b128fa00e08485c52b4290d610c3aa426bc31f02d564e827a5212d3f76548bf8977e78c89cee3421b08c1d96a82f401ed784898478db96c1b820a8f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def word (i : ℕ) := (words >>> (169*i)) % 2^169
def mark (i j : ℕ) := base ^^^ word i ^^^ word j
def cost (a : ℕ) := min (weight a) (weight (a ^^^ ker))
def pairs (g : ℕ → ℕ) := E.image fun i => (row i).image g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cert : certified m true = true := by decide +kernel

lemma perm : D.image v = D := covers (of_decide_eq_true cert).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma start : short f (insert 132 E) := by
  apply witness cert
  rw [edge_eq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma shape : row 11 = rest ∪ row 37 ∪ row 89 ∧ rest ⊆ D \ zone ∧
    row 37 ⊆ zone ∧ row 89 ⊆ zone ∧ Disjoint (row 37) (row 89) ∧
    37 ∈ E ∧ 89 ∈ E ∧ locks.Nodup ∧ codeList v locks = base := by
  rw [full,edge_eq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma listed : ∀ i ∈ E, row i ⊆ zone → i ∈ choices ∧ raw v i = word i := by
  simp only [edge_eq,full,raw,← quick_eq,codeList,tag_eq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 42000000 in
lemma expensive : ∀ i ∈ choices, ∀ j ∈ choices,
    Disjoint (row i) (row j) → 73 < cost (mark i j) := by
  rw [full]
  decide +kernel

end RQ.Two
end

noncomputable section
namespace RQ.Two
open Finset JR11Code
open PhaseRows (rowset)
open JG11 (row K tag ker dig digit_xor decode slice projected_slice slsub sleven dual)
open scoped Classical

/- Generalized from the two-point projection argument in RGTwo.twoCosts. -/
lemma alternatives {s A : Finset ℕ} {a : ℕ} (hs : s ⊆ range 169) (ha : A ⊆ D)
    (h : cut s = A.image f ∨ cut s = rowset \ A.image f)
    (eq : ∀ k, dig a k = ∑ x ∈ A, dig (tag (v x)) k) :
    s = decode a ∨ s = decode (a ^^^ ker) := by
  have sub : A.image v ⊆ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact moved perm (ha hx)
  have test (i : ℕ) : dig a i =
      (if i ∈ s then 1 else 0) + (if 167 ∈ s then dig ker i else 0) := by
    have t := tagSum sub i
    rw [sum_image (show Set.InjOn v (↑A : Set ℕ) from (perm_inj perm).mono ha),image_image] at t
    exact (eq i).trans (t.trans (projected_slice ker slice slsub sleven dual hs h i))
  by_cases hb : 167 ∈ s
  · right
    ext i
    by_cases hi : i ∈ range 169
    · have t := test i
      rw [ite_eq_left hb] at t
      simp only [dig] at t
      simp only [decode,mem_filter,hi,true_and,Nat.testBit_xor]
      by_cases hh : i ∈ s <;> cases ha : a.testBit i <;> cases hk : ker.testBit i <;>
        simp [ha,hk,hh,CharTwo.add_self_eq_zero] at t ⊢
    · exact iff_of_false (fun h' => hi (hs h')) (fun h' => hi (mem_filter.mp h').1)
  · left
    ext i
    by_cases hi : i ∈ range 169
    · have t := test i
      simp only [ite_eq_right hb, add_zero,dig] at t
      simp only [decode,mem_filter,hi,true_and]
      by_cases hh : i ∈ s <;> cases ha : a.testBit i <;> simp [ha,hh] at t ⊢
    · exact iff_of_false (fun h' => hi (hs h')) (fun h' => hi (mem_filter.mp h').1)

variable {g : ℕ → ℕ}

lemma locate (inj : Set.InjOn g (↑D : Set ℕ)) (pe : pairs g = pairs f)
    (fix : ∀ x ∈ D \ zone, g x = f x) {l : ℕ} (hl : l ∈ E) (part : row l ⊆ zone) :
    ∃ i ∈ E, row i ⊆ zone ∧ (row l).image g = (row i).image f := by
  have hm : (row l).image g ∈ pairs f := by rw [← pe]; exact mem_image_of_mem _ hl
  obtain ⟨i,hi,eq⟩ := mem_image.mp hm
  refine ⟨i,hi,?_,eq.symm⟩
  intro x hx
  by_contra out
  have xd : x ∈ D := (mem_filter.mp hx).1
  have mg : g x ∈ (row l).image g := by
    rw [fix x (mem_sdiff.mpr ⟨xd,out⟩),← eq]
    exact mem_image_of_mem _ hx
  obtain ⟨y,hy,e⟩ := mem_image.mp mg
  exact out ((inj (mem_filter.mp hy).1 xd e) ▸ part hy)

lemma impossible (hg : short g (E ∪ {11,132})) (pe : pairs g = pairs f)
    (fix : ∀ x ∈ D \ zone, g x = f x) : False := by
  obtain ⟨mask,⟨⟨_,inj⟩,good,_⟩,size⟩ := hg
  obtain ⟨h11,hr,h1,h2,dis,es,et,nd,bb⟩ := shape
  obtain ⟨i,hi,si,ei⟩ := locate inj pe fix es h1
  obtain ⟨j,hj,sj,ej⟩ := locate inj pe fix et h2
  have dij : Disjoint (row i) (row j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨p,hp,e⟩ := mem_image.mp (show f x ∈ (row 37).image g by
      rw [ei]; exact mem_image_of_mem _ hx)
    obtain ⟨u,hu,d⟩ := mem_image.mp (show f x ∈ (row 89).image g by
      rw [ej]; exact mem_image_of_mem _ hy)
    have a : p = u := inj (mem_filter.mp hp).1 (mem_filter.mp hu).1 (e.trans d.symm)
    exact disjoint_left.mp dis (a ▸ hp) hu
  have dr (l : ℕ) (sl : row l ⊆ zone) : Disjoint rest (row l) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hr hx)).2 (sl hy)
  have part : rest ∪ row i ∪ row j ⊆ D :=
    union_subset (union_subset (hr.trans sdiff_subset) (filter_subset _ _)) (filter_subset _ _)
  have key : (row 11).image g = (rest ∪ row i ∪ row j).image f := by
    have er : rest.image g = rest.image f := image_congr fun x hx => fix x (hr hx)
    simp only [h11,image_union,er,ei,ej]
  obtain ⟨ci,wi⟩ := listed i hi si
  obtain ⟨cj,wj⟩ := listed j hj sj
  have rep (k : ℕ) : dig (mark i j) k = ∑ x ∈ rest ∪ row i ∪ row j, dig (tag (v x)) k := by
    rw [sum_union (disjoint_union_left.mpr ⟨dr j sj,dij⟩),sum_union (dr i si)]
    simp only [mark,← bb,← wi,← wj,digit_xor,digits v k locks nd,raw_digits,rest]
  obtain ⟨allowed,hit⟩ := good 11 (by decide)
  rw [fits,key] at hit
  have cheap : (mask 11).card ≤ 73 := size 11 (by simp)
  have ex := expensive i ci j cj dij
  apply (not_le_of_gt ex)
  rw [cost,← weight_eq,← weight_eq,min_le_iff]
  rcases alternatives (mem_powerset.mp allowed) part hit rep with a|a
  · left; rwa [← a]
  · right; rwa [← a]

lemma noRepair : ¬ (∀ a : ℕ → ℕ, short a (insert 132 E) → ∃ g : ℕ → ℕ,
    short g (E ∪ {11,132}) ∧ pairs g = pairs a ∧ (∀ x ∈ D \ zone, g x = a x)) := by
  intro h
  obtain ⟨g,hg,pe,fix⟩ := h f start
  exact impossible hg pe fix

end RQ.Two
end

theorem Conjectures.Cuts.Refutef23d5829832a32ac6606e3f5 : ¬ (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let bij := fun f : ℕ → ℕ => D.image f = Q ∧ Set.InjOn f (↑D : Set ℕ)
let matchRow := fun (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) =>
  cut V = (row i).image f ∨ cut V = Q \ (row i).image f
let masks := (Finset.range 169).powerset
let valid := fun (f : ℕ → ℕ) (m : ℕ → Finset ℕ) => bij f ∧
  (∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i)) ∧ (I.image m).card = 175
let E := I.filter fun i => (row i).card = 2
let short := fun (f : ℕ → ℕ) (J : Finset ℕ) =>
  ∃ m, valid f m ∧ ∀ i ∈ J, (m i).card ≤ 73
let edges := fun f : ℕ → ℕ => E.image fun i => (row i).image f
let Z : Finset ℕ := {0, 1, 2, 3, 8, 17, 25, 28, 31, 49, 51, 64, 69, 73, 76, 77, 81, 84, 85, 90, 95, 98, 105, 108, 110, 113, 115, 116, 120, 124, 126, 127, 129, 130, 134, 138, 139, 140, 147, 149, 151, 154, 163, 166, 169}
∀ f : ℕ → ℕ, short f (insert 132 E) → ∃ g : ℕ → ℕ,
  short g (E ∪ {11, 132}) ∧ edges g = edges f ∧ (∀ x ∈ D \ Z, g x = f x)) := by
  classical
  suffices (open scoped Classical in
    let D := Finset.range 171
    let I := Finset.range 175
    let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
    let row := fun i : ℕ => D.filter fun x =>
      ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
    let rows := fun N : ℕ => (Finset.range N).filter fun q =>
      N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
    let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
    let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
    let Q := rows 16814
    let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
    let bij := fun f : ℕ → ℕ => D.image f = Q ∧ Set.InjOn f (↑D : Set ℕ)
    let matchRow := fun (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) =>
      cut V = (row i).image f ∨ cut V = Q \ (row i).image f
    let masks := (Finset.range 169).powerset
    let valid := fun (f : ℕ → ℕ) (m : ℕ → Finset ℕ) => bij f ∧
      (∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i)) ∧ (I.image m).card = 175
    let E := I.filter fun i => (row i).card = 2
    let short := fun (f : ℕ → ℕ) (J : Finset ℕ) =>
      ∃ m, valid f m ∧ ∀ i ∈ J, (m i).card ≤ 73
    let edges := fun f : ℕ → ℕ => E.image fun i => (row i).image f
    let Z : Finset ℕ := {0, 1, 2, 3, 8, 17, 25, 28, 31, 49, 51, 64, 69, 73, 76, 77, 81, 84, 85, 90, 95, 98, 105, 108, 110, 113, 115, 116, 120, 124, 126, 127, 129, 130, 134, 138, 139, 140, 147, 149, 151, 154, 163, 166, 169}
    ¬ (∀ f : ℕ → ℕ, short f (insert 132 E) → ∃ g : ℕ → ℕ,
      short g (E ∪ {11, 132}) ∧ edges g = edges f ∧ (∀ x ∈ D \ Z, g x = f x))) by exact this
  intro D I tape row rows nonres bit
  have he : bit = PhaseRows.bit := by
    funext y j
    simp only [bit,nonres,PhaseRows.bit,ite_not]
  rw [he]
  exact RQ.Two.noRepair
