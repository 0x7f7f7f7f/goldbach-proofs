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
   The row-space certificate below tests both the zero class and the
   43-element class containing 114. Parity transport and chain evaluation
   adapted from fyyyaug, RG02 (goldbach-proofs). -/

noncomputable section
open Finset JR11Code JG11
open PhaseRows (rowset)
namespace RQ.Eight

def forced := D.filter fun x => RGTwo.code x = 0 ∨ RGTwo.code x = 3
def target := D.filter fun x => (RGTwo.code x).testBit 0
def bits : ℕ := 0x340216c0180204041a4200c50a20c062d20c095820
def codes : List ℕ := [
  0x2000028000020004180000c40000000000000b5928,
  0x34021240180000040a0200000020c101d30c095820,
  0x3402168018020004180200010a000163030c094000,
  0x26800068008020012044000000020c101d30c094000,
  0x24021640100000161e4200010a000163030c094000,
  0x14000200080200161c4200c50b000a620000021928,
  0x40214c0180200000a4200c4000000000000021928,
  0x200002c012c00000184000010a000163030c0b4108,
  0x20021200100000161cc420010a000163030c094000,
  0x140000c0000000161c0200c50a20c163d39e0b5928,
  0x2002168008020000084000010a20c101d30c0b4108,
  0x200216c0180200040a4000010a20c163030c094000,
  0x2400024008020000100212210a000163030c0b4108,
  0x2000064454020000184000010a20c163d30c0b4108,
  0x340216c018000004104200c40020c000d000001827,
  0x34021a1818020000020200010a000163030c0b4108,
  0x1000064010000a441a4200c50a20c062d000021928,
  0x2402140008131004180200010a20c163d30c094000,
  0x2400124008000004184200010a000163030c0b4108,
  0x14021040000200120e0200010a0000620000000000,
  0x2002128018000000080000c40020c101d30c095820,
  0x2404a6c0080000160e4200c400000101030c095820,
  0x3400028000020004004200d62020c101d30c095820,
  0x1400044010000004104200010a0000620000000000,
  0x30000600180000160e0000c40020c101d30c095820,
  0x4000400180200160c420000000000000000020108,
  0x400080200120c400000000000000000000000,
  0x3000028018020012140000c50a000163030c095820,
  0x10801802000410000000000000000000000800,
  0x40000c0080000160c4200000020c000d000021108,
  0x4a40000020004020000010a0000620000020108,
  0x34020600180000120c0200c50a000163030c095820,
  0x2402124012c00012164200c400000101030c0b592a,
  0x4c0000200040a4000c40020c101d30c095824,
  0x2000024000020000084000010a00006200000b4008,
  0x402148000000016144200010a0000620000001928,
  0x100210c008000004124000c50a20c101d31c0b5928,
  0x4021040180000160c42000000000000d080020108,
  0x1000048010000004108420000020c000d000020108,
  0x10021cd818000000004000010a20c062d000000000,
  0x3002100018000a40000200c50a20c163d30c095820,
  0x402140010020000124200000020c101d39e094000,
  0x100000045c0200121e400000000000000000030108,
  0x4000080180200120e4200c40020c101d30c035928,
  0x100004c010000004008420000020c000d000020108,
  0x2402060010020004100200c50a20c163d30c095820,
  0x10021400180200041a0000010a0000620000000000,
  0x3002028018020016140000c50a20c163d30c0b5928,
  0x24000680080000161c4200010a20c000d204094000,
  0x400000018000012040200000020c000d200000000,
  0x24c0004c008000012144200010a20c162d100000000,
  0x3400000018000a56060000c40020c001d30c0b5928,
  0x3000000000000a44020200c50a000163030c0b5928,
  0x2002124008000000000000d72a000163030c095820,
  0x21000000200120c0000010a0000000000020108,
  0x40000c00802001206020000000000000000020108,
  0x300000c018020016140000c401000b01030c095820,
  0x1402128008131000000200010a20c062d000020108,
  0x400008018000016064200c50a000163030c001820,
  0x200212c018000004004000c40020c101d30c0b4108,
  0x100212c0080000000a4000010a0008620000000000,
  0x8580002000400000000010000000000000000,
  0x2400068000020000100200c50a000163030c0b5928,
  0x2002164008000000100000010a20c062d00002010f,
  0x44008020012040000010a20c0629000000000,
  0x14000000000000001a0200010a0000628000000000,
  0x100210c0000000121e4000c600000101030c001820,
  0x30000280180000160c0000d400000101030c0b4108,
  0x4c01ac200160e4000000020c020d000000000,
  0x34021200000200121e0200d62020c141d30c095820,
  0x25c0214401002000418420200000000000000000000,
  0x24021200100000120c4210d72a000163030c0b5928,
  0x1402160018000000184200010b204a62d000000000,
  0x100004c010000004004000010a2000620000020108,
  0x14021080100000160e0600010a0000620000020108,
  0x200210801013101204c000c50a000163030c0b5928,
  0x3000064018000014060000010a20c062d000000007,
  0x400004000000006144200010a0000620000000000,
  0x40214c018000000084200000020c0000000000000,
  0x10021440000200161c400000000000000000020108,
  0x2002104000000212060200c400000101030c0b5928,
  0x40004c010020800180200010a0000620000020108,
  0x140216801ac10000180200000020c000d000000000,
  0x200002c0181000160c4000c50a000163030c0b5928,
  0x340006c010000016160212e50a000163030c0b5928,
  0x10000000080200040a4000000020c101d39e0b4108,
  0x1002140000020012044000010a0000620000020108,
  0x20021040001110160c0000c50a000163030c0b5928,
  0x140214c018800000104200010a20c062d000000000,
  0x480020200001200000000000000d000020108,
  0x2400040050000004184200c401000b01030c0b5928,
  0x1400044410020004100200000020c000d000000000,
  0x3000065010020000180000c400000101030c095820,
  0x30000e80080200161e4000c50a20c163d30c095820,
  0x240216c00ac00004124200c40020c101d30c0b5928,
  0x20008020a521e4200010a0000620000020108,
  0x3000020018000012060000c50a20c163d30c0b4108,
  0x216c0101310121c000000000000000000020108,
  0x2000020002c00004020000c50a20c163d30c0b5928,
  0x214045c0200040a0000010a20c062d000020108,
  0x3002964000020012044000c50a000163030c0b4108,
  0x140618d808000000020200000020c000d000000000,
  0x700006800002000012400000000000000000000007,
  0x20006b0001800000008000000000000000000000000,
  0x10000440080200161c400000080000000000020108,
  0x1002140018000000020000010020c000d000000000,
  0x140210c0000000160e0200850a000062d000021928,
  0x14021000100200121e0200810a0000620000020108,
  0x240216c008000000184200010a0000620000094000,
  0x1002144010020016160000010a20c062d000020108,
  0x1402044008020012160200010a20c062d000000000,
  0x3002124000000016040000c400000101030c095820,
  0x26c02128008000000000200c400000101030c095820,
  0x278021280000000161e0000c400000101030c095820,
  0x26c021200180000041a4200c50a20c163d30c0b5928,
  0x3000024000000000184000010a0000620000000000,
  0x10000440180200121e4000000020c000d000020108,
  0x4021400000200120e420000000000000000020108,
  0x400028018020012160200010b000a620000020108,
  0x300210c010000016144000c50b20cb63d30c0b5928,
  0x300214c0100200121c4000c401000b01030c0b5928,
  0x1402140008020000004200010a20c062d000000000,
  0x21440080000041a4000000020c000d000000000,
  0x40004c01ac000120c0200010a20c062d000000000,
  0x1002108002c20012140000010a20c062d000020108,
  0x200006401002000400c420c40020c101d30c095820,
  0x40004401002000408c620000020c000d000000000,
  0x340212401800000008c620c50a000163030c095820,
  0x2000060008000000024000c4000000000092021928,
  0x3000060010020012144000c4000000000092001820,
  0x14000040180000040a0200010a000163039e094000,
  0x400048018020016164200010a20c000d000000000,
  0x2402128018020000024200c400000000d20c0b5928,
  0x10021400100200001a0012210a0000620000020108,
  0x4401802000002001220000000000000000000,
  0x2100000020000084012200020c000d000020108,
  0x300006c018000000104012e40020c101d30c095820,
  0x140216444c000004120200010a20c062d000020108,
  0x100210044c020000104000010a0000620000020108,
  0x140210445402001614020000000000000000000000,
  0x34021200100200120c4200010a20c062d000000007,
  0x400044010020004104200c50a000163030c0b592f,
  0x2140018020000024000c50a000163030c095827,
  0x40218d808000000100200000020c000d000000000,
  0x30021ad808020000124000c400000101030c0b5928,
  0x1000028010020a4402420000000000000000020108,
  0x1402168008020a4402400000000000000000000000,
  0x3400000000000a44004000c50a000163030c0b5928,
  0x21600101310160e4000000020c000d000000000,
  0x30021080001110161e0000c50a20c163d30c0b5928,
  0x2000168008000004024000c400000101030c0b5928,
  0x3400124018020004004200c400000101030c095820,
  0x2402024010000000100200c50a20c163d30c095820,
  0x40004c000020004080000010a0000620000000000,
  0x34000640180000121c0200c40020c101d30c095820,
  0x40000c008020012140200000020c000d000000000,
  0x30021200000000160c4000c50a20c163d30c095820,
  0x240002c018020012060200c50a20c163d30c095820,
  0x1004a000080000121e0000000020c000d000000000,
  0x2404a28018020012044200c50a20c163d30c0b5928,
  0x2400068018000012164200d620000101030c0b5928,
  0x2144008000000184000122020c000d000020108,
  0x2402128018020000184200d72a20c163d30c095820,
  0x40210c018000012164200010a0000620000000000,
  0x40214801800000012020000000000000000000000,
  0x401802001606000000000000000000000000,
  0x0,
  0x300216c0100000161c0000c40020c101d30c0b5928,
  0x2400020018000012144200c40020c101d30c095820,
  0x2402128008020004104200c400000101030c095820,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0]

def c (i : ℕ) := codes.getD i 0
def chain (y : ℕ) (l : List ℕ) :=
  l.foldr (fun i v => (if (incident y).testBit i then c i else 0) ^^^ v) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
lemma chainOK : ∀ y ∈ D, chain y (List.range 175) =
    ((if y ∈ forced then unit y else 0) ^^^ (if y = 114 then bits else 0)) := by
  decide +kernel

lemma chain_eval {y : ℕ} (hy : y ∈ D) (x : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (chain y l) x = ∑ i ∈ l.toFinset, if y ∈ row i then dig (c i) x else 0 := by
  induction l with
  | nil => simp [chain, digit_zero]
  | cons i l ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by simpa using hi)]
    change dig ((if (incident y).testBit i then c i else 0) ^^^ chain y l) x = _
    rw [digit_xor, ih hnd]
    simp only [incident_iff hy]
    split <;> simp [digit_zero]


lemma key {y x : ℕ} (hy : y ∈ D) (hx : x ∈ forced) (h : y ≠ 114) :
    (∑ i ∈ range 175, if y ∈ row i then dig (c i) x else 0) =
       if y = x then 1 else 0 := by
  have hh := chain_eval hy x (List.range 175) List.nodup_range
  rw [List.toFinset_range, chainOK y hy,digit_xor,ite_eq_right h,digit_zero,add_zero] at hh
  rw [← hh]
  split
  · exact digit_unit y x
  · rename_i hn
    have hne : y ≠ x := by rintro rfl; exact hn hx
    simp [digit_zero,hne]

lemma force (b : ℕ → K) (hb : ∀ i ∈ range 175, ∑ y ∈ row i, b y = 0)
    (hz : b 114 = 0) {x : ℕ} (hx : x ∈ forced) : b x = 0 := by
  calc
    b x = ∑ y ∈ D, (if y = x then (1 : K) else 0) * b y := by
      simp [ite_mul, (mem_filter.mp hx).1]
    _ = ∑ y ∈ D, ∑ i ∈ range 175, if y ∈ row i then dig (c i) x * b y else 0 := by
      refine sum_congr rfl fun y hy => ?_
      by_cases e : y = 114
      · simp [e,hz]
      rw [← key hy hx e, sum_mul]
      simp only [ite_mul, zero_mul]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← sum_filter, ← mul_sum]
      have he : D.filter (fun y => y ∈ row i) = row i := by
        ext y
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
      rw [he,hb i hi,mul_zero]

set_option maxRecDepth 2048 in
lemma counts : forced.card = 91 ∧ target.card = 86 := by decide +kernel

lemma size : (RGTwo.stripe 0).card = 86 := by
  change (target.image q).card = 86
  rw [card_image_of_injOn (distinct.mono (show target ⊆ D from filter_subset _ _))]
  exact counts.2

lemma upper {g : ℕ → ℕ} {J : Finset ℕ} (hs : short g J) :
    g 114 ∈ RGTwo.stripe 0 := by
  obtain ⟨m,⟨⟨sur,inj⟩,hh,_⟩,_⟩ := hs
  by_contra h
  let b (x : ℕ) : K := if g x ∈ RGTwo.stripe 0 then 1 else 0
  have hb (i : ℕ) (hi : i ∈ range 175) : ∑ x ∈ row i, b x = 0 := by
    have gi : Set.InjOn g (↑(row i) : Set ℕ) := inj.mono (filter_subset _ _)
    have he : RGTwo.stripe 0 ∩ (row i).image g =
        ((row i).image g).filter (· ∈ RGTwo.stripe 0) := by ext z; simp [and_comm]
    have hc := RGTwo.nullCut (mem_powerset.mp (hh i hi).1) (hh i hi).2 0
    rw [he,← sum_boole,sum_image gi] at hc
    exact hc
  have hz : b 114 = 0 := ite_eq_right h
  have sub : forced ⊆ D := filter_subset _ _
  have inc : forced.image g ⊆ rowset \ RGTwo.stripe 0 := by
    intro z hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · rw [← sur]
      exact mem_image_of_mem _ (sub hx)
    · intro c
      have bad := force b hb hz hx
      simp [b,c] at bad
  have qsize : rowset.card = 171 := by
    rw [← imageQ,card_image_of_injOn distinct,D,card_range]
  have le := card_le_card inc
  rw [card_image_of_injOn (inj.mono sub),counts.1,card_sdiff_of_subset (RGTwo.stripeSub 0),
    qsize,size] at le
  omega

end RQ.Eight
end

noncomputable section
open Finset JR11Code
open PhaseRows (rowset)
namespace RQ.Eight

def test (a : ℕ × ℕ) : Bool :=
  decide (unpack a.2 114 = a.1 ∧ certified a.2 (decide (RGTwo.code a.1 = 1)) = true ∧
    ∀ i ∈ bSet, cheap a.2 i = true)

lemma sound {a : ℕ × ℕ} (h : test a = true) :
    ∃ g : ℕ → ℕ, short g B ∧ g 114 = q a.1 := by
  unfold test at h
  obtain ⟨he,hc,hs⟩ := of_decide_eq_true h
  refine ⟨q ∘ unpack a.2, ?_, congrArg q he⟩
  rw [cheap_eq]
  exact witness hc hs

def g0 : List (ℕ × ℕ) := [
  (4,0x445a164828157b9a98130ca56323a81b0388996c598a6d403a808707a7063373785e243419210f771c4d7245517d7e3d2596088e22388101042029917f0ea92b6f54924e6b4385a1559b36a60a9d10948c5641904a4995427630a40d398b71535b8265a21d313e3f665c6e26123b050b2e644b479e2f5da3aa1f118d67172714837093589f5789467550977c613574a03c86324f521a18097a4c688f1e2d602a8479006a9c2c37625f0269),
  (91,0x8d93061b119f0f979b0ea2248e9016055f0a1a024869155a6d097d980446289a7ca529667499076f86195e781c6b40921285338f42a873545ba9840c5521713477820b13222d963a313f376ca752726303685938948a208776016a880d7fa657398c80797549aa894b5895a414176191432e32a1a09d2330448b451d1e3b3653102a4d6567252c7a9c6051004a2f4c7b70623e4f5d412b3c187e563d50275c472683084e359e6481a36e1f),
  (159,0x2b5f2321020768699659052479220684549894a95e5517110d2c535ba17d9397016a8e1d208358707f3063958ba84c0c6b77002d163262719f8292133127287a805a4f2957410a049a0f1ba69b904a618c65489d1a4974424b7c72853f86332f5c4039375d7334509c564da525092e9110a452a01e388745aa516e8d153ca2142688a39e603e476612a71f7e9976086d8981758f4664357b446c6f0b673d3a3b364e030e182a438a78191c),
  (46,0x8d2890045a24489a210a179e65467d776c5e5b03a78a6311a57242948e6693974d883916455c613d51a6608c4906549ba84ea996342255332e400d567385786b59193f0f129843921c84154ca22b7b68002909183c627c359d749f998f865f32640205502369aa374b2d820714108980581e3e0b362f5d7157313076796aa075a1a4951b41444a1d53138b7e6f25080e91817a709c67520c38011a3a4f6d2683473b202c87272a7fa36e1f),
  (59,0x42304691959b7b8b2c4e92218e667d1b6e0a13a3631f50a9150712605622545501842e342079a7857f74a47c86a88c0506a1a6996b8d49333b40a20c734893903f113d5e16940f9897770b7e042b59240880361810816c3538031a9e3c8a02525c5f1e298769aa654b6800611417414f4a272f88a03e5d4c576282760d097275265b7158961d3a44537031782d25199f2a1c7a0e9c439d89324d47836d8f6f39646a45a5236737515a289a),
  (71,0x12748d837c800486859913a2590642294598914d1051a0110f0a7d9b701693977e212446080c096081288e5a9aa8a9633468545e666b55a6478c84274992789007190e41224877561c656a5f3b44a443022c1a1d6169205332012e2a897f959d9f30964e238b527b3867330b875037052d26186d3c2b3540aa73004b1e6fa51472a14c3f9e7a5c259c3a626c4f3e03a7588a2f365d3d571576710d6417795b888f4a821b75399431a36e1f),
  (123,0x38204b610180077f5b271b5e132f0629953f8330a28b65a69f9b42776f348c495421596ba936170d555a63289aaa5f248715028e901669a37b6e99841f0e0322856c928f664f0f0a8a96487870a81a2619500c183d1c4c35440094a16862938d1e112c4153979d09522a084a7d673772a50b145639761d7e7a8182253b5c649c4e9e7158a723892b323a317c794674604786576a75a45d9812333c2d6d2e04a0051040433e8891734d4551),
  (14,0x462866a15a91799a272c8050968d220433633f405b7348a98ea5165984a8545503989b346c6599058a026d5f699095606b5e30a706428b820e710a0931077e7d1308178512704e43816a3a4c61522a6800290f381e628c877aa6774192497c254a7424889c864b1aaaa4191514106f7b670d3e0b2e2f5d789d1c4d3236a239235626452164578376754f5120a02b010c3d7f185c353c44941d118f471b3b2d729e9f9358533789976ea31f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok0 : g0.all test = true := by decide +kernel

def g1 : List (ℕ × ℕ) := [
  (88,0x22821299719b773147848e21598d904178a10519481c2c950715469e0f06308b089192a87ea21e048120a5017f6b5f631688022e7d6669a3586e6a8f1f364c347b006129420b566f6267646c98444e10030a5e1d248a935338112d0996974d523a45800e87517aa0253ca6439c5b2683271a3e390d2f5d8c57494076a76d7975a4893360172b7018353b7354944ba9502a55aa4a141b9d65325a9f4f680c3f853d132872235c379a747c86),
  (119,0x324d7a92450a15519b595e43a2a8060e28968f5aa59a85000989440f6d344c62784a8416192739a71c6c05038a228c8e42a1a63d66aa495f77029172692e716b58826a2d35646f04313a219588539941303b0c764f8b081d387e36560781542b50a947299c558d9f9d6093107d3f614e0b245d9e5c123e1190976e235b172618a40da36880253c4b14651f7463877c672c862f1b5294462a5733a0131e7998703783401a757b487320017f),
  (10,0x12338d6a4060a77396a563949990165911a18e934f97047c502c660d0fa87486000e91464c79569f620127207f06282134a05a1b7d229aa60a8c415e4913784207193d246b109b771c8505a980762e8f54172d57845595759d30a27b888b4532154d3b3623514b6faa705f26145b4329610b5267393887022569037a475c649c4e9e6c3a8918582b35658aa31a2f6e1e681f3e485da4443f1d0898836d372a09724a7e0c533c9281718231),
  (39,0x165aa8882805929aa4967056a06b7d150879507e048129a94f488d6a8f065455a38007466e9b3d631f4c850062127417420c7c0a346686712782096d31778c228ea6393b903c5e5949413f78a27a5c0d19840f255b1c409c32331e642173119d99930b9f23971d2d442e5f89533698677b2c2b911018350276696c57a513687565370361243e1a2f5d1b8a019eaa20944a7f4b601447520e38304ea743a183266f2a955887723a8b4d4551),
  (145,0x16306b5695a55e8b59399885682242605a638028a19a94a9054e3484275754557e9e0f7d08774a1a81710782312f0096252e4c3b0675621191939b0a97657c441b747b3f9d5c0c92860e8801a266046f208e703e677f78123219a7136a1c0387376c836d528aa8992b21453c352947583aa04b3610aa144d905102234824151817a45f413d8d4f1d532669332c38402d72737a5b9c0d4643768c0b9f615064792a09a6895d8f1e49a36e1f),
  (133,0x22788d4a1998561c80058e2d1334661a93675e1126977b6c0409423f2ca8038aa921791654630a9b554c2e00621245837da74d4f9046515f8502a584694e406ba133a24106990f3b73078f7c17aa6448745c244ba48682147a7191659f317e2568086f279c811d604470a30e53a0591b943676503c57756e321fa69d9e6d292310478c96582b3a18352a495a922f281e899a3e3d5d0c52883820776a15725b0d3743010b8739617f95308b),
  (79,0x38546ba7a94e21551b6f0a60567a0696741a857c2c86926c6499348e0c16038a9350a123115ba2849708897e812f786d7d83193a259d1c334f409868730f4da84845093f2277438f515e7b5a6a57153b28131746709a5f75440207263669a3533d6e612a1d1f35109c29209f2b919b479e0d66270e3e1201187f8242410b67903959714a6376944b5d2e314c888d002d0562aa1e14a0877232303780a5047924583c956552a45c8b8ca649),
  (104,0x344506364d3b96516d41050e6142905e7e9b940821812c3385098d98657d4073958e79663059a76f8ba6138c49120163a80a202916467f1168930ca297995a6b4728a59222649f049a3a246c3f44104e0377911d438a7853aa1984072a1c714b5082601b143152673870548f870d3d4a4f0b2f56393e5da92b550218177b2d352e155f1e5b320f9d233c69a3487a6e9e5c1f251a9ca476885700a126a083808927724c6a75583762747c86)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok1 : g1.all test = true := by decide +kernel

def g2 : List (ℕ × ℕ) := [
  (161,0x2f40225e33a0707368a2832e63576b27116d849313976fa99b807585983454556e0c9206a305580f1f00594c627a7121760d828e1638315fa1024194692420aa7b01a54e87293f0a7f560ba6602361268c653d2b36494d326645102c9651083e677ea799128144509c3c7864189e722d376a9d3a479042191d1c5a255c887914a40428177753157d8d3b9a30434b951e2a8b46915d0e5207a87c894f9f4809391a4a748f355b1b86036c8a),
  (21,0x224c120c00678562a136a299637d908e820d1a71293177a656a0420a966b8c49a3213d166e5e6f3a1f0113207f060392666d6c4f46348a3315404126736a958d8030271ba84e17098b9b835f50aa64240207484ba46993145711720f39977e765b087037758132989d7b19a5232c594a942e181e2a2b3578441c451da70461530b584d479f5260388765515a057a283f5c9a25439c2d3e882f7c68843c793b898f0e74105d9e9186a95455),
  (26,0x6931298118fa5970c80079685346b0aa692a08c9b490e715e637d611322823100096fa84ca799646245044d5142087766917e3f8d9081401a33563b73a12816a25a506d463c24299a8e3920214b887b014e17aa157f74149d7c2aa483866c3248030b67238a2b3d18369570351b5c68650f254a947a9c30578ba9764f590d755b4154432e1d10445327555f585202722669381e87893e6a2f78793a379e0584479f192c5d2d601c6ea31f),
  (41,0x427c2288740b21864e049670778d460a828315717b31248c360512929916a649335b9ba8406d6113737898191c7d9550665e306090068b5f29020f85693fa9348e54173b6b2a4f7955276720a5572c58010c6f76a77f5a757a289e108f9a6c2564036a659c8a44721d377e5c536309473a395259943887082f81003e2e840d5d562d4c1b41aa4a4b14916211a118930e43972b68351e9da2324d3da02680a41a3c89450723489f516ea31f),
  (42,0x904c8d99008560620f0ea2630ca81629a90961548e559645a15634650a424d51115e056693107b0d975f9102697d302e0667952122468b5a2a28a5849a94786b9f193d591236073f1c2c728c8044266aa604791da44920539d011b6f3b7f4032703388642373765b57397c8f7598244f1a0b7a896d259c7438866c5250a743874e3c0317772f153e5da08a82921871681e312b41354a4b9baa7e5c279e4847588313082d143a37816ea31f),
  (99,0x6b714289828413310c805b9b981646a1083d857e0a812d5f362e2205a2a802696e0f398da3a799101f45604d511233047d79401534907328635a889e9a6d95065e307747661741928b2956a96a180d68548e072b9f5578355219a0a5721c933837114f0987977a24251a4c1e9c593b6f707b57610b7675009d6220320e912c236743011b4a1d9444534e7f7c3f2f748f64863e655d5caa274ba6a496265821483a508c3c14832a49036c8a),
  (55,0x8da66b2c8ca43d498e5c470f852290a15a2988280d9a6aa33699124821426e1f40a70706339b1b9273200a017f166c09466303967da88a95373060508b987866a219653a342a0c241c5e9e4c13aa3b5600435b4b39624d143245700e26515f9d2702646723693e912f107c6f5d2e3f896d3c762d055775742b869318411a1735a04f11594a25947a9c61977e8044084e0b811d04535852a538a9837b72777984159f541e878f6855827131),
  (143,0xa802069b5f0b05698e0998070f3490a1a32e966e7b1f7995295e7d840e66308b7c3f6f127456a50c86455b4d5146030a42916c048d228a788f193a391c9f3316a2400d506b85634e733d9ea913185c885499772b15552835575a2a72219aa676838c241e754944641d10828953612c6865804b4f1aaa14717a311125486aa79c58a49327369d2632233797016d3820432d7f526087473e1b2f7e92174a3c4194a03b08675d5970814c0062)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok2 : g2.all test = true := by decide +kernel

def g3 : List (ℕ × ℕ) := [
  (61,0x90306b9695840e8b630fa109076653151929a7783f1c8f8c1399229492aaa6495f605b8d02850c1b697c7b7486764d773491456f164451a33d6e1e0a1f176c0621030d80125036a48a8e395a794b569b28273b3e9e9a205d8701652e057f4c2f2d004e0452621d59250b7e5c145e2c70673c7a1024389c08468111576448a0758883937237a8a518356a97712a4282a226317d589d3a231a2b5443686189414f9f98a947324a6d55334073),
  (167,0x8d0812637e807b8139a272a52146660e206d05018f7f0a5f2a986b778590026945915ea84d43043f518c8ea6491630843450956a22428ba3a76e99131f0c4c7d3b002429064e5c0f626561285b1d0b3d5aa11a444f9a11533e9348601797032f706c15275d8a183c2b88a983353a2e372d94528958388754aa55714b966f411459678207687a9f259c4731332676409b9e73577975a432099d7ca0641e362c561092741b230d4a8678191c),
  (13,0xa87e1684089b3b81961391a50566420ca60a0e8c0b49805a1e85902c5806289a9363617d1124603f977892191c22303d12049599348d8b330d405e8e7336206b98011a29462d179e7f9f6aa97757374354152e7610557c757a741b2a6d86712589827b599c3144671d704594533c4f4a418f2b6fa718354d9d5103320f394e23645b6c685c38655287888aa3483e6ea1a01f2f795da4aa074b0056215027470983724ca2143a26625f0269),
  (97,0x12206b77018f0b7f2907179b0f66907b5fa5960204691a282e43224e72345a9a4c805b460067a264628ca7a6490678a07d5e1998428d1c45614d5668518903a8276c0a58169f0e8e8a4850404a522a3c33916d383f7395871d303999838b544421a9a4155355571076248288756a85655c477a3626259c713e31082f3d92095d3a0c7e79132b3718354f817c9e9d745941863270233baa634b6e1b1e946f8405a160a30d142d2c1f119397),
  (121,0x1602229b5f4894698ea156501566423f6ca26003808a59334f847d6a299040734d3a09a84596a48f510147207f34820a8d6371776b123174797c689886396e06a5a3853b4604274e1f5ea08c0b44880da605671d2c499553aa30650e138ba94b91541b3c14553e412f4a285c5d3d6f58a70757920c76755a259a007a37832a9c9f724c216418992b356162786d5219241a1c389e87899d2e327e431e2d5b26100f17087b23367081931197),
  (54,0x6b6e0680a372411f598956963f7d22a1a6a2178c504913406192168429463373a97b9e1254652127555a0a289a420285900e5f988d66699536302c588b9b013463207704a8a70c997f0567454e526f0f4d8e68381e5111874493074f26977e1d3d080b605381572d762e6c9f755e3a6d47a02f1a243e5d03aa8a4c4b83a41514884800914318102b35a562785b32196a371c9d0d23397a1b25824a70942a79643b09715c9c8f3c31747c86),
  (89,0x2293a8a1111b92976a15075c478d129ba613048c8549617e4e4a6b943d060881200f0a3401988ea27f339640737da950902954886642557c59747b3b8677a346366e1756166024631f5e675f1a2f706d02489e3e89694d5d44456f100e51821d91712658533132799da44ca7230568a01e80aa0b2e4b14001862302b410c3f353c4f952721768357758f8b780d7a1999641c25659c2c3884525a433a2d9fa5372a09283987725b9a6c038a),
  (164,0x6548785a9360e551a3f3b709b3890966c0c0f03778a05a3132716724fa86e1f93a098aa116d8e2e97785b191c6b5fa7423d0209572f6900a44c9e0a622c2822215a8065346048919aa2684d26669f56455e073e50514012523315438473a68d2d8c240d7d494b2925107c171479472a3a7b441b8f531d749d86083283996f2367647e92415d4a75464e8120587601610b7f358818042b637a715939945ca56a3ca182899c371e3195308b)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok3 : g3.all test = true := by decide +kernel

def g4 : List (ℕ × ℕ) := [
  (155,0x167c6b367460a0866da2a50e0b8d2299019805201b7f9678475646670aa8191c02241a7d5f92177b69038e6c8a34827966587127064231089b7e296a8121a690078c4a5e1259808549a76395047a949130a13725138b459c444d41890f51331d1e40650c5373189e2b5c4c4f35504e6143484b9f2aaa14003e62542f392c725d830da93f68763c57753a55933d52115b099738a4872632889d5a778415646f3b8f2d281023702e9a6ea31f),
  (109,0x425fa83d02470a6965a59929370634614d1e4e450c5177933ba746852c1211975a1b599028369b7b9a03216c8a7d7c8e665c74926b8d86786d1905841c0b7e169e082d2722136f3f81980ea6a14491648c60791d8f49305332956a39048b339d88403ca22373189f2b6800263570432e104825092a7a9c4c526282383a677287839671075657507675893120413e0180587f2f1a5d4faa0f4b6e0d635b4aa015945ea3a41417241fa95455),
  (132,0x6336b1740613d738e8598076f22166d016a1e20567f636e5e99359113a8a31f71a1779d820a21a2315f68026987009b530c4c65237a627c84745c808696a9340554a7153847724155792ca68f4660048c29a057884978754219502e431c6c181003833f908a440e7627283c1da40d0f5b9f2f36264b5d5a669a453e924f9e12894a4d1b597d9432522451933b2511481a972b709c2a8d0baa7e64094e582da53a7b08391437678195308b),
  (137,0x425f8d2102689e69154159a55e66229208078e7e2d81a101602c34806506207f3364296b400c9b9f7303246c8a128c63460aa684907d49828971104a31364d1677459913a8057b8551560ba33f182e3d6e96a22b261f93352511830f0997287a5b5a3a0e9c9a443b1d2a782753708f941b72526f673887193e1c952f0d886a5d373930a7049d5832231e8b4c79570017a062764875a4aa984b7c474f6d61505c1a91744e143c438654a955),
  (146,0x90826b9671836331849b0a0f508d063b7c21a17407865ea67929a805617d8c49336f85164039a58e733088958b124d9f340c45474666514c92006d56620408421a7e677722982e3d814e159391447ba01172681d1e977853aa1980998f1c204b64012da7147f520e3843a358871b3c892a3a2b599418356e2f1f283e0b105b5d09365a4f419d4a3223a29a0265765f2726695760752c7a6a25a91370370d4824173f549e9ca45c55036c8a),
  (153,0x4211909b938413978f17709665167d50280e3a5a5c9a0b000c4e662148a84c627e0f800608045963816e58a31f4630856b9195098d228b1999780a771c6d713405823b3f12671ba2318ea75f72446f680292071d9f69a653aa8c5b2e3649014b1020a588147f382d52374039876aa02a3c2c7a79a4259c339d7345321a5e56230d244d432976615775415103892b6c944a8a18a1351e3e642f74279e8360264f47987c155d3d7b8654a955),
  (165,0xa802345b5f9921690c17a05c808d12074d2d4745855179a6265e228ea2668c49000d58064c3b3684626e50a31f7d7c3f4648749b166b8608a57e0f3c810411902493960a421e41a49792655a63aa6856283d674b399a82142f719e6a7231193e377861a75d1c381052296c89874e2c9f60a17a8f64259c03328a209d1b5970236f94010e83572776754a7fa92a2b541a4f55183a350944051d400b6d2e7b1343987733885391157395308b),
  (12,0x4282162c714e5e318f5c9e9b7b22463b028e655f0969a278299290054866191c950498a8308084798ba6078c498d45a7344f4d687d0651010c200a777f6d746b1a7c8556120d4a1b863d0fa9a57a5b4754419f256055409c9d33a02464734c321000363f23623e272f26113c5d83157017581d992144539376975a5737a496753a6a282e612b0b1835729a7e6faa08432d814b1e14a1526338a359889467130e39506e8987912a1f036c8a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok4 : g4.all test = true := by decide +kernel

def g5 : List (ℕ × ℕ) := [
  (78,0x63012a095798e8b0e65705b07a8469b01638520177f4a4c91271699922200627e155690080d13a28174397c86329368422e119866aa97a64e8c7750490a82238471889f6ba1210c31240f785e761e96190509573a1c33751d406d1a83735f4448022da7536918612b43288935943b3c2a803e8f1b4b5d5a149a6c3464290425581003410b87592f52a58a4d2c38456a37517a479c608d729da9a47b266f4f36673f549e7d3d5c55a36e1f),
  (94,0x6b0322a06c21298a377b653b77a834a76ea598a3851f0582a227424392127131005039064c80840e623009958b165a688d912860907d9a455e4d8896519b19468e78070a66a14a6a1c630f5f0c7a1e0402139e255c69339caa40564e9973544b64a9795b1455761b578f930d75833f6d3c155226723887112b977e18102d7035172e084f613e1a2f5d4181019f1d2094597f4489532a32489d742447a4583d0b3a2c7c6f23366786a68c49),
  (148,0x9011343b939961976a779b6580a816985f4850023f698e8c83a206724a12a64940565c66331763367345074d51466ca78d790396426b8a3094950a858ba17e22840847a07d1e210e81293ca941576815545e67767b552075aa016fa4277fa34b266e2e2a141f2b2d18057c70354e043a582c38590b5287743e86002f13a59f5d60374c923d250c7a9c106271881d82439131440d53399d4f3219240f1a09641b5b6d789e238f891c285a9a),
  (38,0x35116b47930c8e97996f85075687a80a5f367b0260692e540e3d226a27aaa9556e709806a3a713a21f749b7c8666200f12790177163e7fa6268c688849807e345908159657506405814f3b954e232a39305e172b0d8b33324b405b631b735a259428923a149a38417a4a4c099c0b9f9e89672f29617d52001d624d18a57265762c374548219d839042245182a14471a41a318d1e53a0752d5d038f58845c1043043f6c3c46916d8a78191c),
  (103,0x354d384845853a510a5e590c79876b3d1158379363973b71070f345b80068231749913a87c2496a086332140731695417656308e7a228ba3676e2d361f29a64b9f8c92614410a19b4977052068462e64012c84578f7f78757d19910d151c2842175a6d279d9a5d7b5298020e2fa7a44f1a4a90706f9c185f2369002b390494321b884c892a251eaa149e6203a21d6c60478a8d6a53263e3f665465435c0b50094ea5a983123c72557e0881),
  (57,0x467ea86108658581776394a58f348d6aa60a5e8c9949684c0750900f962200625a21296b288e3b9b9a543da955424024663f33a2067d73303995842e8b410216565f05791213174769800e82159d9148711e2632a43193233e110c04a097192f8878a11a5d1c4ba7aa6f7c4f146d642783727a9e89259c7444866c1d679837532d7b035809383a52872a8a6e592ba35c3c1f1836350b765b574d2c4e0d109f704392451b75604a5101207f),
  (136,0x34747d637c175c866d8e590b2e906b1b4d0a364591516f7e98a7663b47a80881a3a284226e05859b1f4c410062066c2d426003248d168a02885f485e69133346a0404e0e1227653f73396aa97752261a540729386155a687188c839f9e49202b89013c99357f762c572a952175043d920c644480581d53309d8b28323a67432310965a0d503e562f5d099a194f7a780f5b1c25949c4aaa684b93a1721ea57015378f11a4147b7997827131),
  (162,0xa86c6b9e0399058a4e9ba7963b9012390084564c80620c7e5e48229272340881950a58573085792d8b013a207faa450916634d6f2f065102a25f7b0769507c8da574607766a16a8e8643885a2425a0652894047a5c9a829c3e71700e26316e4b27a32e2c5d1f52293810a967873747986d1e539113141d54355511448f4a5b180f1b9361a4421a7d9d0b97333f23403d36732b68323c7659758c4f2a419f21648915a60d4683174919781c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok5 : g5.all test = true := by decide +kernel

def g6 : List (ℕ × ℕ) := [
  (30,0x16286b595a099f9a0a2999618f429021023f415f5e690f4c9b3b12605b220062038e63666c0515678a7c1b7486343324a83a404e067d73821e714f79310c7e46960813a28d6a7780812c3da3503226106e070b9d361f11234b9343172a9778aa7019040e141c2f853e5c54915d7ba41a48a57a6d98259ca95755a676586f377572a78c0d5638395287a14930841d9588a08b442e532d2b89182047649e273c658394019235684a7f454d51),
  (112,0x424d903645178551658e5927290666a58c3b1ba64f49965a0460342c6846289a30725e229594a06f8b4c210062163348a80940997d1273827071830c3163746b807c6a848d100a67869b13937776917911982d573797a9751d544e473c55a3446d6e3f8f531f7a9e255c5f649c3a0e61430b52a7583887021869782b0f0d05352e5b19a12a3e1e2f5d881c6c249d037b158a32a4231aaa504b203941569207894aa2013d149f267f087e81),
  (128,0x8da3a8246e650d1f155e91722966222702684e5f0c6950110f77253f09389397a66aa5348c639b0a495a48289a0620a22f89011b12167f3380406179738e786b85190e1390435b601c07377e177d2d83080499422181a99d3e541a5c3b5582769e712c265d31329f182a4da42367103d360b35706f8752452b517c7a583c059c2ea7744796573a467588864c84530056396244641d8f4b6daa957b59984fa01e4194309214a14a8b036c8a),
  (16,0x127e6b09082e248191079fa72c8d0604748e507c3f861ba9841322a5926654551985659078580e291c4d8045517d038916596c7742348a3010956d0a8b3aa646058c605ca83c7263495e56938f9d3915112198327b976e2376a33b41941f00574a4c437075623e372f2d202a5d839b479e0f381a485287017a7f8225a2270d9c5b26716136aa0b4b14993128882b5a4e649a181735a0444f1d400c963d6f6a79676833a153a41e73025f69),
  (142,0x8d4d2296450c8f5172682c098012468819993f78a01c275405a5900e79a8a955826d9e7d7104a28431010a207f66749b06137c56346b86958e307b678b9808425e7e6f5016399291814e0d5f4a9d5b60022907329f696c237a03471a418a11254f9364589c974b21aa83a33a145965855ca138610b52876e2f1f8c3e263d0f5d1e36a6482476a457751b49331744406394731d7753152b2e185a433b102a2d6a7089283c3537a79a4c0062),
  (15,0xaa28068e5a9b049aa05e6a36135216a203a1946c3d8a964c3b3a347715a8006282052957710c856f3145484d51221143751793926b87977c0f746341860e0146652021a535595b0a7f3f4e7e2c3e0b61088024661a81a3129d6e8409681fa6901e8c7037424925504b2a192d144783996427235c9e2b32787a1ca938390d729c26565458a718891d440755024f7d5f609f69531b8d4a2f98763067a47b8f886d7991952e5d3c108b334073),
  (63,0x90953459309e688b7b8ea24f29467d0b196f2178101c9b112c654298041693976e412ea8a39196851f540ea9556b0279225b5f246612695a3f28a5139a5e4006073305638d2d0a3b73a7726c60383794030f92524a8aa687448c1b898049201d58013a84537f766d57474d8f759f360c3da4321e2a9d2345aa51714ba1176a1426a08239702f673e5d5031001a7a4c0d566225439c612b77187488271548095c834e7c99353c6486087e81),
  (86,0x1d0387106c3f178a9b0c6a21a516382d4ca72e0063629f5aa05052040d9d289a74593d227c05778586a65e8c497d302906969524a87a8b715682138e319293426f1199a26b940798977041209e904a4f010a48231a7fa9184454840fa155088d1e7e3b1b5381323a352aa38f2b5c27a426433e686566126e4b1f5faa808991140e58022c7b9c67342509694d365745395b514661750b763c2f331583884e6d60647940725d47377378191c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok6 : g6.all test = true := by decide +kernel

def g7 : List (ℕ × ℕ) := [
  (158,0x64daa5e450a9b51688f84a5291222640077a44c596285a9806d357ba0a85455784e926b193d67891c406333736601a2423b200e872f7f5a9e2824139a8e821658719979442e0f9831509193078d104a111e1b9d94975f7d3402366065696e142ca35c27251f38887a047e269c706a723748909f2a2318083e81034b0d15215d83176ca1a72b6f5232968a951a7630473a8b530b1d61465b578c5641390c093f4f05a643753c2d497c7486),
  (96,0x6b78665e199e0a1c688e41631012423695a72730a58b2ca98577340d3b90545511796a8d93439f9b976c05038a2208927d7b7e0e06a88145604d6129512174165b7c99a446a2560f866f3d20804b264a01650caa4f7f4c142f00913f9862a63e6d8c07375d49522a38507113879684722d8357473a7675822531407a585c8f9c64043388a144a01d533c735a4e322867399a9d2e230b18702b5f1559171b098994480224351e1a69a36e1f),
  (152,0xa8016b83203fa17f0a8e135921900684711e48826131807c5b6f7d096d8d748693a25e341124509b979541308b164c99666000051246624d98450c92511b544285a90e2722637b07550d4a7e0f7a94290856642510815f9c4b02373aa7696eaa58a38972141f7670572a8ca575776a36262d3217159d23a652496c38a0390b872e88033c042b5c1835968a19913e782c671c2f4e5d431d4744403b8f9ea4659f791a333d53684f735a289a),
  (67,0x66a690808c990e495e9b0a9e5634aa882813985a179a4101921a388e277a207f005b47164c0f244862407733736b82042236713b7d8d31a3436e50071f6f95a8a2306da7062c63848b59395f059c0d3f024e68323c697c2b44749f6421864d768345a4701d51878f2f790860522915677ba0429110239d7e5d8154122d26a13e1e72a94a944b1b25142e5511963593610b975358183a576a4603a58537654f3d5c896c09750c2a8a78191c),
  (65,0x340012504c275e623d859e9b0a228da75a0b0728889a058284a2066a136b7131a6043b468c0f8f924902805f697da95b902e547b661655a3416e70151f777ca8637439894247248e8659984072766d3f330e65575c734d751d452c994e5119446478486f531c25217a8320679c9196583aa15236103887013e7f932f2da5095d1e37114a942b1b1835299703689d6c43618a3260239f4b1aaa080c564f1779260da07e2a14a43c8130958b),
  (5,0x1233167b40a22e7383a09b17078d90770061654c68620e5f214e348e6446026919580a7d789e63991ca63a8c4942a35ca8106e9606661f7c057498858650826ba571473b2239276a31290d4d5e32566045922a9d9f51952338305b0c368b5a523d288f1e879a3e2d2f84110f5d2680093ca72b24a4183593aa97544b4a1ba1146f94a979727a37259c4855082c447e4f1a811d705367760b57014189593f43136d1520047591887f036c8a),
  (111,0x42a616278c0767499b24a28464904659199848783d1c0f6e8050063b0a22a31f000c6a8d4c915b3f62285e5a9aa87e8e6b5c084e346681016f2041a57f636c7d85030e991236047b8a6da493654426431170051d2d974d532b458f2c4751541860a99e9435559d2a32897c1b233c7221834f3e58a72f5d74aa86824b563992144a0d710996763a577588315f107a02a1a069250b9c2e389f52331e29681a1777611340798715377395308b),
  (101,0xa8716b9982986d31968f215e0e46128e115c249391973a013f851650567d207f00a505424ca26f07626e4aa31f664d13220a450c0634519565301a368b1b7e90a70884928d0b9e9b8104437c9f18617274a1272b268628357a5a4177889a402515330d3d9c732f393e5b034f5d68292e10489d0f1e32236c578a787670477975a460197b2caa674b143c1c5f2d440217a0691d6a5337523b385409632a5989809483a94e87586455a68c49)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok7 : g7.all test = true := by decide +kernel

def g8 : List (ℕ × ℕ) := [
  (44,0x4640348433150d738061591ba2906b3d549b99a90555a14d7798223f7ba8455128415e665a29580a9a02925f691611218d6d93130642976c2c03638e8a4e71124782940c7d1a9e8831684aa307184f916e85272b0e1f7e3557087996098195763a305064758b1d3b442a4c8f5370a48348727a9f60259c003e62742f5b1e2e5d2d0f7c0465aa5c4b146786780b9d1956391c32262336383c52201724a043896f106a01a587a7377fa68c49),
  (131,0xaa6c42680305728a997785079b9d870d71270a826f310b7ea2616b8e5e900881115b3b769388a5419774987c860630567a29953938168b4d834509705180a9a83654963f22604a84556a6d2021354715016367327b7fa62b5d8c9e24484933521a404e652f737d1053435a5c8d4fa7503ca144920c231828669a193e591b1712a094786479578f46753d1ca3891d6ea4261f4b0f141e9c0e345f1304913a372e582c029f252d2a694c0062),
  (100,0x2b541665a91b8e559207982c172f22968c279ba688494e2824a24b63846b5a9a4c0a155700688f4f62203f017f064d3aaa0b455634a85140643380857377116641930da7256f2926970e7b5f72766709025e0f465b69a375356e6043101f6c879103133b528a38a57a377e709c0c89479e5c18363d3223085d817412796a583e04a47c83994421141d488695509d30611a8b909f422a7d4a5378596d9439052e3c1e19a08d2da11c718231),
  (27,0x426c060903a5138a0c68859f0f228780a31a1e6e3a1f245a5e8f904e5916289aa977a16b543b487255309b958b230160668e20962fa87f7c1b74560a8604824b92716707aa15a2373136704c995d7b5800416f12a762a63e528c886421494d2b83452e5b32519d618d0b19397d84a00d173f35052d761878141c4034912798256d0e334f261d3d44536a731147389379a4977a899c9e5729465f433c102a634a505c022c759465697e0881),
  (9,0x427c2f0e749850862c638e1b216b068f4d0aa5459951656c70a112805b16038a4c053d6600839b1562a65e8c492b716aa80782a222343195093091848b0c11907b932724aa4e776f97672ea360140b646e0f297d101fa98d3854943b475519529e789f41871c256d7a897e599ca7137937369d683c322308448120353f857218265c01171e3ea04b5d887f40615733580473462d75435396765a2a483a1a3956a492284f1d0d4a9a5f0269),
  (150,0x8d5f6b8e0215a1699b92a5271b6612944c3a2d00616280950a4706170f90308b085e59a87e91a0858128795a9a7d40213468330c22167382967113843129a346776e636a42363b671f5c2478095710a2199e3d76261c7c752574a4393f868c7a3ca656489c491d5b440d451a53704e0e43999da76f32234d4b5120aa88588f14640401509f2b071835607f6c835203652c8a383787723e2a2f931e4a894f6d7b4105110b5d982e9754a955),
  (106,0x667416807c2499863696652a7722469b82790a713f310e782129a8843d34191c6c17156b03070ca58a7e9f0881424d857d13450f0690518c6aa62c3a495b118d27935809123b5ea297615c5a91189e67288e0d2b399a203525017b8f837f547a64a9106d9c553e4e2f435f985d37477060049d26723223021d69a3444f92a053884a6e410b52593887051f4c3c57002e2d6276567550aaa44b3048a11aa71b636f89956814941e8b403373),
  (36,0x7d82a89f71720e310c6856770f8d429630051595508b927ea26312a599060881a998886b54044184550185207f224d5b462145076634516c2403603f8a65a6165e8ca00a903c296149133a938e382a1711592c520d97a387446e473d1a1f5f1d4f02838953692fa43e487c6d5d79a780583b762d375775749d865a326a276f23702628914e25437a9c369a007b4b4c2e0b62aa39146718102b408f5c649b944a9ea13309351b1e7378191c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok8 : g8.all test = true := by decide +kernel

def g9 : List (ℕ × ℕ) := [
  (92,0x6031d4a6c580f8a983d999279a81636747b137c0b868511650a239b473493975aa45e6b28276f3b9a9591308b254c212fa70083aa2262545ca90e61550c828704714e8e3229a15b317043333f2b106340771b5294737e3553082e6880818c7d3ca6502d8d495d0d145620054b2a64848f729d093a904201447f5f76962ca5183767021e1766a03e1215694548384d3988517a249c1a46605778074f9f599e6d416a19a27589261ca36e1f),
  (74,0x125f8d0702920e698e9e8556047d900f28996d5a099a5ea3946a226324066e1f33a1966b400a8427737889191c6620173405019b42167f4c4a003970628082465971985ba83ba57231a2506c411d2a7b03367744158a0853387e47261a813052a4957958878b761b578fa63a7510653f5c689d4e6432238c4b4974aa4f3d60149f0c7c91377a13259c0b864d1e3e452d2e512f885da02b2918a9433c616f4821a767540d35832c55931197),
  (33,0x6b541265a94883554e3f98770f466685005ea14c5662055f4129902ea5220269336d80a84096432473930a1197427e9b8d8e0807347d814d21453a5051476c16a2033ba0068999638a37a75a1b25580428139e7a5c9a789c44197094921c011d4a208415537f3e722f2da3175d8f7b6f672caa10644b146e761f3057796a1e752aa4955936380b5287278b8c3c2ba6910e49185b35099d4f327161601a680c269f0d8288233d3931747c86),
  (60,0x640168e333f65737764634e8f2234057e15910894819b0368a08da750a86c8aa3925e7d6e99070a1f190c781c665a0e425628a26b909a303c9513848b298c126fa66127462da1804917107c0f7a43a474851a252486939c3811a596099782523a719f798731182c2b605f373598726a26484b476daa14023e69202f8858215d8304011e2a9d8932235c7fa92e44543b9e551d59530b763957450d4f5b367b673d414d1b75704a51004c62),
  (114,0x4640a898335e3d73430a7785886b345878297b19391c1395842442279216308b5f655690029b8e4e692007017f7d2860221b5a678d669a00724c8096622c4d0699450f6f129e412151057082a5763ba7710c9f578931a675448c2a2e37496c1d2d03365b538aaa614b0b7409141a3a6d47152b4a4f18357c3e86a92f100e0d5d179154794832a49d236a556e3f7aa3a2261f25049c5c52633811596894a1838f1ea0935087643c97087e81),
  (11,0x664d12a1458e84512107a77b96900665716a0d827031a56c26376b13a28d038a4c775016009b5e5962a63b8c4946116f2205930434a897950b3098568b80a97d99540a4742096379552e2a7e36253a5b0841887a39815f9c760258487269405783333d9f75731d92440c5a895391859e5c67aa270e4b14289d9a7c32a41060232c2474641b188f2b351a86a30f3e6e29611f2f685d1e524e38012d3c433f4f946d1520a0874a177f19781c),
  (72,0x667ea84708632781369f986d60907d1511a296939b976a3364a4122e216b4073540a778da96f1a995501a1207f34a68522838ca7164649784819073a1c804d428e453958063f2941515e656c79255c2c03057b7a678a289c4b5a3b130e9aa3aa916e2d89141f1d8f4484009e53610d7017043e4e0b2f5d4c9d6295324f26a023883d300c4a76925775438b02562b5f241069183c3550385952711b0f946872371e2a825b87a509317c7486),
  (45,0x236c1d3a035ea28a6396a7771716227ba64f9b8c07496a000c2ea8058e444c62203b9834011521297f28605a9a6b959e0659300a7a258ba92d548539550d7857a519a1567d8899481c36505f0b523c9f02922c382a694d87664509137951403e37331b0f12739c84328f935b2b723f476d678d2783aa141135976e534e106f187064a39441464a7675241f7c892f74611a864b805d589d91900843650e043da45ca07e6842261e81718231)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok9 : g9.all test = true := by decide +kernel

def g10 : List (ℕ × ℕ) := [
  (160,0x1628571a5a85479a6f9448844e384259930d0c11a597075f3a80aa6d040602697e7261340863583b814029337375749232987c994b6b866ca003a28e8a414c4468000579225ea7966256a4a3602b240b6e0a10a8361fa93525541309a155717a1e82506a9c319d888d3c78377d3f264f3d215d655c467619141c8c53777b641d8315a617673e7066129b49208f2301899e7f904a181b872c2f4d9f912a270f390e2e4543525b2d5195308b),
  (7,0x223046a29596658b850e1a4813a87d27a90fa5545e559f203fa1340a8012017f7c218e90746350178611919397066c728da0035942168a7807194f051c4e026b775f1b2966845c5669a74333603e2d834047992f6473a65d1d8c6a5b67490044394c04a453627a3a25584d269c9b61360b9218899e2b3545aa51a34b68093d140c1e6e3b6f32709d237b1f082e387e88158152248710572a76820d412c943c984a8f7137756d7931285a9a),
  (80,0x34540613a96d6f550a29a52e4842224e003f8e4c2d62076c0f157d965846038a82a4051271a2a780318c5ea649905f84a83b02926b166978501979211c59938d9b11639466998877979e837e852b6491085b0e1843816e3538a34a172a1f4552704d098f8751aa474b3a951b140d101a24273e39562f5d307a8b74252c683d9c26657c9867447b1d533c8640729d33045c73326a2337761e5701a041a10c60894f612036759f0b7f5a289a),
  (58,0x6b931636113b3997776192a221349043a61e728c4a4915a30d50123f58426e1f718f270682846598314d79455122208e8d9b0141a8467f303a95130e8ba57e660a086a997d59569681602e6c7b3e0b4f03850c2f3d8a7c5d257426680786a97a9f5480489c554b6daa3c19a4140f631b944e52095b388778761c285704a0837564885a176732709d23479a5f371d025c9e694405532d2b2c183389292a91a1a7101a405e356f24734c0062),
  (19,0x66548d09a99405558e2a5039607d4698080c967e5b811ba36141222163126e1f820aa106710784993174177c86908c9f166aa6153442499313113b9b97776c6b29035685a880a2598a3668208f2f3c0d0164653e2c7f305d38953f4f928b5a524a284e9e879a252e7a0b005c9c91a00f1e89570e4376754c4462021d273d6f53a7265f792d32379d23a5694d7018458372512b67357b4ba4aa401a3a486d5e10478833581424047319781c),
  (23,0xa88c0691a6a70a49806a0e8e72167d8420969901367f5671859b429f079082310024a5464c643b096274217c868d6ca2665b03136b228aa3176e41831f5e541250a9488f34a46d47550f379398387910113f615229975f87760227885c69785704191e3d751c18652b68332635774e2e0b633e7b152f5d401d735a44600d5953942c283a70aa2a4b14589a7e1a32089e89819d0c234f7a6725453c053943a06f2d924d1b9ca14a5195308b)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ok10 : g10.all test = true := by decide +kernel

def bundle := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10

lemma all_ok : bundle.all test = true := by
  simp only [bundle,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma complete : bundle.toFinset.image Prod.fst = target := by decide +kernel

open scoped Classical
def values (J : Finset ℕ) := rowset.filter fun y => ∃ g : ℕ → ℕ, short g J ∧ g 114 = y

lemma lower : RGTwo.stripe 0 ⊆ values B := by
  intro y hy
  refine mem_filter.mpr ⟨RGTwo.stripeSub 0 hy,?_⟩
  change y ∈ target.image q at hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [← complete] at hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact sound (List.all_eq_true.mp all_ok _ (List.mem_toFinset.mp ha))

set_option maxRecDepth 4096 in
lemma edges_small : eSet ⊆ bSet := by decide +kernel

lemma solve : (values E).card = 86 ∧ values B = values E := by
  have ord : E ⊆ B := by
    rw [edge_eq,cheap_eq]
    exact edges_small
  have h : values B ⊆ values E := by
    intro x hx
    obtain ⟨p, g, ⟨m,hm,hs⟩, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨p,g,⟨m,hm,fun i hi => hs _ (ord hi)⟩,he⟩
  have up : values E ⊆ RGTwo.stripe 0 := by
    intro x hx
    obtain ⟨_,g,hg,rfl⟩ := mem_filter.mp hx
    exact upper hg
  exact ⟨(congrArg Finset.card (Subset.antisymm up (lower.trans h))).trans size,
    Subset.antisymm h (up.trans lower)⟩

end RQ.Eight
end

theorem Conjectures.TriangleLogSaving.Rq08 : (open scoped Classical in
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
let U := E.biUnion row
let short := fun (f : ℕ → ℕ) (J : Finset ℕ) =>
  ∃ m, valid f m ∧ ∀ i ∈ J, (m i).card ≤ 73
let B := I.filter fun i => (row i \ U).card ≤ 2
let values := fun J : Finset ℕ => Q.filter fun q =>
  ∃ g : ℕ → ℕ, short g J ∧ g 114 = q
(values E).card = 86 ∧ values B = values E) := by
  classical
  intro D I tape row rows nonres bit
  have he : bit = PhaseRows.bit := by
    funext y j
    simp only [bit,nonres,PhaseRows.bit,ite_not]
  rw [he]
  exact RQ.Eight.solve
