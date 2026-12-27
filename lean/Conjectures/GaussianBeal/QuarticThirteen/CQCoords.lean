import Conjectures.GaussianBeal.QuarticThirteen.CQDefs

namespace QuarticOdd.Coords

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def aAt (i : ℕ) : G := ⟨(i/11+1 : ℕ),(i % 11 : ℕ)⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def axis (i : ℕ) : G := ⟨((i/31:ℕ):ℤ)-15,((i % 31:ℕ):ℤ)-15⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def raw (a : G) : List G :=
  ((List.range 961).map axis).filter fun b =>
    let w := b * star a
    decide (0 ≤ w.re ∧ w.re < a.norm ∧ 0 ≤ w.im ∧ w.im < a.norm)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def packed : ℕ → ℕ
  | 0 => 0x1ef
  | 1 => 0x83def
  | 2 => 0x22f83def8ba0e
  | 3 => 0x93e2f83def93a2e83a4d8b60d
  | 4 => 0x26f93e2f83def9ba4e8ba0e9b64d8b60d9b24c8b20c
  | 5 => 0xa3e6f93e2f83defa3a6e93a2e83a8d9b64d8b60da326c9322c8328b9ae4b8ae0b
  | 6 => 0x2afa3e6f93e2f83defaba8e9ba4e8ba0eab68d9b64d8b60dab28c9b24c8b20caae8b9ae4b8ae0baaa8a9aa4a8aa0a
  | 7 => 0xb3eafa3e6f93e2f83defb3aaea3a6e93a2e83acdab68d9b64d8b60db32aca326c9322c832cbaae8b9ae4b8ae0bb2aaaa2a6a92a2a82ac9aa6899a6498a609
  | 8 => 0x2efb3eafa3e6f93e2f83defbbaceaba8e9ba4e8ba0ebb6cdab68d9b64d8b60dbb2ccab28c9b24c8b20cbaecbaae8b9ae4b8ae0bbaacaaaa8a9aa4a8aa0aba6c9aa6899a6498a609ba2c8aa2889a2488a208
  | 9 => 0xc3eefb3eafa3e6f93e2f83defc3aeeb3aaea3a6e93a2e83b0dbb6cdab68d9b64d8b60dc32ecb32aca326c9322c8330bbaecbaae8b9ae4b8ae0bc2aeab2aaaa2a6a92a2a82b09ba6c9aa6899a6498a609c22e8b22a8a22689222882307b9ec7a9e8799e4789e07
  | 10 => 0x32fc3eefb3eafa3e6f93e2f83defcbb0ebbaceaba8e9ba4e8ba0ecb70dbb6cdab68d9b64d8b60dcb30cbb2ccab28c9b24c8b20ccaf0bbaecbaae8b9ae4b8ae0bcab0abaacaaaa8a9aa4a8aa0aca709ba6c9aa6899a6498a609ca308ba2c8aa2889a2488a208c9f07b9ec7a9e8799e4789e07c9b06b9ac6a9a8699a4689a06
  | 11 => 0x841f083def
  | 12 => 0x2308422f83def
  | 13 => 0x8c21093e2f83def8ba0e
  | 14 => 0x2508c26f93e2f83def9ba4e8ba0e9362d
  | 15 => 0x9c2508c26f93e2f83defa3a6e93a2e83a8d9b64d8b60d9322c
  | 16 => 0x2909c250a3e6f93e2f83defaba8e9ba4e8ba0eab68d9b64d8b60dab28c9b24c8b26b92e2b
  | 17 => 0xac2909c250abe8f9be4f8be0f7beaea3a6e93a2e83acdab68d9b64d8b60db32aca326c9322c832cbaae8b9ae4b8ae6a92a2a
  | 18 => 0x2d0ac2909c2cfabe8f9be4f8be0f7beceaba8e9ba4e8ba0ebb6cdab68d9b64d8b60dbb2ccab28c9b24c8b20cbaecbaae8b9ae4b8aeeab2aaaa2a6a92a2aa266992629
  | 19 => 0xbc2d0ac2909c2efb3eafa3e6f93e2f83defbbaceaba8e9ba4e8ba0ebb6cdab68d9b64d8b60dc32ecb32aca326c9322c8330bbaecbaae8b9ae4b8ae0bc2aeab2aaaa2a6a92a2ac26e9b26a9a266992629a226892228
  | 20 => 0x310bc2d0ac290c3eefb3eafa3e6f93e2f83defc3aeeb3aaea3a6e93a2e83b0dbb6cdab68d9b64d8b60dcb30cbb2ccab28c9b24c8b20ccaf0bbaecbaae8b9ae4b8ae0bcab0abaacaaaa8a9aa4a8ab29c26e9b26a9a266992629ca308ba2c8aa2889a2488a2a7a1e6791e27
  | 21 => 0xcc310bc2d0ac290cbf0fbbecfabe8f9be4f8be0f7bf2ec3aeeb3aaea3a6e93a2e83b2dc36edb36ada366d9362d8372cc32ecb32aca326c9322c8334bcaf0bbaecbaae8b9ae4b8ae0bd2b2ac2aeab2aaaa2a6a92a2a82b49ca709ba6c9aa6899a6498a748ca308ba2c8aa2889a2488a347c9f07b9ec7a9e8799e4789ea6a1a6691a26
  | 22 => 0x231845f18c2107c22f83def
  | 23 => 0x94631846508c21093e2f83def
  | 24 => 0x2518c670942308426f93e2f83def93a2e
  | 25 => 0x946319c2508c210a3e6f93e2f83def9ba4e8ba0e9362d
  | 26 => 0x271946909c2508c2afa3e6f93e2f83defaba8e9ba4e8ba0ea366d9362d9b24c
  | 27 => 0xa4671ac2909c2508c2afa3e6f93e2f83defb3aaea3a6e93a2e83acdab68d9b64d8b6aca326c9322c9ae4b
  | 28 => 0x2b1a4671ac2909c2508c2cfabe8f9be4f8be0f7beceaba8e9ba4e8ba0ebb6cdab68d9b64d8b60dbb2ccab28c9b24c8b2aba2e6b92e2b9aa4a
  | 29 => 0xb46b1a46d0ac2909c250bbecfabe8f9be4f8be0f7beeeb3aaea3a6e93a2e83b0dbb6cdab68d9b64d8b60dc32ecb32aca326c9322cc2eebb2eaba2e6b92e2bb2aaaa2a6a92a899a649
  | 30 => 0x2f1b46b1bc2d0ac2909c250c3eefb3eafa3e6f93e2f83defc3aeeb3aaea3a6e93a2e83b0dbb6cdab68d9b64d8b60dcb30cbb2ccab28c9b24c8b32bc2eebb2eaba2e6b92e2bcab0abaacaaaa8a9aa4a8aae9b26a9a2669926889a248
  | 31 => 0xc46f1b46b1c42f0b42b0a42709430fbbecfabe8f9be4f8be0f7bf2ec3aeeb3aaea3a6e93a2e83b2dc36edb36ada366d9362d8372cc32ecb32aca326c9322c8334bcaf0bbaecbaae8b9ae4b8af4acab0abaacaaaa8a9aa4a8ab49ca709ba6c9aa6899a6498a6e8b22a8a22689228799e47
  | 32 => 0x331c46f1b4730c42f0b42b0a4270cbf0fbbecfabe8f9be4f8be0f7bf4ecbb0ebbaceaba8e9ba4e8ba0ed372dc36edb36ada366d9362d8374ccb30cbb2ccab28c9b24c8b20cdaf4bcaf0bbaecbaae8b9ae4b8af6ad2b2ac2aeab2aaaa2a6a92a2ada749ca709ba6c9aa6899a6498a768d2328c22e8b22a8a226892307b9ec7a9e8799e47a9a8699a46
  | 33 => 0x94a32849f294631845f194230841f093e2f83def
  | 34 => 0x27294a3284a719463184670942308426f93e2f83def
  | 35 => 0x94a32a467194631846909c2508c2109be4f8be0f7be6e93a2e
  | 36 => 0x27294a919c6518c6b0a427094230842afa3e6f93e2f83defa3a6e93a2e9b64d
  | 37 => 0x9ca52a467194631ac2909c2508c210b3eafa3e6f93e2f83defaba8e9ba4e8ba0ea366d9362d9b24c
  | 38 => 0x2929cab1a4671946d0ac2909c2508c2efb3eafa3e6f93e2f83defbbaceaba8e9ba4e8ba0eb36ada366d9362dab28c9b24ca2e6b
  | 39 => 0xaca92b46b1a4671946d0ac2909c2508c2efb3eafa3e6f93e2f83defc3aeeb3aaea3a6e93a2e83b0dbb6cdab68d9b64d8b6ecb32aca326c9322caae8b9ae4ba2a6a
  | 40 => 0x2d2acaf1b46b1a4671bc2d0ac2909c2508c30fbbecfabe8f9be4f8be0f7bf0ebbaceaba8e9ba4e8ba0ecb70dbb6cdab68d9b64d8b72cc32ecb32aca326c9322cc2eebb2eaba2e6b92ecaaaa8a9aa4aa2669
  | 41 => 0xbcad2acaf1b46b1a4671c42f0b42b0a427094230c3eefb3eafa3e6f93e2f83defcbb0ebbaceaba8e9ba4e8ba0ecb70dbb6cdab68d9b64d8b60dd332cc32ecb32aca326c9322cd2f2bc2eebb2eaba2e6b92e2bc2aeab2aaaa2a6a92ac9aa6899a649a2268
  | 42 => 0x312bcad2c46f1b46b1a4730c42f0b42b0a42709432fc3eefb3eafa3e6f93e2f83defd3b2ec3aeeb3aaea3a6e93a2e83b4dcb70dbb6cdab68d9b64d8b60ddb34ccb30cbb2ccab28c9b24c8b36bd2f2bc2eebb2eaba2e6b92e2bdab4acab0abaacaaaa8a9aa4aca709ba6c9aa6899a649ba2c8aa2889a2a7a1e67
  | 43 => 0xccb12bcb31c46f1b46b1a4750cc310bc2d0ac2909c250d3f2fc3eefb3eafa3e6f93e2f83defd3b2ec3aeeb3aaea3a6e93a2e83b6dd372dc36edb36ada366d9362d8376cd332cc32ecb32aca326c9322ce2f6bd2f2bc2eebb2eaba2e6b92e2be2b6ad2b2ac2aeab2aaaa2a6a92a2ae2769d2729c26e9b26a9a266992748ca308ba2c8aa2889a248b9ec7a9e8799ea6a1a66
  | 44 => 0x27394e3384df39ca528ca127ca7194631845f19c2508c2107c26f93e2f83def
  | 45 => 0xa4e7394e3384e929ca528ca12a467194631846909c2508c210a3e6f93e2f83def
  | 46 => 0x27394e33aca929ca528cab1a467194631846b0a4270942308428f9be4f8be0f7be8e9ba4e
  | 47 => 0x9ce53aca929ca528cad1ac6919c6518c6d0ac2909c2508c210abe8f9be4f8be0f7beaea3a6e93a2ea366d
  | 48 => 0x2939ceb2a4a7294ad1ac6919c6518c6f0b42b0a427094230842efb3eafa3e6f93e2f83defb3aaea3a6e93a2eab68d9b64da326c
  | 49 => 0xa4e73aca929ca52b46b1a467194631bc2d0ac2909c2508c210c3eefb3eafa3e6f93e2f83defbbaceaba8e9ba4e8ba0eb36ada366d9362dab28c9b24ca2e6b
  | 50 => 0x2b3a4ed2aca929caf1b46b1a467194710bc2d0ac2909c2508c32fc3eefb3eafa3e6f93e2f83defcbb0ebbaceaba8e9ba4e8ba0ec36edb36ada366d9362dbb2ccab28c9b24cb2eaba2e6baaa8a
  | 51 => 0xb4eb3bcad2aca92c46f1b46b1a467194710bc2d0ac2909c2508c32fc3eefb3eafa3e6f93e2f83defd3b2ec3aeeb3aaea3a6e93a2e83b4dcb70dbb6cdab68d9b64d8b72cc32ecb32aca326c9330bbaecbaae8b9ae4bb2aaaa2a6aaa689
  | 52 => 0x2f3b4f12bcad2aca92c46f1b46b1a4671cc310bc2d0ac2909c2508c34fcbf0fbbecfabe8f9be4f8be0f7bf4ecbb0ebbaceaba8e9ba4e8ba0edb74dcb70dbb6cdab68d9b64d8b76cd332cc32ecb32aca326c9322cd2f2bc2eebb2eaba2e6b92f0abaacaaaa8a9aae9b26a9a2669aa288
  | 53 => 0xc4ef3ccb12bcad2acb31c46f1b46b1a4671d4330c42f0b42b0a427094230d3f2fc3eefb3eafa3e6f93e2f83defdbb4ecbb0ebbaceaba8e9ba4e8ba0edb74dcb70dbb6cdab68d9b64d8b78cdb34ccb30cbb2ccab28c9b24c8b38bdaf4bcaf0bbaecbaae8b9ae4bdab4acab0abaacaaaa8a9aa4aca709ba6c9aa6899a6e8b22a8a2268a9e87
  | 55 => 0xa527495234851f4a4e7394e3384df3a4a7294a32849f2a467194631845f1a427094230841f0a3e6f93e2f83def
  | 56 => 0x2b4a527495234852b3a4e7394e3384eb2a4a7294a3284ab1a467194631846b0a427094230842afa3e6f93e2f83def
  | 57 => 0x9d2548d2d3ace939ce538ced2aca929ca528ca12b46b1a467194631846b0a427094230842afa3e6f93e2f83defaba8e9ba4e
  | 58 => 0x274952b3a4e7394e33bcad2aca929ca528caf1b46b1a467194631846d0ac2909c2508c210b3eafa3e6f93e2f83defaba8e9ba4e8baada366d
  | 59 => 0xa5274ace939ce53bcad2aca929ca528cb11bc6d1ac6919c6518c710bc2d0ac2909c2508c210bbecfabe8f9be4f8be0f7beceaba8e9ba4e8bacdab68d9b64dab28c
  | 60 => 0x2b4a52d3ace939cef2b4ab2a4a7294b11bc6d1ac6919c6518c730c42f0b42b0a4270942308432fc3eefb3eafa3e6f93e2f83defc3aeeb3aaea3a6e93a2ebb6cdab68d9b64db32aca326caae8b
  | 61 => 0xad294b4eb3a4e73bcad2aca929ca52c46f1b46b1a467194631cc310bc2d0ac2909c2508c210d3f2fc3eefb3eafa3e6f93e2f83defcbb0ebbaceaba8e9ba4e8ba0ec36edb36ada366d9362dbb2ccab28c9b24cb2eaba2e6baaa8a
  | 62 => 0x2d4ad2f3b4eb3a4f12bcad2aca929cb31c46f1b46b1a467194750cc310bc2d0ac2909c2508c36fd3f2fc3eefb3eafa3e6f93e2f83defdbb4ecbb0ebbaceaba8e9ba4e8ba0ed372dc36edb36ada366d9362dcb30cbb2ccab28c9b24cc2eebb2eaba2e6bbaacaaaa8ab26a9
  | 63 => 0xbd2d4c4ef3b4eb3ccb12bcad2aca929cb31c46f1b46b1a467194750cc310bc2d0ac2909c2508c36fd3f2fc3eefb3eafa3e6f93e2f83defe3b6ed3b2ec3aeeb3aaea3a6e93a2e83b8ddb74dcb70dbb6cdab68d9b64d8b76cd332cc32ecb32aca326c9334bcaf0bbaecbaae8b9ae4bc2aeab2aaaa2a6aba6c9aa689b22a8
  | 64 => 0x314bd333c4ef3b4eb3ccb12bcad2aca92d4731c46f1b46b1a467194770d4330c42f0b42b0a427094230dbf4fcbf0fbbecfabe8f9be4f8be0f7bf8edbb4ecbb0ebbaceaba8e9ba4e8ba0eeb78ddb74dcb70dbb6cdab68d9b64d8b7ace336cd332cc32ecb32aca326c9322ce2f6bd2f2bc2eebb2eaba2e6b92f4acab0abaacaaaa8a9ab29c26e9b26a9a2669ba2c8aa288b1ea7
  | 66 => 0x2b5a567595635855f5ad2949d2548d2147d2b3a4e7394e3384df3aca929ca528ca127cab1a467194631845f1ac2909c2508c2107c2afa3e6f93e2f83def
  | 67 => 0xb56b5a567595635856d4ad2949d2548d214b4eb3a4e7394e3384ed2aca929ca528ca12b46b1a467194631846d0ac2909c2508c210b3eafa3e6f93e2f83def
  | 68 => 0x2959d6558d6f4b52b4a527495234bced3ace939ce538cef2b4ab2a4a7294a3284af1b46b1a467194631846d0ac2909c2508c210b3eafa3e6f93e2f83defb3aaea3a6e
  | 69 => 0xa5675956d4ad2949d254c4ef3b4eb3a4e7394e33c4af2b4ab2a4a7294a32c46f1b46b1a467194631846f0b42b0a427094230842efb3eafa3e6f93e2f83defb3aaea3a6e93acdab68d
  | 70 => 0x2959d6d4ad2949d254c4ef3b4eb3a4e7394f32c4af2b4ab2a4a7294a32cc711bc6d1ac6919c6518c710bc2d0ac2909c2508c210c3eefb3eafa3e6f93e2f83defbbaceaba8e9ba4e8baedb36ada366db32ac
  | 71 => 0xad695b52b4a5274c4ef3b4eb3a4e7394f32c4af2b4ab2a4a7294b51cc711bc6d1ac6919c6518c750cc310bc2d0ac2909c2508c210cbf0fbbecfabe8f9be4f8be0f7bf0ebbaceaba8e9ba4e8bb0dbb6cdab68d9b64dbb2ccab28cb2eab
  | 72 => 0x2d5ad6f4b52b4a5313bced3ace939cf32c4af2b4ab2a4a7294b51cc711bc6d1ac6919c6518c770d4330c42f0b42b0a4270942308436fd3f2fc3eefb3eafa3e6f93e2f83defd3b2ec3aeeb3aaea3a6e93a2ecb70dbb6cdab68d9b64dc32ecb32aca326cbaecbaae8bb2aaa
  | 73 => 0xb56b5bd2d4ad294c4ef3b4eb3a4e73ccb12bcad2aca929ca52d4731c46f1b46b1a467194631dc350cc310bc2d0ac2909c2508c210e3f6fd3f2fc3eefb3eafa3e6f93e2f83defdbb4ecbb0ebbaceaba8e9ba4e8ba0ed372dc36edb36ada366d9362dcb30cbb2ccab28c9b24cc2eebb2eaba2e6bbaacaaaa8ab26a9
  | 74 => 0x2f5b5714bd2d4ad333c4ef3b4eb3a4f52ccb12bcad2aca929cb71d4731c46f1b46b1a467194790dc350cc310bc2d0ac2909c2508c3afe3f6fd3f2fc3eefb3eafa3e6f93e2f83defebb8edbb4ecbb0ebbaceaba8e9ba4e8ba0ee376dd372dc36edb36ada366d9362ddb34ccb30cbb2ccab28c9b24cd2f2bc2eebb2eaba2e6bcab0abaacaaaa8ac26e9b26a9ba2c8
  | 77 => 0xb5ab6a5a7695a36859f6b56b5a567595635855f5b52b4a527495234851f4b4eb3a4e7394e3384df3b4ab2a4a7294a32849f2b46b1a467194631845f1b42b0a427094230841f0b3eafa3e6f93e2f83def
  | 78 => 0x2f6b5ab6a5a7695a3685af5b56b5a567595635856f4b52b4a527495234852f3b4eb3a4e7394e3384ef2b4ab2a4a7294a3284af1b46b1a467194631846f0b42b0a427094230842efb3eafa3e6f93e2f83def
  | 79 => 0xa5a7695a36c56f5b56b5a567595635c52f4b52b4a527495234c4ef3b4eb3a4e7394e3384f12bcad2aca929ca528ca12bc6d1ac6919c6518c611bc2d0ac2909c2508c210bbecfabe8f9be4f8be0f7beeeb3aaea3a6e
  | 80 => 0x2969da56bd6d5ad6959d655cd314bd2d4ad2949d2548d333c4ef3b4eb3a4e7394e33ccb12bcad2aca929ca528cb11bc6d1ac6919c6518c611c42f0b42b0a4270942308430fbbecfabe8f9be4f8be0f7beeeb3aaea3a6e93aedb36ad
  | 81 => 0xa5a76b56b5a567595714bd2d4ad2949d254d4f33c4ef3b4eb3a4e7394e33d4b32c4af2b4ab2a4a7294a32cc711bc6d1ac6919c6518c611cc310bc2d0ac2909c2508c210c3eefb3eafa3e6f93e2f83defc3aeeb3aaea3a6e93a2ebb6cdab68d9b6ecb32ac
  | 82 => 0x2b6a5af5b56b5a5675c52f4b52b4a5274d4f33c4ef3b4eb3a4e7394f72d4b32c4af2b4ab2a4a7294a32dc751cc711bc6d1ac6919c6518c750cc310bc2d0ac2909c2508c210d3f2fc3eefb3eafa3e6f93e2f83defcbb0ebbaceaba8e9ba4e8bb0dbb6cdab68d9b70cbb2ccab28cbaecb
  | 83 => 0xb5ab6bd6d5ad695c52f4b52b4a5274d4f33c4ef3b4eb3a4e7394f72d4b32c4af2b4ab2a4a7294b91dc751cc711bc6d1ac6919c6518c790dc350cc310bc2d0ac2909c2508c210dbf4fcbf0fbbecfabe8f9be4f8be0f7bf4ecbb0ebbaceaba8e9ba4e8bb2dc36edb36ada366d9372cc32ecb32aca326cc2eebb2eabbaaca
  | 84 => 0x2f6b5b15bd6d5ad734c52f4b52b4a5353ccf13bced3ace939cf72d4b32c4af2b4ab2a4a7294b91dc751cc711bc6d1ac6919c6518c7b0e4370d4330c42f0b42b0a427094230843afe3f6fd3f2fc3eefb3eafa3e6f93e2f83defe3b6ed3b2ec3aeeb3aaea3a6e93a2edb74dcb70dbb6cdab68d9b64dd332cc32ecb32aca326ccaf0bbaecbaae8bc2aeab2aaaba6c9
  | 88 => 0x2f7b5eb7a5e7795e3785df7bdad6ada969da568da167daf5b56b5a567595635855f5bd2d4ad2949d2548d2147d2f3b4eb3a4e7394e3384df3bcad2aca929ca528ca127caf1b46b1a467194631845f1bc2d0ac2909c2508c2107c2efb3eafa3e6f93e2f83def
  | 89 => 0xc5ef7b5eb7a5e7795e3785f16bdad6ada969da568da16c56f5b56b5a56759563585714bd2d4ad2949d2548d214c4ef3b4eb3a4e7394e3384f12bcad2aca929ca528ca12c46f1b46b1a46719463184710bc2d0ac2909c2508c210c3eefb3eafa3e6f93e2f83def
  | 90 => 0x2b7a5e7795e37cdb16bdad6ada969da568db35c56f5b56b5a567595635cd314bd2d4ad2949d2548d333c4ef3b4eb3a4e7394e3384f32c4af2b4ab2a4a7294a3284b11bc6d1ac6919c6518c611c42f0b42b0a4270942308430fbbecfabe8f9be4f8be0f7bf0ebbaceaba8e
  | 91 => 0xa5e7795ef6b5ab6a5a7695b55cd715bd6d5ad6959d6558d754cd314bd2d4ad2949d2548d353ccf13bced3ace939ce538cf32c4af2b4ab2a4a7294a3284b31c46f1b46b1a46719463184730c42f0b42b0a4270942308430fbbecfabe8f9be4f8be0f7bf0ebbaceaba8e9ba4ec36edb36ad
  | 92 => 0x2b7a5e77bdad6ada969db35c56f5b56b5a567595774d5334c52f4b52b4a527495373d4f33c4ef3b4eb3a4e7394e33dcb52ccb12bcad2aca929ca528cb51cc711bc6d1ac6919c6518c611d4330c42f0b42b0a4270942308432fc3eefb3eafa3e6f93e2f83defcbb0ebbaceaba8e9ba4ec36edb36ada370cbb2cc
  | 93 => 0xade97bdad6ada969db35c56f5b56b5a5675dd354cd314bd2d4ad2949d254e4f73d4f33c4ef3b4eb3a4e7394f92dcb52ccb12bcad2aca929ca528cb71d4731c46f1b46b1a467194631dc350cc310bc2d0ac2909c2508c210d3f2fc3eefb3eafa3e6f93e2f83defd3b2ec3aeeb3aaea3a6e93a2ecb70dbb6cdab68d9b72cc32ecb32acc2eeb
  | 94 => 0x2d7adef6b5ab6a5b35c56f5b56b5a5675d5334c52f4b52b4a5274e4f73d4f33c4ef3b4eb3a4e7394fb2e4b72d4b32c4af2b4ab2a4a7294a32ec791dc751cc711bc6d1ac6919c6518c790dc350cc310bc2d0ac2909c2508c210dbf4fcbf0fbbecfabe8f9be4f8be0f7bf6ed3b2ec3aeeb3aaea3a6e93a2ed372dc36edb36ada366d9372cc32ecb32aca332bc2eebb2eabc2aea
  | 99 => 0xc62f8b62b8a627896238861f8c5ef7b5eb7a5e7795e3785df7c5af6b5ab6a5a7695a36859f6c56f5b56b5a567595635855f5c52f4b52b4a527495234851f4c4ef3b4eb3a4e7394e3384df3c4af2b4ab2a4a7294a32849f2c46f1b46b1a467194631845f1c42f0b42b0a427094230841f0c3eefb3eafa3e6f93e2f83def
  | 100 => 0x338c62f8b62b8a62789623886337c5ef7b5eb7a5e7795e3785f36c5af6b5ab6a5a7695a3685b35c56f5b56b5a56759563585734c52f4b52b4a52749523485333c4ef3b4eb3a4e7394e3384f32c4af2b4ab2a4a7294a3284b31c46f1b46b1a46719463184730c42f0b42b0a4270942308432fc3eefb3eafa3e6f93e2f83def
  | 101 => 0xae2989e2588e357cdf17bded7ade979de578df56cdb16bdad6ada969da568db55cd715bd6d5ad6959d6558d754cd314bd2d4ad2949d2548d214d4f33c4ef3b4eb3a4e7394e3384f32c4af2b4ab2a4a7294a3284b31c46f1b46b1a46719463184730c42f0b42b0a4270942308432fc3eefb3eafa3e6f93e2f83defcbb0ebbaceaba8e
  | 102 => 0x2b8a627896317bded7ade979de57ddb56cdb16bdad6ada969da56dd755cd715bd6d5ad6959d6558d774d5334c52f4b52b4a527495234dcf53ccf13bced3ace939ce538cf52ccb12bcad2aca929ca528ca12d4731c46f1b46b1a46719463184750cc310bc2d0ac2909c2508c210cbf0fbbecfabe8f9be4f8be0f7bf2ec3aeeb3aaea3a6ecb70dbb6cd
  | 103 => 0xae2989e2f7b5eb7a5e77d5b36c5af6b5ab6a5a7695b95dd755cd715bd6d5ad6959d655e5374d5334c52f4b52b4a527495234e4f73d4f33c4ef3b4eb3a4e7394e33dcb52ccb12bcad2aca929ca528cb71d4731c46f1b46b1a46719463184750cc310bc2d0ac2909c2508c210d3f2fc3eefb3eafa3e6f93e2f83defd3b2ec3aeeb3aaea3a6e93b2dc36edb36ada372cc32ec
  | _ => 0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def bAt (i j : ℕ) : G :=
  let v := packed i >>> (10*j)
  ⟨((v % 32:ℕ):ℤ)-15,(((v/32) % 32:ℕ):ℤ)-15⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t (a : G) : ℕ := Nat.sqrt (353 / N a)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def w (a : G) : ℕ := 2*t a+2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def good (i : ℕ) : Bool :=
  let a := aAt i
  if N a ≤ 75 then
    decide (raw a = (List.range (N a)).map (bAt i) ∧ N a*w a*w a ≤ 2700)
  else true

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def goodSection (i : ℕ) : Bool :=
  (List.range 11).all fun j => good (i*11+j)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok0 : goodSection 0 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok1 : goodSection 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok2 : goodSection 2 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok3 : goodSection 3 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok4 : goodSection 4 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok5 : goodSection 5 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok6 : goodSection 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok7 : goodSection 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok8 : goodSection 8 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem ok9 : goodSection 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem good_all (i : ℕ) (hi : i < 110) : good i = true := by
  have hg : goodSection (i/11) = true := by
    have hx : i/11 < 10 := by omega
    generalize i/11 = j at hx ⊢
    interval_cases j
    · exact ok0
    · exact ok1
    · exact ok2
    · exact ok3
    · exact ok4
    · exact ok5
    · exact ok6
    · exact ok7
    · exact ok8
    · exact ok9
  have h := List.all_eq_true.mp hg (i % 11) (List.mem_range.mpr (by omega))
  rwa [show i/11*11+i % 11 = i by omega] at h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem raw_mem (a b : G) (ha : N a ≤ 75) (hb : Rep b a) : b ∈ raw a := by
  have hlt : (b * star a).norm < 2 * a.norm * a.norm := by
    rw [Zsqrtd.norm_def]
    nlinarith [mul_self_lt_mul_self hb.1.1 hb.1.2,
      mul_self_lt_mul_self hb.2.1 hb.2.2]
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at hlt
  have hz := lt_of_mul_lt_mul_right hlt (GaussianInt.norm_nonneg a)
  have hz' : N b ≤ 240 := by
    unfold N at *
    have := GaussianInt.norm_nonneg b
    omega
  rw [N, GaussianInt.natAbs_norm_eq] at hz'
  have hr : b.re.natAbs ≤ 15 := by nlinarith
  have hi : b.im.natAbs ≤ 15 := by nlinarith
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ⟨hb.1.1,hb.1.2,hb.2⟩⟩
  refine List.mem_map.mpr ⟨(b.re+15).toNat*31+(b.im+15).toNat,List.mem_range.mpr (by omega),?_⟩
  apply Zsqrtd.ext <;> simp only [axis] <;> omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def dAt (a b : G) (x y : ℕ) : G :=
  let m := b^2 * star a
  ⟨m.re / a.norm - (t a : ℤ) + (x:ℤ),m.im / a.norm - (t a : ℤ) + (y:ℤ)⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem coord (a : G) (ha : 0 < a.norm) (x y z : ℤ) (he : z = x-a.norm*y)
    (hz : z.natAbs^2 ≤ 353*N a) :
    ∃ i : ℕ, i < w a ∧ x / a.norm - (t a:ℤ) + (i:ℤ) = y := by
  have hn : 0 < N a := by unfold N; omega
  have hq : 353 / N a < (t a + 1)^2 := Nat.lt_succ_sqrt' _
  have ht : 353 < (t a + 1)^2*N a := (Nat.div_lt_iff_lt_mul hn).mp hq
  have hb : z.natAbs^2 < ((t a + 1)*N a)^2 := by
    refine lt_of_le_of_lt hz ?_
    calc
      353*N a < ((t a + 1)^2*N a)*N a := Nat.mul_lt_mul_of_pos_right ht hn
      _ = _ := by ring
  have hzm : z.natAbs < (t a + 1)*N a := by
    by_contra! hl
    exact hb.not_ge (Nat.pow_le_pow_left hl 2)
  have hzx : |z| < ((t a:ℤ) + 1)*a.norm := by
    have heq : (N a:ℤ) = a.norm := GaussianInt.abs_natCast_norm a
    rw [← heq, ← Int.natCast_natAbs]
    exact_mod_cast hzm
  rcases abs_lt.mp hzx with ⟨hl,hu⟩
  have h1 : x / a.norm < y+(t a:ℤ)+1 := by
    rw [Int.ediv_lt_iff_lt_mul ha]
    nlinarith only [he,hu]
  have h2 : y-(t a:ℤ)-1 ≤ x/a.norm := by
    rw [Int.le_ediv_iff_mul_le ha]
    nlinarith only [he,hl]
  refine ⟨(y-x/a.norm+(t a:ℤ)).toNat,?_,?_⟩
  · unfold w; omega
  · omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem d_mem (a b d : G) (ha : 0 < a.norm) (hm : N (b^2-a*d) ≤ 353) :
    ∃ x y : ℕ, x < w a ∧ y < w a ∧ dAt a b x y = d := by
  let u := b^2 * star a
  let v := (b^2-a*d) * star a
  have hv : v = u - (a.norm:G)*d := by
    rw [Zsqrtd.norm_eq_mul_conj]
    unfold u v
    ring
  have hnv : N v ≤ 353*N a := by
    have hh : N v = N (b^2-a*d) * N a := by
      simp only [v,N,Zsqrtd.norm_mul,Zsqrtd.norm_conj,Int.natAbs_mul]
    rw [hh]
    exact Nat.mul_le_mul_right _ hm
  rw [N,GaussianInt.natAbs_norm_eq] at hnv
  have hr : v.re = u.re - a.norm*d.re := by rw [hv,Zsqrtd.re_sub,Zsqrtd.re_smul]
  have hi : v.im = u.im - a.norm*d.im := by rw [hv,Zsqrtd.im_sub,Zsqrtd.im_smul]
  obtain ⟨x,hx,ex⟩ := coord a ha _ _ _ hr (by rw [sq]; omega)
  obtain ⟨y,hy,ey⟩ := coord a ha _ _ _ hi (by rw [sq]; omega)
  exact ⟨x,y,hx,hy,Zsqrtd.ext ex ey⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def triple (i : ℕ) : G × G × G :=
  let ai := i / 2700
  let a := aAt ai
  let j := i % 2700
  let b := bAt ai (j / w a / w a)
  (a,b,dAt a b (j / w a % w a) (j % w a))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def active (i : ℕ) : Bool :=
  let a := aAt (i/2700)
  decide (N a ≤ 75 ∧ i % 2700 / w a / w a < N a)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem divmod (x y n : ℕ) (h : y < n) :
    (x*n+y)/n = x ∧ (x*n+y) % n = y := by
  have hn : 0 < n := by omega
  rw [mul_comm x n, Nat.mul_add_div hn, Nat.div_eq_of_lt h, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem complete (a b d : G) (hr : Reg a) (ha : N a ≤ 75)
    (hb : Rep b a) (hm : N (b^2-a*d) ≤ 353) :
    ∃ i, i < 297000 ∧ active i = true ∧ triple i = (a,b,d) := by
  have hn := ha
  rw [N, GaussianInt.natAbs_norm_eq] at hn
  have hre : a.re.natAbs < 11 := by nlinarith
  have him : a.im.natAbs < 11 := by nlinarith
  have hu := hr.1
  have hv := hr.2
  let k := (a.re.toNat-1)*11+a.im.toNat
  have hk : k < 110 := by unfold k; omega
  have he : aAt k = a := by
    apply Zsqrtd.ext <;> simp only [aAt,k] <;> omega
  have hvalid := good_all k hk
  simp only [good,he,if_pos ha,decide_eq_true_eq] at hvalid
  have hbm := raw_mem a b ha hb
  rw [hvalid.1] at hbm
  obtain ⟨j,hj,eb⟩ := List.mem_map.mp hbm
  replace hj := List.mem_range.mp hj
  have hp : 0 < a.norm := GaussianInt.norm_pos.mpr (by
    intro hez
    rw [hez,Zsqrtd.re_zero] at hu
    exact lt_irrefl _ hu)
  obtain ⟨x,y,hx,hy,ed⟩ := d_mem a b d hp hm
  let r := (j*w a+x)*w a+y
  have h1 : j*w a+x < N a*w a := by
    calc
      _ < j*w a+w a := Nat.add_lt_add_left hx _
      _ = (j+1)*w a := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  have h2 : r < 2700 := by
    calc
      _ < (j*w a+x)*w a+w a := Nat.add_lt_add_left hy _
      _ = (j*w a+x+1)*w a := by ring
      _ ≤ N a*w a*w a := Nat.mul_le_mul_right _ h1
      _ ≤ _ := hvalid.2
  have d0 := divmod k r 2700 h2
  have d1 := divmod (j*w a+x) y (w a) hy
  have d2 := divmod j x (w a) hx
  have d1a : r/w a = j*w a+x := d1.1
  have d1b : r % w a = y := d1.2
  refine ⟨k*2700+r,by omega,?_,?_⟩
  · simp only [active,d0.1,d0.2,he,d1a,d2.1,decide_eq_true_eq]
    exact ⟨ha,hj⟩
  · simp only [triple,d0.1,d0.2,he,d1a,d1b,d2.1,d2.2,eb,ed]

end QuarticOdd.Coords
