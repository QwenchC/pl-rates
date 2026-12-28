import Papers.ZephyrBProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Beta
open PL01.Family.TwoQuery.Slate.Beta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z020 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x43f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000e9190c17ffffffffffffffffffffffffffee25094447ffffffffffffffffffffffff000df4798088000000000000000000000148e0a3b1bb6507ffffffffffffffffffffaf7253faaf068427fffffffffffffffffebcf30a34893450b81800000000000000020098eecf36404c76f167ffffffffffffff324c6607689f76424744c7fffffffffffe0e5314e7beae1d36aae12018000000000407f7801c48932070eb022ee7c7fffffffddfe2ba4a44e9b6b9035b7bb92257fffffa127182930c8987dbe842d072ea1368000e1f8b039d9dea7a5a2382d7e38090fb8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x194b54d16527dc2e3d91427013903d707
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003c9f10b7fffffffffffffffffffffffffff2e5445817ffffffffffffffffffffffffc5056cb9f4a800000000000000000000005a6777e176abc7ffffffffffffffffffffdaccc73ef37a3667ffffffffffffffffffb3c8ff57d88fa8710800000000000000009d179ece7d9a8bc8e8f7ffffffffffffff991e487d9b5a2303a28707ffffffffffff85145ab5e2efe45acafb65980000000001b6bf8e33e8e9644315516b61b7fffffffe315b9ab8e5cb3bde047ab1fa0057fffffcab09bb9cc9ccd777c8c74df6cd9d37ffffff5c4d8651b485ea7a5a85a0b287d54, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe58000000000000000000000000000000014478000000000000000000000000000001035277fffffffffffffffffffffffffffa83ec8bf80000000000000000000000000863d7e213e800000000000000000000000d3a0fb03b35980000000000000000000023f8d5e3089aee0⟩,83,94,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe020 : confirms patch020 z020 indicator .falls=true := by decide +kernel
lemma cell020 : Plane.Sweep system tests (Passed indicator .falls system tests) patch020 patch020 :=
  cell small checked020 rfl rfl probe020
def z021 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x44780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000ddf51757fffffffffffffffffffffffffff8cf4b6477fffffffffffffffffffffffeff84aed7e8d800000000000000000000013ede1f1f1698b7ffffffffffffffffffffbad5326c2d1f6e47fffffffffffffffffeba9c645db56561e1680000000000000001f7bb2faf799f27a374f7ffffffffffffff3e356a91ff13f16d8c9ae7fffffffffffe0a6c6f9bb6921458891177a800000000040028eb4b9a86f89c88d3755337fffffffdebeeeed2019b7ed38252c6c70ce7fffffa0e3d582375348fe7ba691d5ec14548000e199b5908f048c5b7a1eeeb0c41d4e8d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1938738e5760eaf8236540d6a27ecc3c6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003a1fe467fffffffffffffffffffffffffff5ac5853c7ffffffffffffffffffffffffc4785d50e9d8000000000000000000000058278d80df7ee7ffffffffffffffffffffddeb702ecb8df007ffffffffffffffffffb29bd259eda90a1e1800000000000000009b193af2dc2bbd8c5f17ffffffffffffff9cbbfd35dcb1ca2488b557ffffffffffff82fc62671c793e4c582eb7c80000000001b4fc7e459f5d934ac93dbd5cb7fffffffe36a6e900971539e174f42120d567fffffca771c9e6b84c46d0b93115b3b9c937ffffffc276df65f31c3996e68349f50b0d0, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe68000000000000000000000000000000013ab800000000000000000000000000000109cff7fffffffffffffffffffffffffffa8850c34800000000000000000000000008503bbc655800000000000000000000000d4741050805280000000000000000000024061619017b22a⟩,52,59,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe021 : confirms patch021 z021 indicator .falls=true := by decide +kernel
lemma cell021 : Plane.Sweep system tests (Passed indicator .falls system tests) patch021 patch021 :=
  cell small checked021 rfl rfl probe021
def z022 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x44f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000d2e733880000000000000000000000000002f45bc8a7fffffffffffffffffffffffeff6ddc8957b8000000000000000000000134d87ed9bfc577ffffffffffffffffffffc5dde8dd7fc9a2c7fffffffffffffffffeb89f6ced0d5073aed80000000000000001eece4d8e00990003c617ffffffffffffff49e90dfeef74d57329ec47fffffffffffe06c0d2196ff91852ee971e780000000003f84b324e477771b1c2a207ee57fffffffdf7e3a0aa017a4aa012d8ed0c61a7fffffa0a212ea1cfa995753fbf8afc0e2a38000e13a7864e3527e2f9602d82ad65e9e3f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x192592505395ed1ed8dde90bf5a613ee1
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000379f6327fffffffffffffffffffffffffff8561720f7ffffffffffffffffffffffffc40b2a13e518000000000000000000000055dfa8dd26e8c7ffffffffffffffffffffe0f6fa41f7de4f57ffffffffffffffffffb189c67bf3d2f735c80000000000000000990e37632603a4e51387ffffffffffffffa04fddeca47f0eec8b3e67ffffffffffff80fb29ca2a10d990aa3357480000000001b329a57b9dc971e5342a225967fffffffe3be651fb5c0840713611747efbc7fffffca3e45f5f3108565d3e5b4a54484487ffffff88dfd7669e83bd0c4aabcc85920a4, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe680000000000000000000000000000000131180000000000000000000000000000011012c7fffffffffffffffffffffffffffa8cc35d78000000000000000000000000083d339a70d800000000000000000000000d54da3018b1d800000000000000000000241363dad16bf87⟩,22,25,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe022 : confirms patch022 z022 indicator .falls=true := by decide +kernel
lemma cell022 : Plane.Sweep system tests (Passed indicator .falls system tests) patch022 patch022 :=
  cell small checked022 rfl rfl probe022
def z023 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x45780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000c7f5c938000000000000000000000000000c956a2f17fffffffffffffffffffffffeffc3caaad0e800000000000000000000012ad41ed9a506e7ffffffffffffffffffffd08c6f1df8828167fffffffffffffffffeb6f95267a51d8008180000000000000001e5d4b2528e37167c14e7ffffffffffffff5566fcc3c3e1687d579427fffffffffffe034f30a473ba9acaa3799e280000000003f05f3f2c88b516d0596f913257fffffffe03c0a3c5d6aab4ee96b07e8fd957fffffa061cd6dc3afcec927600c584df4518000e0dafa356c8e084feba7442709fc2178
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1912b172cf5e309d50a4cfd83507608f1
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003522ce37fffffffffffffffffffffffffffae241df57ffffffffffffffffffffffffc3b882af02f8000000000000000000000053964775073c57ffffffffffffffffffffe3edcde0ac00a697ffffffffffffffffffb08ce552771851b3380000000000000000970014786554c7313c57ffffffffffffffa3d6596e7af63644943857ffffffffffff7f065196808d20601f5c20a80000000001b155e934822ee54a8795567ce7fffffffe41278d70a4f8c9c2fbd524bc8de7fffffca06175056e17852253b429835ac657ffffffea120cede20877c58da65bede8bd6, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe68000000000000000000000000000000012798000000000000000000000000000001163067fffffffffffffffffffffffffffa915c42f80000000000000000000000000829b4d82c4800000000000000000000000d61b24bd60678000000000000000000002420beda83e9a2d⟩,65,74,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe023 : confirms patch023 z023 indicator .falls=true := by decide +kernel
lemma cell023 : Plane.Sweep system tests (Passed indicator .falls system tests) patch023 patch023 :=
  cell small checked023 rfl rfl probe023
def z024 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x45f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000bd26c3580000000000000000000000000015b3f047a7ffffffffffffffffffffffff0080d5029e08000000000000000000000120d522607f2ee7ffffffffffffffffffffdae0e338fe38ec57fffffffffffffffffeb5a743ab501e9ef1580000000000000001dcd0b42b0d3f8473fbf7ffffffffffffff60aef196464ad37e212797fffffffffffe00167e0268512c58ac7ed9480000000003e865f7bc922ead26b5a9701c57fffffffe0f85ced0e2731007404713c91737fffffa0230214b774f594b6088753c7c0be8000e07b3c7dcaac7014b6bc95f5d60ebfb8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x18ffd14fc402603d4eab2cb04b3b125fe
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000032a8d577fffffffffffffffffffffffffffd511c4b17ffffffffffffffffffffffffc38278ead828000000000000000000000051483a65a9e0e7ffffffffffffffffffffe6d0d51c90274d87ffffffffffffffffffafa8f2c51fd82164d8000000000000000094e856f9ca9c6f5e4617ffffffffffffffa751e697b4e7fc9b3322f7ffffffffffff7d25ebe848fd48afcabaaf980000000001af75bbb0e81bc2d7048207d9a7fffffffe465f3baddd0b3f0785adfd4aff37fffffc9ce8fec4317fbaa4d84e1091814a27ffffffe6b96c88408e254d537859aa984c2, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe78000000000000000000000000000000011e380000000000000000000000000000011c1877fffffffffffffffffffffffffffa960680880000000000000000000000000816982a6ef800000000000000000000000d6ebb85d3ab4800000000000000000000242e26fecfbd3d4⟩,57,65,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe024 : confirms patch024 z024 indicator .falls=true := by decide +kernel
lemma cell024 : Plane.Sweep system tests (Passed indicator .falls system tests) patch024 patch024 :=
  cell small checked024 rfl rfl probe024
def z025 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x46780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000b27f9198000000000000000000000000001e51abded7ffffffffffffffffffffffff019f690d7d18000000000000000000000116df749be5de27ffffffffffffffffffffe4db877a67e57657fffffffffffffffffeb4a671188f193a9bd80000000000000001d3c4959219727c200067ffffffffffffff6bc0b4f634eb87ac1b3017fffffffffffdfd15abc12b4c64bc3825c9f80000000003e0603d9d27dfce28078c41fb77fffffffe1b32fb21b6c54cd16d9b4c0fd867fffff9fe5ade1848d092351b4153b0d5c978000e01b40b6a2a7ff8242be5377dcc52c3a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x18ecf23fafe66d63d3cf81e2327e4ce58
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003036b2d7ffffffffffffffffffffffffffffa30164d7ffffffffffffffffffffffffc362e6d1c31800000000000000000000004efc7aae9abca7ffffffffffffffffffffe99ed8a8bb610a57ffffffffffffffffffaed6be364783bb6978000000000000000092d1cb8109a7c45f5a47ffffffffffffffaabef428cf4f77ee014c67ffffffffffff7b4d53c2f7c745e0b39015380000000001ad9a83e37cece05aab79302197fffffffe4b9e251a26956522d7470c8f1507fffffc997aefe01f798893f77bf8b88c23e8000000f6e99487540ecebe1f0254b661062, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe780000000000000000000000000000000114f800000000000000000000000000000121e487fffffffffffffffffffffffffffa9ae00c980000000000000000000000000802a115bc7800000000000000000000000d7a8d9b5f8ec800000000000000000000243b9c3344d3eca⟩,7,8,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe025 : confirms patch025 z025 indicator .falls=true := by decide +kernel
lemma cell025 : Plane.Sweep system tests (Passed indicator .falls system tests) patch025 patch025 :=
  cell small checked025 rfl rfl probe025
def z026 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x46f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000a8052c78000000000000000000000000002670992f57ffffffffffffffffffffffff031a08cc76e800000000000000000000010cf6c964a95817ffffffffffffffffffffee7cc0790f6c4df7fffffffffffffffffeb3f40dacb9958b1cd80000000000000001cab2855d76fd16c96ec7ffffffffffffff769c1cb735f7e60fc23d97fffffffffffdfa4baa7a9bd35bb5c66ccd380000000003d84eee3147070112ad8c9d08b7fffffffe26c804ad692927fb845a64bfdac7fffff9fa9cdd20c175ad29872e4d6ecb7738000dfbb085599aab5b92d115f9673f4a594
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x18da1499981315c78b9f37848114daa2f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002dc76fb80000000000000000000000000001d7c19337ffffffffffffffffffffffffc360e9f0667800000000000000000000004caa193326d937ffffffffffffffffffffec598079e525d767ffffffffffffffffffae20dcfe51c4323828000000000000000090abe5fdeb8e789738d7ffffffffffffffae22f5538b8b51f0afcb57ffffffffffff7991772da10b51e850ea20e80000000001aba788d562b09f35ed1e4aa457fffffffe50c776cb705f863de8fe32cefb67fffffc961745fc48341834e745bc51206ff80000009ca16029b3b5543ec8e86d485f942, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe78000000000000000000000000000000010bd8000000000000000000000000000001276ab7fffffffffffffffffffffffffffa9fb3bf4800000000000000000000000007efe8aa737800000000000000000000000d878db4a09f480000000000000000000024491df3350de9f⟩,83,95,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe026 : confirms patch026 z026 indicator .falls=true := by decide +kernel
lemma cell026 : Plane.Sweep system tests (Passed indicator .falls system tests) patch026 patch026 :=
  cell small checked026 rfl rfl probe026
def z027 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x47780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000009dbc1848000000000000000000000000002e12ed5c27ffffffffffffffffffffffff04eb4d5513580000000000000000000001031e9e19011297fffffffffffffffffffff7c51328993330b7fffffffffffffffffeb38d500c97f6f6fc580000000000000001c19c9ed40a766c4c3bf7ffffffffffffff81410b8b38d3ac73b929b7fffffffffffdf7b76a1617e89fcca51d25f80000000003d032e29cd9eaaabbc117dd0637fffffffe3244c9fada341cf30b40909390f7fffff9f6f5edfd714968dbbe09f1efeeb998000df5a94cd508cc7bade596f092b6aa898
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x18c738b309dddfc447107729a766ef95f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002b6017480000000000000000000000000003efd6c227ffffffffffffffffffffffffc3765c43b47800000000000000000000004a57fe18940ad7ffffffffffffffffffffeeffa3dc658aae87ffffffffffffffffffad8018a47ca95a428800000000000000008e81742d1787c923f2f7ffffffffffffffb17a5a208d9ceac38af327ffffffffffff77e5a989cc2b8a803c652c080000000001a9ae3d23a7cdf42736f046e987fffffffe55ebfe85bbddb2df6419a104c277fffffc92bdf075347270a4b220383ae9a6e800000050ab4c1e18eda462fd4767f13b581, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe880000000000000000000000000000000102d80000000000000000000000000000012cc4b7fffffffffffffffffffffffffffaa49f9a4800000000000000000000000007dd31c76b9800000000000000000000000d945315ad2c68000000000000000000002456ac507271fc5⟩,41,47,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe027 : confirms patch027 z027 indicator .falls=true := by decide +kernel
lemma cell027 : Plane.Sweep system tests (Passed indicator .falls system tests) patch027 patch027 :=
  cell small checked027 rfl rfl probe027
def z028 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x47f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000093a8690800000000000000000000000000353b111737ffffffffffffffffffffffff070de925c0080000000000000000000000f95a3a8f2fb8980000000000000000000000b522f3572b7917fffffffffffffffffeb36f737fabac34fa980000000000000001b884e9cae54ed1473f07ffffffffffffff8baf708d708a4669a59c37fffffffffffdf557da07af01ac64dc0030580000000003c80cefc26cfcb4b2fe43b65477fffffffe3da92c15f4a1006f358b33016ff7fffff9f365e0067d42854ac66c3c5518c4a8000def9e78d5fa55a79690ff82ee7a8dee3
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x18b45ee01cae6b8d716f810fed42664cf
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002901c4180000000000000000000000000005eba63bf7ffffffffffffffffffffffffc3a20669fee8000000000000000000000048070bb3f1e557fffffffffffffffffffff1914a9f11bbf2a7ffffffffffffffffffacf3cc74db3e52726800000000000000008c530747ffdc27d9e7b7ffffffffffffffb4c50b7944f67ce4f410d7ffffffffffff7649a63b224dc0440428c3880000000001a7aee3b4b789ec062ab7334ec7fffffffe5b0bb2ec732b12d0cdb9cf01b767fffffc8f6ee4c777f5a0cfc837d6735aec7800000013acd8f072560d1f788e7f71b77ad, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe8800000000000000000000000000000000f9f800000000000000000000000000000131f337fffffffffffffffffffffffffffaa9a306c800000000000000000000000007ca7c4eb6b800000000000000000000000da0dd051bc0d80000000000000000000024644719c1c894a⟩,27,31,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe028 : confirms patch028 z028 indicator .falls=true := by decide +kernel
lemma cell028 : Plane.Sweep system tests (Passed indicator .falls system tests) patch028 patch028 :=
  cell small checked028 rfl rfl probe028
def z029 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x48780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000089cdc6b8000000000000000000000000003beb9b75f7ffffffffffffffffffffffff097caa405a580000000000000000000000efacb21e5037c800000000000000000000094dafdd190aeff7fffffffffffffffffeb397b8dc69a78510780000000000000001af6d5ac8fc5eb8c584d7ffffffffffffff95e746ce10c4c90f58b317fffffffffffdf32be98d0d584a5aceabde080000000003bfdde641dc38c1dbb72bc22ec7fffffffe48f50e82e6fda50e7437d7a22c77fffff9efec82589c92655649bf50ecca2198000de99020252ebde1da7047f7cba6f6f62
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x18a1877373dffb3a32a1e6ee251cc04e8
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000026ad77c80000000000000000000000000007cba1e9c7ffffffffffffffffffffffffc3e2b59b5958000000000000000000000045b8184df49a57fffffffffffffffffffff40e84560578bcd7ffffffffffffffffffac7b5407d4c5dd9d6800000000000000008a212c10dbd971f3d837ffffffffffffffb802f5bab9cd5210558c27ffffffffffff74bd27f7ec9722e8faada2180000000001a5a9be85bd9403ebcd82e841d7fffffffe60268bd17d64533ead32252c4197fffffc8c2a1839fcc161bd476664dca786c7ffffffe652a58f8fef15a35d816510e8c41, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe8800000000000000000000000000000000f13800000000000000000000000000000136f6e7fffffffffffffffffffffffffffaaebd71c800000000000000000000000007b7c81c74c800000000000000000000000dad2ac0d28fd8000000000000000000002471ee1e93985ff⟩,20,23,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe029 : confirms patch029 z029 indicator .falls=true := by decide +kernel
lemma cell029 : Plane.Sweep system tests (Passed indicator .falls system tests) patch029 patch029 :=
  cell small checked029 rfl rfl probe029
end PL01.Family.TwoQuery.Slate.Profit.Beta
