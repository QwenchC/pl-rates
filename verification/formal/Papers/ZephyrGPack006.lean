import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z060 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x27c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffe713b7ffffffffffffffffffffffffffffade5c0f800000000000000000000000000d1631613d80000000000000000000000001a1b14b923e7fffffffffffffffffffffc94db0b73313b78000000000000000000048235b9b0e324208800000000000000000810073f3aab2b682f27ffffffffffffffdf7a45440d978df2dc8bc80000000000000b7d25a077e568aafa018de800000000009b10311819617eff93aa8c8bf7fffffffeb3d6e08fec094418c7424c554f37fffffdd4f2a0bdd7d8ece6a86063dec3f6e8000f4798e2c29d56f2310eed87dcb1a4bb6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d3e6416668033086a308b62186575e8a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff93e67ffffffffffffffffffffffffffffedafc958000000000000000000000000003534936ae7fffffffffffffffffffffffffd164d90c227ffffffffffffffffffffff22cd14d6a86328000000000000000000015f63eec16dd12ca8000000000000000001e33bfc5554c0c27987fffffffffffffff5d684983f916d1e7ad65800000000000007791986ee8dd8163784ed2800000000003840be4488fd1bc138a207a1e7ffffffff3ea00845361542081200c98c6e87fffffeddb2da9620116985a7b4fbe0a307d7ffffffd61b3f584da1f80b0d59499294c9c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001c77ffffffffffffffffffffffffffffffe457d7ffffffffffffffffffffffffffff53850468000000000000000000000000032bf883b3e80000000000000000000000048805e2b6fb480000000000000000000021791940da1b329⟩,85,89,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe060 : confirms patch060 z060 indicator .falls=true := by decide +kernel
lemma cell060 : Plane.Sweep system tests (Passed indicator .falls system tests) patch060 patch060 :=
  cell small checked060 rfl rfl probe060
def z061 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x28000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffe8a5e7ffffffffffffffffffffffffffffacc41e1800000000000000000000000000cdd5ab163800000000000000000000000022373addef47fffffffffffffffffffffc95ea987e156b480000000000000000000466e09f97b6f002180000000000000000082f37087fd38b20f467ffffffffffffffdfab035e8ec4721107ab380000000000000adb028816f79b76465e247800000000009b3ce1172d887e63aef2ef5d47fffffffeb5a854cd561b9be696e115f92c87fffffdd25c1fdcdd23a766cbc5680275d818000f456c89d5574c773add2a99a31b825d6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d36715672968809c26fbf73f2ae1f47b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff99b57ffffffffffffffffffffffffffffed5fe53800000000000000000000000000346c0e4357ffffffffffffffffffffffffff26a339ebf7ffffffffffffffffffffff22b0ff928f939800000000000000000001588964ec277787e8000000000000000001ecda596f4a9268e8b7fffffffffffffff5e185ad2fc21bf1d187e8000000000000074678b049f751a6f9538438000000000038601d9a534174503292231a67ffffffff3f4a642e5e40dde08440ae87e7b7fffffedc30c567c639f4c0109e142cf28937ffffffcb319b561ec32da0c0bdb70212a32, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001c57ffffffffffffffffffffffffffffffe4e697ffffffffffffffffffffffffffff53183f680000000000000000000000000329afddcc180000000000000000000000048e083924871800000000000000000000217da43acf1454a⟩,21,22,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe061 : confirms patch061 z061 indicator .falls=true := by decide +kernel
lemma cell061 : Plane.Sweep system tests (Passed indicator .falls system tests) patch061 patch061 :=
  cell small checked061 rfl rfl probe061
def z062 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x28400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffea3467ffffffffffffffffffffffffffffabb53fa800000000000000000000000000ca3c3579b80000000000000000000000002a2f9df3aee7fffffffffffffffffffffc9742824cd07858000000000000000000044b95243084618fc80000000000000000084da79e680963a6ae87ffffffffffffffdfdc7a5a0bcd6bba1ccb280000000000000a39d4f64b06662306afd7c800000000009b670a73b934273802ec44b007fffffffeb77a4b4fd416bb1a448e20ae2e07fffffdcfc94267e5a7d26bc44f217fa93e28000f433d9c38d092bdea7860e68bfba2d8c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d2e7746073c44b6a77f580dd7b1efccf
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff9f787ffffffffffffffffffffffffffffed13f3e80000000000000000000000000033a11dd118000000000000000000000000012f4d563be7ffffffffffffffffffffff22a3367ceea1a80000000000000000000151b37f73cec904d8000000000000000001f653446bd4b8740477fffffffffffffff5ec978b8386ed98e73d580000000000000714133866113c7744f19ea80000000000387f65d5da4b1c03a4589f3c37ffffffff3ff5a8fb6950e1026d26c2766c17fffffedab0057c9d8a6e9034c4142bc7ff880000002671e93aeaaa102dbf9a4b7a3e0e5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001c37ffffffffffffffffffffffffffffffe57507ffffffffffffffffffffffffffff52adff7800000000000000000000000003274d64764800000000000000000000000493e66a692d58000000000000000000002182352fcfc5e81⟩,62,65,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe062 : confirms patch062 z062 indicator .falls=true := by decide +kernel
lemma cell062 : Plane.Sweep system tests (Passed indicator .falls system tests) patch062 patch062 :=
  cell small checked062 rfl rfl probe062
def z063 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x28800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffebbf07ffffffffffffffffffffffffffffaab8f7e800000000000000000000000000c69782b6a80000000000000000000000003203c9952a17fffffffffffffffffffffc98e184f20e6e1800000000000000000004305585546f3d3df80000000000000000086b594c288a342c1ab7ffffffffffffffe00ea5bc2a4c0a5a77eb880000000000000999a07c465f0cf5e9fde23800000000009b8eb10b00939facd8a25a1467fffffffeb94cbc8946b64441c0931653d847fffffdcd3a095beb7f585049211ae5a76b48000f410c1d90f4ec674f6843df8303ad093
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d2675f941bc5a4cafad951673f03edfc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffa5337ffffffffffffffffffffffffffffecccfc580000000000000000000000000032d13dbb88000000000000000000000000032fd1eccf27ffffffffffffffffffffff22af113fcb2998000000000000000000014ad32add101a8318000000000000000001ff8a65fb635dd9aec7fffffffffffffff5f82bec8dd2308dd4975800000000000006e1d9802a529daddfccb1a80000000000389ca39b7409bca8f02c81d497ffffffff40a05684a67503bb44c18e5994b7fffffed9309b7f1521670a4fbe4e405ed577ffffffc4db2eaedf3c7e4c78f2a3da7b9ee, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001c17ffffffffffffffffffffffffffffffe60277ffffffffffffffffffffffffffff5245785800000000000000000000000003251632703800000000000000000000000499f7b522ce68000000000000000000002186cc1d3724710⟩,41,43,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe063 : confirms patch063 z063 indicator .falls=true := by decide +kernel
lemma cell063 : Plane.Sweep system tests (Passed indicator .falls system tests) patch063 patch063 :=
  cell small checked063 rfl rfl probe063
def z064 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x28c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffed4557ffffffffffffffffffffffffffffa9cf162800000000000000000000000000c2e85e3d6800000000000000000000000039b35159d157fffffffffffffffffffffc9ac6588cec8f88000000000000000000041523f6ad3280a298000000000000000008884c6c83eff81733c7ffffffffffffffe041810c81e509de82f44800000000000008fa6894dc410e7f8e7b283800000000009bb3d8c85fdde959a231236ec7fffffffebb1fa0f73bbcd23c33374db5f787fffffdcaae75a6d82b95a8e3c76a902ffcd8000f3ed81182a58beff01932893787acab3
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d1e6d8438b7fbd1c66a3c257b5838871
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffaade7ffffffffffffffffffffffffffffec89e5d80000000000000000000000000031ff500b3800000000000000000000000005286e23bb37ffffffffffffffffffffff22c8a6b0f2f4680000000000000000000143f89727fbddef68000000000000000002089c27e990cc0a0597fffffffffffffff603cec59331c837201ca800000000000006afdd18f8d726e3b736ba98000000000038b9ccda49323ac09e5763a727ffffffff414be976fabe9bb00170705559e7fffffed7b28848f95657f846565516e7b767ffffffc9ec585803cbc7e65e4481246ed78, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001bf7ffffffffffffffffffffffffffffffe68f97ffffffffffffffffffffffffffff51df72b80000000000000000000000000322c51ed4b80000000000000000000000049fe49f7c57f800000000000000000000218b68fa6e2bf21⟩,81,85,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe064 : confirms patch064 z064 indicator .falls=true := by decide +kernel
lemma cell064 : Plane.Sweep system tests (Passed indicator .falls system tests) patch064 patch064 :=
  cell small checked064 rfl rfl probe064
def z065 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x29000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffeec747ffffffffffffffffffffffffffffa8f7666800000000000000000000000000bf2f9154b8000000000000000000000000413dd0c0c3a7fffffffffffffffffffffc9cefb1907dded800000000000000000003fa02a196a27c2f08000000000000000008a481698279432a6cd7ffffffffffffffe07507d4f8c1c0a8b2aef8000000000000085c30a48b803e5a493dab4800000000009bd685a4f1ea543bcb397adee7fffffffebcf2f12317b5e9d671d9c0cebf17fffffdc82688279c1955da0505f725d33ae8000f3ca17bb3aa0ed244b92a4c709ead187
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d165dfafbc20c4bbdcb8b9ff7b56338d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffb07d7ffffffffffffffffffffffffffffec4b00d800000000000000000000000000312a9c86980000000000000000000000000718e825afa7ffffffffffffffffffffff22f38c5e0c69f8000000000000000000013d1f18c92579d828000000000000000002117f25193fbcd26d77fffffffffffffff60fa538774bce462c8a98000000000000067e19686d7d06952e3d6cb8000000000038d63c09d2c32397df0c25a307ffffffff41f7e0ac13bfc593e4fcf229b7c7fffffed635cc8b98c091835a960d90ed1107ffffffd4d4111083d708156977734e4523a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001be7ffffffffffffffffffffffffffffffe71c17ffffffffffffffffffffffffffff517ba9380000000000000000000000000320712cb508000000000000000000000004a5ca28879c480000000000000000000021900bc2f55e14c⟩,20,21,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe065 : confirms patch065 z065 indicator .falls=true := by decide +kernel
lemma cell065 : Plane.Sweep system tests (Passed indicator .falls system tests) patch065 patch065 :=
  cell small checked065 rfl rfl probe065
def z066 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x29400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffff04487ffffffffffffffffffffffffffffa831b20800000000000000000000000000bb6de2f90800000000000000000000000048a2eb1a89f7fffffffffffffffffffffc9f5c410a8cfeb800000000000000000003def3a502680e4de8000000000000000008bff8bc2983b7e34747ffffffffffffffe0a935a21e58cd7720e9c800000000000007befbf98af1072fafa42ef800000000009bf6bba736f7114052ab691b37fffffffebec6a5a23eabf82598fbcd838e87fffffdc5a241ae4677478700a95bc0f0a5f8000f3a685fcaa19056973fdc55e5d017298
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d0e477192fbb3714c440d8244d81605c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffb60d7ffffffffffffffffffffffffffffec1042b800000000000000000000000000305350f78800000000000000000000000009012629ce17ffffffffffffffffffffff232f76ddd9b538000000000000000000013647381f259671c80000000000000000021a337178b642e6b397fffffffffffffff61bae1b7b9ca7c83a5f38000000000000064c8f565fe04b3165170328000000000038f1f28b77f0a43e5e616acf07ffffffff42a43a7ef2a9d470f7d564ecea87fffffed4ba68fb7d490585e67b9f2e8b90b7ffffffe5d91d62d54fd43c1990e7c02bc41, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001bc7ffffffffffffffffffffffffffffffe7a817ffffffffffffffffffffffffffff511a19f8000000000000000000000000031e1a533cd8000000000000000000000004aba82f727be8000000000000000000002194b471660732a⟩,79,83,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe066 : confirms patch066 z066 indicator .falls=true := by decide +kernel
lemma cell066 : Plane.Sweep system tests (Passed indicator .falls system tests) patch066 patch066 :=
  cell small checked066 rfl rfl probe066
def z067 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x29800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffff1bce7ffffffffffffffffffffffffffffa77dbf8800000000000000000000000000b7a417bd780000000000000000000000004fe24b7194f7fffffffffffffffffffffca20ab4e9900a1800000000000000000003c3f9155deebcd358000000000000000008dab2ec3248524262d7ffffffffffffffe0de0603848161da8b37b80000000000000722cdcbd79654867351992800000000009c147ee2bba4fbfe08f98e01d7fffffffec09ab7163bd2f2aa63e88b137837fffffdc321a2fc1d5cd184eb6845b4bc0d48000f382cc16ef3d461b4b772acb25c57bc3
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d0629fbfeb21a73d5d0b11a7234ad160
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffbb8f7ffffffffffffffffffffffffffffebd9a018000000000000000000000000002f799aae180000000000000000000000000ae1103a4517ffffffffffffffffffffff237c19d24e8618000000000000000000012f717b1d5656e75800000000000000000222b9252c9007fbe4c7fffffffffffffff627e8448f6c525328f918000000000000061b3fc395bda4f60bb8bca80000000000390cf1ca8ec37db0e357fe9e77ffffffff4350f5552999a6bc8092d39443f7fffffed3405e477c6271e2d19d9709ab5687fffffffd45ba492361c06a64ae5d7947178, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001ba7ffffffffffffffffffffffffffffffe83377ffffffffffffffffffffffffffff50bac328000000000000000000000000031bc088d148000000000000000000000004b17e91fbe5280000000000000000000021996300777e08c⟩,39,41,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe067 : confirms patch067 z067 indicator .falls=true := by decide +kernel
lemma cell067 : Plane.Sweep system tests (Passed indicator .falls system tests) patch067 patch067 :=
  cell small checked067 rfl rfl probe067
def z068 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x29c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffff33027ffffffffffffffffffffffffffffa6db52d800000000000000000000000000b3d2f1ae7800000000000000000000000056fba4718b67fffffffffffffffffffffca4f9b841c3795800000000000000000003a914fc7a7f107e98000000000000000008f4b08fbfe8d4215477ffffffffffffffe113748c16cce237bf2c180000000000000687a93d44888e8f95571d3800000000009c2fd377c02f911b230d17e4d7fffffffec26f1e2ce828435ba1bf14be50b7fffffdc0a4acc3b63f323b8ff23ccc6d1408000f35eea448c28a91c522a6efc6a51a3ff
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1cfe05ae36fd526915caac81f2b3187d1
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffc1007ffffffffffffffffffffffffffffeba70d18000000000000000000000000002e9da679280000000000000000000000000cb890302f47ffffffffffffffffffffff23d927f7930d5800000000000000000001289e65437d718b680000000000000000022b105c875429540107fffffffffffffff63452895b91f8a945567800000000000005ea2b89abaeadb30e114028000000000039273b3caa24ce1c894c0ef447ffffffff43fe0f9f58869612e2f9937611e7fffffed1c7ad18872573cd62b01c34edde280000001b67d546c9aa7346c6842b4dab3e3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001b87ffffffffffffffffffffffffffffffe8be47ffffffffffffffffffffffffffff505da2d8000000000000000000000000031963c304c8000000000000000000000004b74d2c5c50f800000000000000000000219e176b0461b90⟩,77,81,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe068 : confirms patch068 z068 indicator .falls=true := by decide +kernel
lemma cell068 : Plane.Sweep system tests (Passed indicator .falls system tests) patch068 patch068 :=
  cell small checked068 rfl rfl probe068
def z069 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2a000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffff49e17ffffffffffffffffffffffffffffa64a2d3800000000000000000000000000affb3035280000000000000000000000005deeb04d7687fffffffffffffffffffffca827f39161a558000000000000000000038e4959777e40e9980000000000000000090df24b14dd70c7b047ffffffffffffffe1497cd27022ef8e28f7c800000000000005ed91598c8cfdab6d20ec3800000000009c48bd92dfe7e458193b8f5a27fffffffec443d3a09008bf62eb1fff851527fffffdbe2b5fa90eb2d4c7ab0c3939e3e6f8000f33ae0c00daa9f689f80d0822139af81
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1cf5da9c2b6065c3aa919f46cfc290722
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffc6607ffffffffffffffffffffffffffffeb787cf8000000000000000000000000002dbfa09fc80000000000000000000000000e8791af3b97ffffffffffffffffffffff24465332c71e280000000000000000000121ce7795d86b0a580000000000000000023339380180c2f6c487fffffffffffffff640ebbf4cfefc89d8b4c800000000000005b9537afc57fcd3f698052800000000003940d061f0067ef7783ddcee47ffffffff44ab87d9b1b17895a0d7e3c1c177fffffed0505611739de8eab12fc04e4b12e8000000409148d170e73084972130e1f7e78, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001b67ffffffffffffffffffffffffffffffe94887ffffffffffffffffffffffffffff5002b728000000000000000000000000031703f68a38000000000000000000000004bd13d92c7e880000000000000000000021a2d1ac107c708⟩,19,20,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe069 : confirms patch069 z069 indicator .falls=true := by decide +kernel
lemma cell069 : Plane.Sweep system tests (Passed indicator .falls system tests) patch069 patch069 :=
  cell small checked069 rfl rfl probe069
end PL01.Family.TwoQuery.Slate.Profit.Gamma
