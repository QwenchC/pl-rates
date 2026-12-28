import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z030 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x20400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffb7e877fffffffffffffffffffffffffffff2f25c180000000000000000000000000115f3b8c3b7fffffffffffffffffffffffef3d7ba9d87e7fffffffffffffffffffffd0d49bd695fe5780000000000000000000796986385483247c8000000000000000003123abd6218d5266a77ffffffffffffffdb6a190e8804f7057134e80000000000001fe829fad19f92b511440538000000000090fc6dffb080396b1f6f1db627fffffffe7ed0c17780de65cebbbd815befa7fffffe2914aa08b6d09c911faaad8cbc5478000f83d58f65d68e9f9a3a93fbb6a3bb37e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e1e0551e5c13ac6b2bcc07ccc58ad678
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffffeeb2b7fffffffffffffffffffffffffffffef16bb80000000000000000000000000042f32b58a7ffffffffffffffffffffffffb4ad10614907ffffffffffffffffffffff4bcfe3fc6af2e8000000000000000000021f3eabbd57cf59d80000000000000000006f93a3584325477567fffffffffffffff5094a0d90b8b2c8d4fb180000000000000db07229ee279339b574dcb80000000000331c03c16d6a7605a97d8d53e7ffffffff2b891c8ba75a1433bd5dfe0709e7ffffff0d4b65d3870ccb1b96165039855ee7fffffffa1ea4e18cadafcbc6ef55c2f614d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e67ffffffffffffffffffffffffffffffd2e417ffffffffffffffffffffffffffff64776cb8000000000000000000000000036d56821268000000000000000000000003ca5e23df83380000000000000000000020fc17fea722245⟩,32,33,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe030 : confirms patch030 z030 indicator .falls=true := by decide +kernel
lemma cell030 : Plane.Sweep system tests (Passed indicator .falls system tests) patch030 patch030 :=
  cell small checked030 rfl rfl probe030
def z031 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x20800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffb940c7ffffffffffffffffffffffffffffef994ac8000000000000000000000000011551aa0e47fffffffffffffffffffffffefeb0343c2527fffffffffffffffffffffd040d25dbb7f168000000000000000000077edd7dff5e061aa80000000000000000034706051227ec21a997ffffffffffffffdb7d2523ddb29b53b87d880000000000001f316b925355181ec13aa7b80000000000917aa10b0be039d33d501ee527fffffffe808474c4cf7bda70144a91bbaea7fffffe2613feffd99e75d38bb7c40224ae98000f81fd2371bcee87f3604569365f5fae1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e1712c6c5ecef1cd0dbf605e865af39e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffffeefca7fffffffffffffffffffffffffffffe2367f80000000000000000000000000042e6251567ffffffffffffffffffffffffb747424507f7ffffffffffffffffffffff492d5de3e42a880000000000000000000219a8ed9b0529cff80000000000000000007e634dc2c22e252977fffffffffffffff50ba70374b478f0fd30d80000000000000d79f387cb85dbe8c909552800000000003353e5e47f5e657d77f27c15f7ffffffff2c23a8b18c4c2690a7e177fa0a67ffffff0ba3127f223e079b36f39a41b97a78000000029605f8dd7406511bc7bb482bb5e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e67ffffffffffffffffffffffffffffffd37c97ffffffffffffffffffffffffffff63c48f18000000000000000000000000036b45e717c8000000000000000000000003d0f8f62330880000000000000000000020ffe5aa33ca297⟩,63,65,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe031 : confirms patch031 z031 indicator .falls=true := by decide +kernel
lemma cell031 : Plane.Sweep system tests (Passed indicator .falls system tests) patch031 patch031 :=
  cell small checked031 rfl rfl probe031
def z032 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x20c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffbaa137ffffffffffffffffffffffffffffec508e6800000000000000000000000001148b211387ffffffffffffffffffffffff0981a24e9b17fffffffffffffffffffffcfb320bf24262c80000000000000000000766da39dddd6076580000000000000000037b2a3169770fa56db7ffffffffffffffdb916c088cc15d488c0a480000000000001e7b0f7ae7dbb5e32f233748000000000091f5f9df5abd73c6de9483c8e7fffffffe82399e638b474489f0bcfe586007fffffe2316bcd5559272ae067eb5053a84c8000f8021b886cb3aecf6e793704ef36aa4c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e10168bf0a0029057522555704e42774
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffffef4897fffffffffffffffffffffffffffffd58dd080000000000000000000000000042d06f8f87ffffffffffffffffffffffffb9e0cc036507ffffffffffffffffffffff46a1df3e646a280000000000000000000213feed171ab335280000000000000000008d0c80038e7d67e787fffffffffffffff50e590b9d1a3730fb57280000000000000d4381e3200fc01be5a111280000000000338afc63af561ef1f58987ffb7ffffffff2cbee5ab63d52377daa7d4f07647ffffff09fbf4ddb666c7087c4475e073e88800000011652e71584f8347db832dc952baf, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e57ffffffffffffffffffffffffffffffd41507ffffffffffffffffffffffffffff631418a800000000000000000000000003693150b6a8000000000000000000000003d78d37299288000000000000000000002103b9f0541e839⟩,31,32,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe032 : confirms patch032 z032 indicator .falls=true := by decide +kernel
lemma cell032 : Plane.Sweep system tests (Passed indicator .falls system tests) patch032 patch032 :=
  cell small checked032 rfl rfl probe032
def z033 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x21000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffbc0967ffffffffffffffffffffffffffffe91886780000000000000000000000000113a0d38bf7ffffffffffffffffffffffff144a9b976447fffffffffffffffffffffcf2b829e62a0f78000000000000000000074e91a1ff43f51888000000000000000003aea55279157f2f6837ffffffffffffffdba6e9cc16a9da486945080000000000001dc51bd0c78dd3d724bc50380000000000926e7a122064b6e56d2fe46857fffffffe83f035c76943d5ae039f3a601c07fffffe201ce66d40712fee9551c02c9bdc28000f7e43520f53448e751605fdd6fbf3d44
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e0910b57f82321890f4937dc059a49fd
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffffef9667fffffffffffffffffffffffffffffc91e1f80000000000000000000000000042b2323587ffffffffffffffffffffffffbc795843c1f7ffffffffffffffffffffff442d5c722118a8000000000000000000020e416611711460b80000000000000000009b8ebb130db2c1ee57fffffffffffffff5115f17e2bfae164277680000000000000d0d1edf0aac9168149b3e88000000000033c1482865c9137b51b64e62b7ffffffff2d5ad19d181277d3b455d429fb27ffffff08560e401184c7e8e04c9c45e868b800000026f05ea6939e14a8bf18da656914c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e57ffffffffffffffffffffffffffffffd4ad67ffffffffffffffffffffffffffff62660948000000000000000000000000036718af0778000000000000000000000003de1abf6911d800000000000000000000210794cc5ac5f77⟩,61,63,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe033 : confirms patch033 z033 indicator .falls=true := by decide +kernel
lemma cell033 : Plane.Sweep system tests (Passed indicator .falls system tests) patch033 patch033 :=
  cell small checked033 rfl rfl probe033
def z034 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x21400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffbd78d7ffffffffffffffffffffffffffffe5f18ca80000000000000000000000000112937b2b17ffffffffffffffffffffffff1f09be064b27fffffffffffffffffffffcea9f2d5d9e2a78000000000000000000073606bee161cfc548000000000000000003e1758d961038630da7ffffffffffffffdbbd9a729d1f56ed21e6380000000000001d0f969c5ba89d6cb5224648000000000092e423512978f6e5ae9db8c597fffffffe85a832690380763adf2cd7514247fffffe1d267e9a9c4237d0367113f79f2108000f7c61f37882674179c37a9ef1ce87f61
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e020157934225953d2717391058e897d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffffefe617fffffffffffffffffffffffffffffbce8ca800000000000000000000000000428b957877ffffffffffffffffffffffffbf1093492977ffffffffffffffffffffff41cfc6a9442bc80000000000000000000208711439ab328348000000000000000000a9e985dece2baec967fffffffffffffff514b814c6508c9fb0c6d80000000000000cd6cc18e8e7192d27639238000000000033f6ca2e7e4f965164a68cf517ffffffff2df76ab5a74bd6aa364e09734347ffffff06b15ff0c52c4a58321894af876a0800000043a2561b2b71bcb1a980301bcfc10, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e57ffffffffffffffffffffffffffffffd54597ffffffffffffffffffffffffffff61ba61080000000000000000000000000364fbf0a558000000000000000000000003e4a1651e024800000000000000000000210b7639bf9eb67⟩,30,31,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe034 : confirms patch034 z034 indicator .falls=true := by decide +kernel
lemma cell034 : Plane.Sweep system tests (Passed indicator .falls system tests) patch034 patch034 :=
  cell small checked034 rfl rfl probe034
def z035 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x21800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffbeef07ffffffffffffffffffffffffffffe2dbf538000000000000000000000000011163d560a7ffffffffffffffffffffffff29bdaedefde7fffffffffffffffffffffce2e6b7ad197fb8000000000000000000071d3c963dc5aca69800000000000000000413991d476f82039ce7ffffffffffffffdbd579f5617306a11957880000000000001c5a85d206abcc31086f298800000000009356f7623c46c1e89e6ec36847fffffffe87618bc6217c7c99e42dbf120917fffffe1a33881f6162a5f612cae530dd1318000f7a7da032507b307af9a6a5e00c76e0d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1dfae88653133e12f73229740628053cd
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff037c7fffffffffffffffffffffffffffffb0f0c8800000000000000000000000000425b9b2017ffffffffffffffffffffffffc1a725b92487ffffffffffffffffffffff3f8c6acba10da80000000000000000000202868fde79ea66b8000000000000000000b8182596f354390207fffffffffffffff5188c6f9d629e0bca47480000000000000ca0711e19d65bbc0113eef80000000000342ae8ad6882b05359a43c7f27ffffffff2e945291789abc2d570b5efeed47ffffff050deb5d04050b4a20d65f41e967980000000765e11760e705d3d2bd286a38117, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e47ffffffffffffffffffffffffffffffd5dd87ffffffffffffffffffffffffffff6110f6d80000000000000000000000000362f24cac58000000000000000000000003eb396bd7490800000000000000000000210f5e2ebc7581c⟩,89,92,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe035 : confirms patch035 z035 indicator .falls=true := by decide +kernel
lemma cell035 : Plane.Sweep system tests (Passed indicator .falls system tests) patch035 patch035 :=
  cell small checked035 rfl rfl probe035
def z036 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x21c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffc06b97ffffffffffffffffffffffffffffdfd80e88000000000000000000000000011012a31b17ffffffffffffffffffffffff34651add35a7fffffffffffffffffffffcdb8e5e19f9f7a80000000000000000000704362aa838da3918000000000000000004450e5131829d98e147ffffffffffffffdbee8443438327b9f2d2380000000000001ba5ef51ef354700108d6148000000000093c6f822c83e2e614c151fedf7fffffffe891c3961ff9c1617b2d71d804dc7fffffe174405ac8927a4f38a3d63e7b5dc08000f78965baf6ed07640625e6bfcfecb091
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1df3c655ec2c2af15e890ec20e2d1a6e3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff08b07fffffffffffffffffffffffffffffa536238000000000000000000000000004223866017ffffffffffffffffffffffffc43bbb59f167ffffffffffffffffffffff3d6018c9211c7800000000000000000001fc8a757464d93268000000000000000000c61dc09b7715163287fffffffffffffff51cb3b98a9ddae8cbb3a80000000000000c6a29ac52035cacd7d88d780000000000345e35bd7c37696e40a614db97ffffffff2f31dc521db6a4d2f6c14fa71407ffffff036bb1919704963e15daee54bf6a07ffffffcdc494c1c019e30ce5c302f36acdf, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e37ffffffffffffffffffffffffffffffd67547ffffffffffffffffffffffffffff6069ef680000000000000000000000000360e5af2b68000000000000000000000003f1cbf11965280000000000000000000021134cad9e639e1⟩,88,91,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe036 : confirms patch036 z036 indicator .falls=true := by decide +kernel
lemma cell036 : Plane.Sweep system tests (Passed indicator .falls system tests) patch036 patch036 :=
  cell small checked036 rfl rfl probe036
def z037 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x22000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffc1edf7ffffffffffffffffffffffffffffdce621a8000000000000000000000000010ea0a889a7ffffffffffffffffffffffff3efeb65672e7fffffffffffffffffffffcd495aa1e5297d800000000000000000006eaf67b2f54cfc7e800000000000000000475d38dfe88307dca77ffffffffffffffdc08b5414025f4895770080000000000001af1d8e7cd5628f16301f408000000000094342787949d2b2543fc1047e7fffffffe8ad832c595a9e3a0270bd5b6af97fffffe1457f9e2190ee241a31b849cdb9098000f76ac29653735a26bec09a7a9e1274e7
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1dec9ada91464a9b7af36019b74c7e8d4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff0df47fffffffffffffffffffffffffffff99b59e80000000000000000000000000041e5eb3b57ffffffffffffffffffffffffc6cc24c0d0e7ffffffffffffffffffffff3b437e7a79471800000000000000000001f68e2f2540a56d78000000000000000000d403d557ae4a38d1c7fffffffffffffff520d5e57563443ca3dae80000000000000c342ad2bf0a29ae49e1b3e800000000003491f9e390068b92cf004725e7ffffffff2fd0ce02b1259f9d370d3e2db777ffffff01cab3d6afcd654d5afee22b33c51800000061f28d6a9b7186a56f67e30550d4a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e37ffffffffffffffffffffffffffffffd70d47ffffffffffffffffffffffffffff5fc5a3a8000000000000000000000000035ea52545e8000000000000000000000003f824c13ef85800000000000000000000211741b02113747⟩,86,89,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe037 : confirms patch037 z037 indicator .falls=true := by decide +kernel
lemma cell037 : Plane.Sweep system tests (Passed indicator .falls system tests) patch037 patch037 :=
  cell small checked037 rfl rfl probe037
def z038 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x22400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffc375a7ffffffffffffffffffffffffffffda0671d8000000000000000000000000010d0eacdf07ffffffffffffffffffffffff49893d5952e7fffffffffffffffffffffccdfc19ade2510800000000000000000006d18082ff3bf58d48000000000000000004a5e74d44c239e3bf77ffffffffffffffdc2408caef00c20fba26980000000000001a3e484aba5e73df9dd74ce80000000000949e879c6e5411e642384b9ad7fffffffe8c956f7fdc636a5776e1de128317fffffe116f674f2e7b10a4ad7f47090843a8000f74bf0ccb9b09b4a67866add3136a8e8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1de566287a1ddb685fbe81edd8ee0b02e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff13567fffffffffffffffffffffffffffff8e7891800000000000000000000000000419e2de677ffffffffffffffffffffffffc95be0ca5e47ffffffffffffffffffffff3944c26a62a2b800000000000000000001f0713ae2c88c1008000000000000000000e1b6c67ebebec39257fffffffffffffff5259e2c85a3a0ae6a33180000000000000bfe0eabe66ec0959290d2d8000000000034c3ae809d3dd55f1bc927e4d7ffffffff306f9c7ca1c642fd2a372fd16477ffffff002af3af86ac9d1bf1cd2dbd629ca800000032ace532634dda1c4c39acc1e50b2, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e27ffffffffffffffffffffffffffffffd7a4a7ffffffffffffffffffffffffffff5f236408000000000000000000000000035c91748ca8000000000000000000000003feaa7645a08800000000000000000000211b3d27bc8d53f⟩,85,88,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe038 : confirms patch038 z038 indicator .falls=true := by decide +kernel
lemma cell038 : Plane.Sweep system tests (Passed indicator .falls system tests) patch038 patch038 :=
  cell small checked038 rfl rfl probe038
def z039 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x22800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffc50257ffffffffffffffffffffffffffffd7393cf8000000000000000000000000010b5d7a14b7ffffffffffffffffffffffff540373ca8267fffffffffffffffffffffcc7c11f7c1a0f0800000000000000000006b7d739067e6e9c08000000000000000004d5481d6a04ab633a27ffffffffffffffdc407ab2ffbbfec0c748d8000000000000198b431d031c6506e2a070b8000000000095061a83d52e50ca1363676487fffffffe8e53e726120e1599c82b28472e07fffffe0e8a50720afa8c6273a5c3b88681c8000f72cf095d125a198916660d5129ee38d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1dde2853e2f3011f831d47bcfbf72fc5b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff18ce7fffffffffffffffffffffffffffff837c19800000000000000000000000000414ed87c57ffffffffffffffffffffffffcbe8b6eca907ffffffffffffffffffffff375cc85aae786800000000000000000001ea44d7648debaf38000000000000000000ef3f6fbb82fc63ca37fffffffffffffff52ab64297282bf1c755880000000000000bc80ab2e91b9ba0a921f7e8000000000034f493d0ea45832468870795e7ffffffff310f069c060ab331d14741560217fffffefe8c7209c7f1990bcebd618302e0e800000006a3cabb2a82cf89b71d432e95f0a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e17ffffffffffffffffffffffffffffffd83bd7ffffffffffffffffffffffffffff5e8385a8000000000000000000000000035a7abb3d08000000000000000000000004052a5f94d39800000000000000000000211f3f18b83bd29⟩,28,29,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe039 : confirms patch039 z039 indicator .falls=true := by decide +kernel
lemma cell039 : Plane.Sweep system tests (Passed indicator .falls system tests) patch039 patch039 :=
  cell small checked039 rfl rfl probe039
end PL01.Family.TwoQuery.Slate.Profit.Gamma
