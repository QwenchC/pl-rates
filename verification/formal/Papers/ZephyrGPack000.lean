import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z000 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1c700000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffa980000000000000000000000000000000592e80000000000000000000000000000430dff47ffffffffffffffffffffffffff27a48c2577fffffffffffffffffffffffdc96c9060c9b80000000000000000000011a9e3e5de394cd7fffffffffffffffffffe8ac3df9d4f6ea5b7fffffffffffffffed7526bde81d7a2a8c0e800000000000002ae8a728e0b2e644fcde3180000000000110269f8cbef8ae993fc4a7de7ffffffff996a5e555a6736be84d1ab916fe7ffffff2c3e370cc44136c6e51e80e7191e48000f9e7d6c509a71439b02af2b9cfee27ba
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e83106a0c92cc3f7188797f593a74acc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffeb800000000000000000000000000000001928800000000000000000000000000000fc89837ffffffffffffffffffffffffffc6da139237ffffffffffffffffffffffff7f23abb9d9580000000000000000000004d0ce419e11c807fffffffffffffffffffdf31013eb4635d167ffffffffffffffffa88ea9ca353d4d1f9fb8000000000000010f03a109d1760bdf5842a8000000000005ec2000341f4453bd5c9a8187ffffffffc8ab8f85d217e2bf9f873dd04917ffffff93922a5d2d3ad6b343e9f16aa64a0800000001cd328315f99692b99a6572d16ad, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffc9d07ffffffffffffffffffffffffffffee08f9b800000000000000000000000000e2db6a8718000000000000000000000001b196ec14ac380000000000000000000020c5573ea1c900b⟩,41,42,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe000 : confirms patch000 z000 indicator .falls=true := by decide +kernel
lemma cell000 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch000 :=
  cell small checked000 rfl rfl probe000
def z001 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1c900000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffa9800000000000000000000000000000005517800000000000000000000000000004349e6d7ffffffffffffffffffffffffff2a4445fb07fffffffffffffffffffffffdc1dd2651135800000000000000000000119810fcfaa2f017ffffffffffffffffffff062adbff3708cd07fffffffffffffffed74b1ee916e757dfe0f800000000000002a8befb347ca3a9067c91180000000000110d188bb39f741f2a31df0727ffffffff999d759eec9e247f1fe574fd1c87ffffff2b713edb613ec712b2e46c7a8468d8000f9da944030aa239c88632f4d725f699e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e7fe72d593081c78b76706d039d22038
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffeb800000000000000000000000000000001833800000000000000000000000000000fda0067ffffffffffffffffffffffffffc776c63117ffffffffffffffffffffffff7d2061a64d380000000000000000000004ccde975a892467fffffffffffffffffffe14b396de3fa53167ffffffffffffffffa880ac702d6fe37ecf68000000000000010d526f873f13116a9caa18000000000005f074eaf7ee1eec6aaf967b47ffffffffc8bd761f3790e1d89370a7687707ffffff93239354162ce00d4afd8bbd9bf5780000002f334361d979822b106cdb4583791, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffca1c7ffffffffffffffffffffffffffffedfb7c8800000000000000000000000000e29c0e7018000000000000000000000001b34ba686a8f80000000000000000000020c709b3bef0cbe⟩,81,83,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe001 : confirms patch001 z001 indicator .falls=true := by decide +kernel
lemma cell001 : Plane.Sweep system tests (Passed indicator .falls system tests) patch001 patch001 :=
  cell small checked001 rfl rfl probe001
def z002 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1cb00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffa98000000000000000000000000000000051058000000000000000000000000000043830077ffffffffffffffffffffffffff2ce648d447fffffffffffffffffffffffdba656427780800000000000000000000118601f758713947ffffffffffffffffffff8114412fe5768fe7fffffffffffffffed746b4e5a31373e787b800000000000002a2f36692b9e63589b3700800000000001117aff07e892737bca2468577ffffffff99d0acd1727e409f974608fc2a47ffffff2aa4acf885eb7d46a5292d2a326ef8000f9cd44ef06b628726c7ff80e78545968
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e7cbb36e09fc530b568ed8dc12a45d85
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffeb80000000000000000000000000000000173f800000000000000000000000000000fea5017ffffffffffffffffffffffffffc8159c4f87ffffffffffffffffffffffff7b2658e73a980000000000000000000004c8bfae8bb9e537fffffffffffffffffffe363f4a0c642857f7ffffffffffffffffa8758d573c613dda5698000000000000010b9cd6c3d4570c234eeec8000000000005f4a6c9970d6a83ad5b36c6b7ffffffffc8cf4dca7c002f5752826c6e2c87ffffff92b52015e6f11fb4519f82077aee67ffffffc21f9a1d90c3d955821d212ab030e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffca687ffffffffffffffffffffffffffffedee0d1800000000000000000000000000e265ecb9e8000000000000000000000001b510a8888aa80000000000000000000020c8bde1ef7e044⟩,81,83,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe002 : confirms patch002 z002 indicator .falls=true := by decide +kernel
lemma cell002 : Plane.Sweep system tests (Passed indicator .falls system tests) patch002 patch002 :=
  cell small checked002 rfl rfl probe002
def z003 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1cd00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffaa800000000000000000000000000000004cf78000000000000000000000000000043b94ec7ffffffffffffffffffffffffff2f8a78b327fffffffffffffffffffffffdb3055df70db8000000000000000000001173b79287c94d07fffffffffffffffffffffb7e6cfd3f4c2497fffffffffffffffed7452addb206d47a6b78000000000000029d27c31018bc40793c8738000000000011223026d45f6f0ced760c9737ffffffff9a0403a7611e5d57430b99f6ef57ffffff29d881a3bea3eeb7cf27cb36525708000f9bfe8d7f2b0ba04db2a2ff1a2435cd8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e798c890f1e7688e9480d7872705def3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffeb80000000000000000000000000000000164c800000000000000000000000000000ffa6ca7ffffffffffffffffffffffffffc8b3991f17ffffffffffffffffffffffff792df98360880000000000000000000004c4b0d1c76b93c7fffffffffffffffffffe57ab9cae2856dcc7ffffffffffffffffa86914d66f4482115e480000000000000109eb31256832107260ddc8000000000005f8eef0f4b86e026147029c87ffffffffc8e14f18e6e8af24312bb2da2017ffffff9246d0c47bc979aba243653b0c7287fffffff276547c94b3e87e1e7ede3f7d557, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcab47ffffffffffffffffffffffffffffede0b61800000000000000000000000000e226059c98000000000000000000000001b6c3e87b27480000000000000000000020ca73c65105d52⟩,40,41,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe003 : confirms patch003 z003 indicator .falls=true := by decide +kernel
lemma cell003 : Plane.Sweep system tests (Passed indicator .falls system tests) patch003 patch003 :=
  cell small checked003 rfl rfl probe003
def z004 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1cf00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffaa8000000000000000000000000000000048ed8000000000000000000000000000043ecd4b7ffffffffffffffffffffffffff3230b9b4e7fffffffffffffffffffffffdabbd26d775b8000000000000000000001161328cb57a8908000000000000000000007567c266430aff97fffffffffffffffed7467dd111d0dc40edc800000000000002975c1f05063f5752bdc2f80000000000112c992e9654ac73eae9d706a7ffffffff9a3779db2ce2b387b0c8a1e23c07ffffff290cbd1c0cae0f069063997d6e9dc8000f9b280015f73dcb376f1ebbeaab85e8e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e765b2651e4d88d81a23554c0354727e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffeb80000000000000000000000000000000155b800000000000000000000000000001009e5e7ffffffffffffffffffffffffffc9522ed2b7ffffffffffffffffffffffff773b038b3d480000000000000000000004c092f7b1102207fffffffffffffffffffe78fc24e1468f2b77ffffffffffffffffa85d5687bd34febc44380000000000000108395f871487e31797eb38000000000005fd31213f36193e635495d827ffffffffc8f35e1dfe68bb2919d75715c157ffffff91d8a568c9045147c6aa5306a49c580000002650e1b72296920657d81738573cc, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcb007ffffffffffffffffffffffffffffedd3723800000000000000000000000000e1e5b9e308000000000000000000000001b876273171a80000000000000000000020cc2b65682d96a⟩,79,81,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe004 : confirms patch004 z004 indicator .falls=true := by decide +kernel
lemma cell004 : Plane.Sweep system tests (Passed indicator .falls system tests) patch004 patch004 :=
  cell small checked004 rfl rfl probe004
def z005 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1d100000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffaa8000000000000000000000000000000044e780000000000000000000000000000441d9507ffffffffffffffffffffffffff34d8f01337fffffffffffffffffffffffda48cd0e5d7d800000000000000000000114e73a4a326c4c800000000000000000000eecea99f3651b247fffffffffffffffed74aaab5f218b1634f3800000000000002919088bad6764ab5d56b1800000000001136eb07deded28aa331f43cb7ffffffff9a6b0f274a2907a97011c65e5bd7ffffff28415f9fe638772ed7be4b3444d0a8000f9a50a71bbc5508258781354277b48b2
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e7327111721307e8e065bd36593dfc0e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffeb8000000000000000000000000000000014698000000000000000000000000000010184127ffffffffffffffffffffffffffc9f2da2057ffffffffffffffffffffffff7551b9c7d6c80000000000000000000004bc4526e257fa07fffffffffffffffffffe9a312237a31a9547ffffffffffffffffa854901ea2dd320e32180000000000000106831bf4affa42fdd07dd8000000000006014e9a44cda1be77a205ab57ffffffffc9055bdf4df263c0a2b1424ea0b7ffffff916a9e20b79428248604bb29db8917ffffffb7f2807c429c469ab94e9a5e6039c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcb4b7ffffffffffffffffffffffffffffedc63bb800000000000000000000000000e1af206338000000000000000000000001ba39bc1253380000000000000000000020cde4bd62e90e9⟩,79,81,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe005 : confirms patch005 z005 indicator .falls=true := by decide +kernel
lemma cell005 : Plane.Sweep system tests (Passed indicator .falls system tests) patch005 patch005 :=
  cell small checked005 rfl rfl probe005
def z006 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1d300000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffab8000000000000000000000000000000040e580000000000000000000000000000444b92d7ffffffffffffffffffffffffff3783002597fffffffffffffffffffffffd9d746d45e84800000000000000000000113b7b999f7295d80000000000000000000167b190159c4167d7fffffffffffffffed751ae790368e6bfe998000000000000028bc50e6b948b5874a5ba680000000000114125b3017aa2a4fc55871fa7ffffffff9a9ec3462df4198c9a69731938b7ffffff2776696d365b042d74127f32146138000f997882f7a4ddfa79027c17abd2f4eea
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e6ff04bcdf36798487e8bf4325295d29
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec8000000000000000000000000000000013788000000000000000000000000000010267227ffffffffffffffffffffffffffca92936157ffffffffffffffffffffffff7369cbf1d7e80000000000000000000004b8092af1b7f757fffffffffffffffffffebb48139f1c537697ffffffffffffffffa84a51b656e5e14810d80000000000000104d0ed4e8d0736825b0dd8000000000006058412a5b93751ebfef9d067ffffffffc917853c5c88e3aff25fa7eb48c7ffffff90fcbb18a030c851cef30407e57bf7ffffffef0968bf085ad5d84440b923f5f88, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcb977ffffffffffffffffffffffffffffedb91e1800000000000000000000000000e16e468b68000000000000000000000001bbea721f18280000000000000000000020cf9fc8238505f⟩,39,40,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe006 : confirms patch006 z006 indicator .falls=true := by decide +kernel
lemma cell006 : Plane.Sweep system tests (Passed indicator .falls system tests) patch006 patch006 :=
  cell small checked006 rfl rfl probe006
def z007 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1d500000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffab800000000000000000000000000000003ce8800000000000000000000000000004476d137ffffffffffffffffffffffffff3a2ece6257fffffffffffffffffffffffd96740c22f8380000000000000000000011284b2b7e3ded9800000000000000000001e00ee873f5524847fffffffffffffffed75b85fd969247b1d0480000000000000285f9be41d39f0a514371c80000000000114b49308a6e2a4bf716c05ab7ffffffff9ad295f24e965cafa0fed11ca677ffffff26abdac15d18cbcddb1b04232ddfd8000f989f9411190ad2d45717a0ad9958f33
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e6cb6d8e668ae3f5cf7ca767c47db060
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffeb80000000000000000000000000000000128880000000000000000000000000000103401d7ffffffffffffffffffffffffffcb32d242b7ffffffffffffffffffffffff7187537ecd480000000000000000000004b3bec05b3213b7fffffffffffffffffffedc421acf972e8147ffffffffffffffffa840ca6f05fb11eec42800000000000001031e9e7ff015ad65e1961800000000000609b3a2e054075347327db417ffffffffc929bc2c44f4c531d5c2a98f7ef7ffffff908efc50aa1816b54eed3458bea48800000029f33a3074bcf4879182851b45c16, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcbe37ffffffffffffffffffffffffffffedac13b800000000000000000000000000e12d041a48000000000000000000000001bd9a1a1489880000000000000000000020d15c8c98a1a9d⟩,77,79,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe007 : confirms patch007 z007 indicator .falls=true := by decide +kernel
lemma cell007 : Plane.Sweep system tests (Passed indicator .falls system tests) patch007 patch007 :=
  cell small checked007 rfl rfl probe007
def z008 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1d700000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffac8000000000000000000000000000000038f080000000000000000000000000000449f5387ffffffffffffffffffffffffff3cdc3f5fb7fffffffffffffffffffffffd8f8bbcb110a8000000000000000000001114e31a90e565f80000000000000000000257e52aa548d25f57fffffffffffffffed7682e1dbc247fb2eab800000000000002802ea658803839e3800ec80000000000115555813e8a85c272b3258ea7ffffffff9b0686e6245bf6f643217756fb57ffffff25e1b3d92f63662f5bdb829bf547d8000f97c5dacfbe283bdca8d2a792305540e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e697abad17720ec9c8631c38737c6129
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec8000000000000000000000000000000011998000000000000000000000000000010406de7ffffffffffffffffffffffffffcbd518fa27ffffffffffffffffffffffff6faef6c434d80000000000000000000004af4395b6952b47fffffffffffffffffffefd1cab9931259927ffffffffffffffffa83a569b084d54a04e48000000000000010167d20066cb1c376c08d80000000000060dbcafcc15bbd69e4eac3b87ffffffffc93bdf5677c3f3cd28cbcf4e8727ffffff902161ea284e587a2669ac456c01c7ffffffba4b66480183be816dff4e50c8c16, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcc2f7ffffffffffffffffffffffffffffed9f163800000000000000000000000000e0f5f4d478000000000000000000000001bf5c3d13f7180000000000000000000020d31b07cd6320a⟩,77,79,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe008 : confirms patch008 z008 indicator .falls=true := by decide +kernel
lemma cell008 : Plane.Sweep system tests (Passed indicator .falls system tests) patch008 patch008 :=
  cell small checked008 rfl rfl probe008
def z009 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1d900000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffac8000000000000000000000000000000034fe8000000000000000000000000000044c51d07ffffffffffffffffffffffffff3f8b37d547fffffffffffffffffffffffd88bb8d2e181800000000000000000000110144279e8c902800000000000000000002cf32d3d8784cf197fffffffffffffffed777a3aa63fb58913b78000000000000027a63d4bab251a3c48977f80000000000115f4aa61aece984fc766c2a97ffffffff9b3a95dc2a340391ee02b6f56f87ffffff2517f4f0f71f8a8c4ce1d9ade9cb98000f96eb579b76124aee4940199011451ee
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e663bf400f96ee49f6c278a31b878e8a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec8000000000000000000000000000000010ac80000000000000000000000000000104cb937ffffffffffffffffffffffffffcc765535d7ffffffffffffffffffffffff6dd79f826c580000000000000000000004aadc1d5ac73b17ffffffffffffffffffff1ddacf484ae91297ffffffffffffffffa8324a0310de0afff71800000000000000ffb53cf98b328a99b1dbe800000000000611df966ee446835f6c38d677ffffffffc94e3043e986c77c745fe8835a37ffffff8fb3ec0e98cbe08e3d3c000c2ad257fffffff8c525b679261d4343a549ba82a98, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcc7c7ffffffffffffffffffffffffffffed92322800000000000000000000000000e0b420b828000000000000000000000001c10a4cf70ce80000000000000000000020d4db34667f8a2⟩,38,39,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe009 : confirms patch009 z009 indicator .falls=true := by decide +kernel
lemma cell009 : Plane.Sweep system tests (Passed indicator .falls system tests) patch009 patch009 :=
  cell small checked009 rfl rfl probe009
end PL01.Family.TwoQuery.Slate.Profit.Gamma
