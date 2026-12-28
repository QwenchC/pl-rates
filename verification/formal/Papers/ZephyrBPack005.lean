import Papers.ZephyrBProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Beta
open PL01.Family.TwoQuery.Slate.Beta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z050 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x5cb80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd2c309ef2a8000000000000000000000002ac47facc97e7fffffffffffffffffffffee412e3b15ddfe7ffffffffffffffffffffe31fdd829eec0b1800000000000000000086e3ab2dc8465012a7ffffffffffffffff9a8685b19d952ca1a068000000000000001e4a0171e4ae918c2d29380000000000001204f30413ebb73cb0e5af17ffffffffffe15ce694931446dfdda18dda280000000013a2f80ca5320bb52ab6e6311b47ffffffff038da5dc6793d2ac2336ec7c0b57fffff3494faaa7dccce3bc65f71d1ae2a678000cec7fa101997f01427e2e234ff65f1e3
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x15baa390b90f3b8d175989d73c2a5c321
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff67e95edcc8000000000000000000000000b17d2df7b227ffffffffffffffffffffffa67b4c81029b080000000000000000000004f104cf53876dd800000000000000000020eebbca8f3285d007ffffffffffffffffe0ad2857084c45a8b268000000000000000da170c0eda1cd21e6e0c80000000000000242af4f1ed4a17e2c160db7fffffffffff5f39fbe20e1c9a932edb79168000000000a42587585650406bb01bcaca1a7fffffffc6a3a015b09bffd2010597993bb37fffff84e6064b3816fd25b197b622f1241e80000001d91a01e45660698048f4f459c0b7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000047ffffffffffffffffffffffffffffffffd8c7ffffffffffffffffffffffffffffffff2958000000000000000000000000000018fadc77ffffffffffffffffffffffffffdd53e2806800000000000000000000000013dc92be895800000000000000000000001e15fca3becc480000000000000000000026bb059cb3cce05⟩,21,26,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe050 : confirms patch050 z050 indicator .falls=true := by decide +kernel
lemma cell050 : Plane.Sweep system tests (Passed indicator .falls system tests) patch050 patch050 :=
  cell small checked050 rfl rfl probe050
def z051 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x5db80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd2186107c880000000000000000000000028a136601f1f7ffffffffffffffffffffff00be4f746a47a7ffffffffffffffffffffd8992d1b99f09a8800000000000000000085af94d73861867ef7ffffffffffffffff9eb911d85ba9f3bf6c08000000000000001b9265a2cddbbfe0e51d3800000000000012b279883b4783909adedc07ffffffffffe1b8b7eef49091de2627d54da800000000132922287ba021b229ec42e71547ffffffff3dbf715962a0807ff58670dbfd57fffff3479134aa2196ee9b4971ae4b1f13b8000cdfc807be4e4e4791fe70133da46c9a4
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x15977acca0238baaad0aea4773edcc493
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff61aa59ec88000000000000000000000000aa847eb71237ffffffffffffffffffffffadd280db7a1bb8000000000000000000000194a2892ef36a68000000000000000000211bd8227c473ab1d7ffffffffffffffffe1a8a47721928c3ff028000000000000000ccdb9039891a6f1181508000000000000029476bcd403f5da62997587fffffffffff5fb64c4fad1539bca77fce2c8000000000a1bd71a2ed0124a290862973927fffffffc8a8fa9e0838971dc294c7007bc77fffff84755349b27dea652190ce2799449d8000000172ebead23a512987a558af90c2e9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000047ffffffffffffffffffffffffffffffffdae7fffffffffffffffffffffffffffffffe3f98000000000000000000000000000018fb3797ffffffffffffffffffffffffffddc01451d8000000000000000000000000135f0dab360800000000000000000000001e2b464d7a78180000000000000000000026d926946555278⟩,70,87,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe051 : confirms patch051 z051 indicator .falls=true := by decide +kernel
lemma cell051 : Plane.Sweep system tests (Passed indicator .falls system tests) patch051 patch051 :=
  cell small checked051 rfl rfl probe051
def z052 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x5eb80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd1d5412c4d800000000000000000000000267866d288b87ffffffffffffffffffffff1bef4b8035cd77ffffffffffffffffffffcf29cde471c6afb80000000000000000008421b65111510bc017ffffffffffffffffa2e08f9fbbf9de6a5f380000000000000018f8069969a273c12dffc800000000000013500a429015194ee86c46c7ffffffffffe217c4ba59838f7206f5cd63d80000000012b0c21b3733e23a16c362641947ffffffff7685e8b0d64b181a73b009166d47fffff34645b6344cb428c9f7184768b52e58000cd30ee9bd577756e2439c87570fdb3bc
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x15748045ca0d0d5620d1404bfaf69ac51
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff5d3c79ba28000000000000000000000000a33a73c080e7ffffffffffffffffffffffb4e447e9c953f7fffffffffffffffffffffe7fa0df0eb7b5180000000000000000002129010206dddff3b7ffffffffffffffffe2a7bec3131ade314178000000000000000bffe86669272ce11dae5800000000000002e0f9a826b5157216c92347fffffffffff6058968a1a0d73348f9d6fc480000000009f5210f15ac76d5ce5a1b81ae57fffffffcaa1faa5f2771da1a4c604b00fb77fffff8408a354f1d317929a27f49c4ed0567fffffe9d7da90627cf545c3f82c8264d21f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000047ffffffffffffffffffffffffffffffffdcf7fffffffffffffffffffffffffffffffd6358000000000000000000000000000018f5c867ffffffffffffffffffffffffffde2acdc99800000000000000000000000012e70926012800000000000000000000001e42d3e16109180000000000000000000026f75c7d6793abd⟩,77,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe052 : confirms patch052 z052 indicator .falls=true := by decide +kernel
lemma cell052 : Plane.Sweep system tests (Passed indicator .falls system tests) patch052 patch052 :=
  cell small checked052 rfl rfl probe052
def z053 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x5fb80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd1ed8f79a3800000000000000000000000244ea21c78917ffffffffffffffffffffff35a3a5bb1d9a57ffffffffffffffffffffc6c2e9e7c6ddc2e800000000000000000082439ec39cee8237e7ffffffffffffffffa6fa575be9d6d0b43a2800000000000000167a8d79a6e94313af585800000000000013de53a46aebdb2b60f9d507ffffffffffe279bedec56a6bd47904a01ff8000000001239e4354942209df515205caa77ffffffffade5802e33d4e481b337a77d7427fffff3456a5d0c366b7852b5ebcf03aa19c8000cc654b88c61bd7891349486ba5626f4a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1551b4e4636cb26660917a2be79db72b8
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff5a362dcfa80000000000000000000000009be99a7e4247ffffffffffffffffffffffbb981796c6c8b7fffffffffffffffffffffbabe10613aa09e800000000000000000021246340c8c4ca61c7ffffffffffffffffe3a0b6bdca9921e3e178000000000000000b3aa94cc31e02bcb2bee8000000000000032a57d1713c070afd589867fffffffffff60ecabe5576f7f79f3e4fc4580000000009cf5f73cae4de9c4130f982a577fffffffcca3fdc63b4130ae65d2f081515c7fffff839fea7b96b4e1b8737fa71a8d3fcc80000015f34237bfb3d11310caf64eee3ce1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000047ffffffffffffffffffffffffffffffffdef7fffffffffffffffffffffffffffffffc9088000000000000000000000000000018efb8a7ffffffffffffffffffffffffffde9a42f1b800000000000000000000000012646244e66800000000000000000000001e4f3c420c3838000000000000000000002715a59b0e856c9⟩,75,94,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe053 : confirms patch053 z053 indicator .falls=true := by decide +kernel
lemma cell053 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch053 :=
  cell small checked053 rfl rfl probe053
def z054 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x60b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd255e7ed988000000000000000000000002227ec554ff67ffffffffffffffffffffff4ddc1ed62a40f7ffffffffffffffffffffbf55a449f81fe6d8000000000000000000801e579c5c5d487957ffffffffffffffffab040bc390c33994a78800000000000000141991d88aada0c35df9c8000000000000145e01e04ae5fab10691eb27ffffffffffe2de5ba701419fe002d86c4b980000000011c493958c770f673a2747fae9e7ffffffffe3e2cf407bb2731b14cca038ffb7fffff344fc60040a406d8d4c35b9ba6ed308000cb999e2eb600ab5943c5e30c82f4b669
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x152f1982810925632a7a570bfba30ad46
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff58c3a46ac800000000000000000000000094573c9e7df7ffffffffffffffffffffffc20aae9d1d6fc7fffffffffffffffffffff91b381565d9382800000000000000000020ffa053be75c9c7d7ffffffffffffffffe49f3e977d9fa1a5e778000000000000000a7a5449087526d2ae2af8000000000000036de7a1dcbaec0ae0812547fffffffffff61b8d2a2c6728f2f91405f4380000000009a8fef34e406b416eb70a0fd8e7fffffffce90d2110928f6b06a1c99c9dd2c7fffff833b1adce683753e423ef96f69c82f800000054d266f4a708076691b47df7959d9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000047ffffffffffffffffffffffffffffffffe0f7fffffffffffffffffffffffffffffffbcbe8000000000000000000000000000018e252a7ffffffffffffffffffffffffffdf057ea1b800000000000000000000000011eddfbe98f800000000000000000000001e638026966ad800000000000000000000273400d1ee0a23c⟩,66,83,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe054 : confirms patch054 z054 indicator .falls=true := by decide +kernel
lemma cell054 : Plane.Sweep system tests (Passed indicator .falls system tests) patch054 patch054 :=
  cell small checked054 rfl rfl probe054
def z055 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x61b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd303a35c998000000000000000000000002007c54d12e87ffffffffffffffffffffff649c0c58125867ffffffffffffffffffffb8d334ea449391d80000000000000000007dba64cf0587af8d07ffffffffffffffffaefb95c264618c2faa580000000000000011d49bb6412f1b5b78acf800000000000014cfbe8678f81b6b01a84ef7ffffffffffe34553b463ecafe0310aca8fd8000000001150da36b822a295f3e7c0d373680000000018828cf9b2bcd9fb6daf646975b7fffff344f8ff3d06cd242a30165186b856b8000cacded4d5b9b86c2299fe0af7b08a072
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x150caeec8ce9ac1f62ec1a461ba050f27
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff588bf639580000000000000000000000008cbe2acdf0c7ffffffffffffffffffffffc82a0753600767fffffffffffffffffffff6c7e27b63ffc86800000000000000000020c63cf8621d89a567ffffffffffffffffe59ba1aa744f8e6c2bf80000000000000009c0f19225e55b6e13ded800000000000003ad6382fbb3c61b75de93b7fffffffffff6293913aa5a5dd69794e332d8000000000982e9bb1728899a593957c94a97fffffffd07969d41caa9deb9a51aa4cc7957fffff82da25105cd48a67f90674667fce557fffffffe015c1eb34058d837507059aee6c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000047ffffffffffffffffffffffffffffffffe2d7fffffffffffffffffffffffffffffffb1248000000000000000000000000000018d1b1c7ffffffffffffffffffffffffffdf716cb8480000000000000000000000001176c2a8f34800000000000000000000001e74ff1b9c56480000000000000000000027526d87c8f3ee4⟩,61,77,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe055 : confirms patch055 z055 indicator .falls=true := by decide +kernel
lemma cell055 : Plane.Sweep system tests (Passed indicator .falls system tests) patch055 patch055 :=
  cell small checked055 rfl rfl probe055
def z056 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x62a00000000000000000000000000000, 0xd00000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffc5814715d8000000000000000000000000311ede46a987ffffffffffffffffffffffeef1e1efb241f7fffffffffffffffffffff4389c58bb48b5c8000000000000000000176ebb26a64e1d5a07ffffffffffffffffede2e68fbbb731d8bcc80000000000000004909a92a189d8090942d8000000000000077ef0d33e1149198d354ee7fffffffffff3a43eaf40ffeb024fc6d055980000000009122e15b7bf9517089470993158000000002ee535a0a3c6193abb8530bf6ba7fffff5a850cc7568146a27a9d67e39f57b28000ca155776e44c3a8bade3e9692b0e3904
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x14eda91b05e8e5cab15d7681a73678915
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffff233e71ee80000000000000000000000000da30a55e167fffffffffffffffffffffff9a913b1016d77fffffffffffffffffffffe485dbaf7263088000000000000000000062c673858f7b22347fffffffffffffffffa09be92d82c246534f800000000000000029fb048ad7b12e1193358000000000000016071cc157eb0fac5a383c7fffffffffffbbc234f662fc2bd79357c21780000000005079c3f860e41d301ba3d7d42f7fffffffe1c0cc9677a7450791f1dddc0c4e7fffff9a0c842bb923930151fc22b9b1df7e7ffffffc8be8049b2328cd578d34f8f8dd71, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffff817fffffffffffffffffffffffffffffffe090800000000000000000000000000000ac91587ffffffffffffffffffffffffffeebdfbffc80000000000000000000000000b40be8667a8000000000000000000000018cafb430c10a800000000000000000000276e0e09990908a⟩,15,19,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe056 : confirms patch056 z056 indicator .falls=true := by decide +kernel
lemma cell056 : Plane.Sweep system tests (Passed indicator .falls system tests) patch056 patch056 :=
  cell small checked056 rfl rfl probe056
def z057 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x63700000000000000000000000000000, 0xd00000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffc6a910ed280000000000000000000000002e67b2c02d67fffffffffffffffffffffff0ff39568e8817fffffffffffffffffffff3986ac5cb1ab0980000000000000000001701d862b33a4de1d7ffffffffffffffffee9cac9eecaf9320b6a80000000000000004145b11f571a322e600e80000000000000798dd29f4005dcf33c7c6c7fffffffffff3c9fb68d7c0a9feeb75cf5ea80000000008e10a5eb4394f59f5dec6b77a880000000049d1e4924e05376971c5ec1bd037fffff5a8c99c217ad9e8184c7bd273617788000c96fe0025c9a43753ce4aa7e8891ad7c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x14d1fbe042a06c22c4bc5f7c8d3b36f1b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffff250b395680000000000000000000000000d034608a687fffffffffffffffffffffffa39a92d6ec477fffffffffffffffffffffe0ab6cb5fca7128000000000000000000061e572e1eef81db67fffffffffffffffffa38de6d333e23de22880000000000000002772ee2f050c8c6e5969800000000000001709f3c6b347a24f3ca84d7fffffffffffbc1a403af6274fab0510a61480000000004f732c5e9ac94afaa7ea57e6d97fffffffe2c15201295fd278316aa7ba7acf7fffff99d1077dd95cff185e855cfa3d57857fffffff1ce412e5c209d68652c86d245070, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffff877fffffffffffffffffffffffffffffffdd92800000000000000000000000000000ac11487ffffffffffffffffffffffffffeeed2972b80000000000000000000000000b01691bc6f8000000000000000000000018d45f3919e848000000000000000000002786dd7d47903e3⟩,48,61,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe057 : confirms patch057 z057 indicator .falls=true := by decide +kernel
lemma cell057 : Plane.Sweep system tests (Passed indicator .falls system tests) patch057 patch057 :=
  cell small checked057 rfl rfl probe057
end PL01.Family.TwoQuery.Slate.Profit.Beta
