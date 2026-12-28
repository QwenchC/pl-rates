import Papers.ZephyrDProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Delta
open PL01.Family.TwoQuery.Slate.Delta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z030 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffff30c7952800000000000000000000000006c2720f0b87fffffffffffffffffffffffee9b4792556f7fffffffffffffffffffffa6b319615865ea800000000000000000002775bd644ce74fb1800000000000000000476801bb0c6f2eb3417fffffffffffffffc66b72023d56750c2abc7fffffffffffffc8603119371453122040978000000000004e8a9ace410d592a5744cba980000000002a328e19f8b9bb1c3aa690d8d47fffffff87a916fd58ad4e1095bb9845e4197fffffe29b2f28e73a7a8f7ec7ca72f53b8f8000fe42935b295d0d65d54d9a6639eab10c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f9165800129c5bf33e7905918be71066
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffdaf48c180000000000000000000000000199c71320b7ffffffffffffffffffffffffb1665eb8d987fffffffffffffffffffffea0de9f263d6cd800000000000000000000ad04e2f10fdb991800000000000000000128995c372ea9f1ea47fffffffffffffffef1c19c7fbbd4442b2ee7ffffffffffffff0378551c12bc1c46267678000000000001b29564ecff18c8700c678ee80000000000e405239215565b0f982be2ff67fffffffc29260b2dbc13c6f3717df6377dd7ffffff133ebbdc3dbc71d1cbed212b8d81180000077a58b81d41216b1427fe341eec5b9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002e800000000000000000000000000000002b437fffffffffffffffffffffffffffffad77917fffffffffffffffffffffffffffd527aa8d80000000000000000000000000f6f2bb7ae48000000000000000000000003b141cccd45b8000000000000000000002037e50e1d9af2c⟩,95,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe030 : confirms patch030 z030 indicator .pos=true := by decide +kernel
lemma cell030 : Plane.Sweep system tests (Passed indicator .pos system tests) patch030 patch030 :=
  cell small checked030 rfl rfl probe030
def z031 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffecc06d0c800000000000000000000000006b65c4331d7ffffffffffffffffffffffff33d13c4273b7fffffffffffffffffffffa61c5a16d2e20080000000000000000000244f402e064b727580000000000000000048971939c92b9a3b087fffffffffffffffc8637d94545726e0fb977fffffffffffffc70c99c32614ac35c5cc6a8000000000004d7125dd43af20296f77522780000000002b6a87d14d5eecfa4eec6401f97fffffff882983b7af83784dabcce0f1f9207fffffe1ab01279f2e6797bd2d54c327bfa18000fe24b65dea227c38c7fcd98c48d8aa08
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f8a08de98e45b7538d5f16a70c6397a2
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffc3b0af9800000000000000000000000001977e61b487ffffffffffffffffffffffffc2f65ca99de7fffffffffffffffffffffe9e2483bfe2fc1800000000000000000000a09fed54aaf806780000000000000000012dcfffd4d0d9f83927fffffffffffffffef9f04719859e5a24cad7fffffffffffffefd3b58879664c8ec9ba648000000000001ad9711aa50d337f573587f780000000000eac586e4ef02c6a35589f02a07fffffffc2bdc402bc5f4587bdc02df818007ffffff0b93bac7648ae223d4a12daeab810800000689c17fbb67fc32ffef588ae24a2ec, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002d800000000000000000000000000000002c587fffffffffffffffffffffffffffffae529d7fffffffffffffffffffffffffffd3df3d1d80000000000000000000000000f67044fb588000000000000000000000003d018071817e800000000000000000000203ba5bc6374bfe⟩,95,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe031 : confirms patch031 z031 indicator .pos=true := by decide +kernel
lemma cell031 : Plane.Sweep system tests (Passed indicator .pos system tests) patch031 patch031 :=
  cell small checked031 rfl rfl probe031
def z032 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x10000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffe6a13fb8800000000000000000000000006a59deb0707ffffffffffffffffffffffff7d4f51bf43d7fffffffffffffffffffffa5b3bddb42764280000000000000000000212446264894812880000000000000000049ace9c6b8490a77387fffffffffffffffca637a678512b9e3e10f7fffffffffffffc5c4eadebdfc537a59c3bf8000000000004c512ca8d8f4f274872dd68180000000002c9e0e987e5901686869c896157fffffff88ad91b948697773b386586f57b27fffffe0bbd7a34c8c1eb6157003671ed5aa8000fe05e9b44d392694766cc02353fbbc86
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f8272f26dba73db5d6c6c963f7df95a0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffad0790e80000000000000000000000000194220eb377ffffffffffffffffffffffffd467485bad87fffffffffffffffffffffe9c1976c8794a78000000000000000000009425816bb2f1d04800000000000000000132a321d1fb24839d57ffffffffffffffff0242144b146a940f77a7fffffffffffffef72fdeb6c4a8249cde3a18000000000001a87a08e7ce9cf59dbc71eb080000000000f171b32d393eb04b9be206a537fffffffc2ea6981fee1c2bcf039aa2d98d47ffffff03ee3a499918e3198170c8c37a04d800000591820335127a1a0dc746a4964bf21, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002c800000000000000000000000000000002d657fffffffffffffffffffffffffffffaf32fc7fffffffffffffffffffffffffffd29a469080000000000000000000000000f5e9fa607d8000000000000000000000003eeddb5358c8800000000000000000000203f8538a7b8516⟩,95,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe032 : confirms patch032 z032 indicator .pos=true := by decide +kernel
lemma cell032 : Plane.Sweep system tests (Passed indicator .pos system tests) patch032 patch032 :=
  cell small checked032 rfl rfl probe032
def z033 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x10800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffe0b43348800000000000000000000000006905aabb697ffffffffffffffffffffffffc5fc3c0353f7fffffffffffffffffffffa578d1a676bf26800000000000000000001df66c9aa0bccd9f8000000000000000004aa955f3368c34f8b77fffffffffffffffcc6ab71ca6d931babc787fffffffffffffc48951ffceecf2467f53d98000000000004b2aeb2ee62552e120682ab180000000002dcd08d62dc698611a22897cf77fffffff89353382b0e93a232a18e66e44ab7fffffdfcdb9d10b32000c518af8639f36ff8000fde62e666c644fdbfcc578cbdac4e4dc
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f7aa4265b94d22cdd9be1868a6050629
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff970c5218000000000000000000000000018fb9cef1d7ffffffffffffffffffffffffe5ad736db937fffffffffffffffffffffe9abc06db00632800000000000000000000879bc09164d569f800000000000000000137122f0a5e97793617ffffffffffffffff0ab4496969e1ce532897fffffffffffffef156b24b2e223b4961d418000000000001a33f4434b16e56db1cbdf6f80000000000f8092f86c173a9404e1760f097fffffffc3184d5aec500776f0ec8630de5f7fffffefc4e626ba8a5b37dd2004a1d719728000004919fd72feeea8e6157fba981af9c5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002a800000000000000000000000000000002e697fffffffffffffffffffffffffffffb018857fffffffffffffffffffffffffffd158dbe280000000000000000000000000f55fe62e9e80000000000000000000000040d925d49d6780000000000000000000020438372212e57a⟩,95,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe033 : confirms patch033 z033 indicator .pos=true := by decide +kernel
lemma cell033 : Plane.Sweep system tests (Passed indicator .pos system tests) patch033 patch033 :=
  cell small checked033 rfl rfl probe033
def z034 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x11000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffdafe338a80000000000000000000000000676b9fbe1680000000000000000000000000da71aca50d7fffffffffffffffffffffa56b0360ba5172800000000000000000001ac74c40ca6f8a908000000000000000004b8c4d29683c23a0b87fffffffffffffffce7881b396ae16219aa07fffffffffffffc359f88fde2defe3d65d6a80000000000049fe9e46cb6eb1f597588be980000000002ef75de2af42722e993f97b1ec7fffffff89c05b491423c9d48c1aa5327ffd7fffffdee0aecaac3e3d448b02c0c0985e588000fdc5858388ea4a296dd54b0f5d136c17
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f729ce7ee835f97303b5e2cdcbe591ab
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff81d0e9f8000000000000000000000000018a4e35eaa7fffffffffffffffffffffffff6bd891900d7fffffffffffffffffffffe9a0a4f7ab6ed28000000000000000000007b08bd1be5aef0b80000000000000000013b1cc52b24613a1c37ffffffffffffffff1344286eacc2f0f81b17fffffffffffffeebb08d7ba6094852e185d80000000000019de7c0ec579c3f0d596748f80000000000fe8b86fb4596a71f40f95d8527fffffffc3476ba180f9b589e734430452107fffffef4b45aba42cf066d5b53f25cb58c480000038a20b81ca582d6a8ad9c35e7f2580, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000029800000000000000000000000000000002f657fffffffffffffffffffffffffffffb1030f7fffffffffffffffffffffffffffd01b116980000000000000000000000000f4d213280580000000000000000000000042c3586cd9718000000000000000000002047a0578d6d47c⟩,95,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe034 : confirms patch034 z034 indicator .pos=true := by decide +kernel
lemma cell034 : Plane.Sweep system tests (Passed indicator .pos system tests) patch034 patch034 :=
  cell small checked034 rfl rfl probe034
def z035 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x11800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffd583d19b80000000000000000000000000658e6e143880000000000000000000000005420d3ba4157fffffffffffffffffffffa589a2f1fc45808000000000000000000017987823d58fc2d78000000000000000004c55cb8328d2b0a1317fffffffffffffffd08c27e49a06a4e1d8617fffffffffffffc23703cb6d069eb6c3351880000000000048cc838c88c2d2b2c01302cb8000000000301cf60b441d4fa4dddb0c8a167fffffff8a4efaf914d4f15ae8eb3e73f7697fffffddf4bd8e22226d4ff93052cd1465d08000fda3f021efff463d42616105b2f0ae79
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f6a5da75343ca50ef78450554b01d1a8
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff6d6613e80000000000000000000000000183e8a75588000000000000000000000000078c9773e9e7fffffffffffffffffffffe9a01fcc1f4d918000000000000000000006e727660ba213aa80000000000000000013ec2b22ac0d53e4847ffffffffffffffff1beef14e192475e61157fffffffffffffee63e1a041eb9ac495c847800000000000198747fe4037a9e666ab50868000000000104f848910055a0443aafae6927fffffffc377c0542a761fbff27b3ccff3c27fffffeed204a433bd2bd32e8f76a31facf380000027b0a89b959e2b79767629d24b2202, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000278000000000000000000000000000000030587fffffffffffffffffffffffffffffb1f26f7fffffffffffffffffffffffffffcee0fad280000000000000000000000000f4408c4afe80000000000000000000000044ac6ba957e8800000000000000000000204bdbd732319fa⟩,95,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe035 : confirms patch035 z035 indicator .pos=true := by decide +kernel
lemma cell035 : Plane.Sweep system tests (Passed indicator .pos system tests) patch035 patch035 :=
  cell small checked035 rfl rfl probe035
def z036 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x12000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffd0494000800000000000000000000000006370fab2f98000000000000000000000000993c380e05e7fffffffffffffffffffffa5d3e3696fcc7180000000000000000000146b7c9b43a6ed348000000000000000004d05d9988b261240a07fffffffffffffffd2a4f7788460f8b9c0f77fffffffffffffc12094c1544ef03fda3e4f8000000000004794d94bda4b5389723f6f128000000000313dba950416fa5289d5d84acf7fffffff8ae10439b08e582953dda1b325f07fffffdd09ecfcf27488a84c5fb5dba0eeee8000fd816f5ede9f142c8a231d10c03ebaad
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f61e6d74782f6af7e7bbd400e0f48449
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff59db4148000000000000000000000000017c934803c800000000000000000000000018101811f7a7fffffffffffffffffffffe9aa04f6a7972380000000000000000000061ded4dbfaf808d80000000000000000014203f3a17308983457ffffffffffffffff24b1e343c9350207e9e7fffffffffffffee0fff11d71da8e6f46245800000000000192e685185d250d5cabb2e45800000000010b4f0757ebb8cadd4a312020e7fffffffc3a9475c883f13952c7809ab33767fffffee5925792e6bae8affe10a425f9d9a8000001646356917ac9034495e35b3a9f7b8, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000268000000000000000000000000000000031437fffffffffffffffffffffffffffffb2e6797fffffffffffffffffffffffffffcdaaab1e80000000000000000000000000f3ab5ccfdc8000000000000000000000004694582d9ac4800000000000000000000205035dedebdaa4⟩,95,96,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe036 : confirms patch036 z036 indicator .pos=true := by decide +kernel
lemma cell036 : Plane.Sweep system tests (Passed indicator .pos system tests) patch036 patch036 :=
  cell small checked036 rfl rfl probe036
def z037 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x12800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffcb524f6e8000000000000000000000000061165aa5c78000000000000000000000000dcce2733f777fffffffffffffffffffffa648dc3bc427d0800000000000000000001141de4cf10b15598000000000000000004d9c8c463d25256af17fffffffffffffffd4c23e9f65c672045bc07fffffffffffffc016c8542c98d9a9463df98000000000004657de6b56cb325a87180bb38000000000325995bf72898e6e732adcebe27fffffff8b76686f2b2f7225cc6f738b93bc7fffffdc2043dbad8ec26357d9db95fa45168000fd5e045e64db9b1a4e963d0995c84c4f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f5938ed09dd57c0415b980998e965181
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff473e8de8000000000000000000000000017458ee2098000000000000000000000000283df7f9caf7fffffffffffffffffffffe9be22128acee88000000000000000000005553a67d4ebb7a1800000000000000000144e0b6039335535807ffffffffffffffff2d8a3e1f7f1cb75acd97fffffffffffffedbf69b7cf8a411a2bbffd80000000000018d3ed75adec4f0bb6ee063980000000001118f5a75b992f3cd9f306f5017fffffffc3dbfc902ea92df1ba14d64463807fffffede0aa8b187c3a1c6791dc01058730800000046314f7af80ac6a8f97a14bb36040, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000248000000000000000000000000000000032257fffffffffffffffffffffffffffffb3df037fffffffffffffffffffffffffffcc78349f80000000000000000000000000f3129026ee800000000000000000000000487b16b3ccf48000000000000000000002054ae5bed40846⟩,95,96,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe037 : confirms patch037 z037 indicator .pos=true := by decide +kernel
lemma cell037 : Plane.Sweep system tests (Passed indicator .pos system tests) patch037 patch037 :=
  cell small checked037 rfl rfl probe037
def z038 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x13000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffc6a26c2a800000000000000000000000005e81ce682b80000000000000000000000011eadae45e037fffffffffffffffffffffa6e78a9604f1c6800000000000000000000e1d193a8c6c4d6a8000000000000000004e1a046c289a9347d57fffffffffffffffd6e34c458aa7ee26cf337fffffffffffffbf19b73db97ffef33419da8000000000004515d2579a1533d89af448548000000000337072c6c02319fdc316c0aef57fffffff8c0f18be019fbac4094224b053d27fffffdb37c8d16c0dbd2ad4e2610c38953f8000fd39b04b48a5dec244adfe568243e4c4
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f50546049a24bc2f0a9f7971219ce81d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff3593dd18000000000000000000000000016b54442e48000000000000000000000000380f42762a67fffffffffffffffffffffe9db560107e33d80000000000000000000048d92a696ccfe7980000000000000000014766513f1bde5f1ac7ffffffffffffffff366e2b9d2df900087847fffffffffffffed717907ebe36185e33ea48000000000001878945470feddcc68333e298000000000117c105a5bdf6ea0813072cad27fffffffc40ff01f48c262485bc5882163247fffffed68964026976eb71748bdafbccad580000001078370a9307dc6113ca2b163f674, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000238000000000000000000000000000000032fe7fffffffffffffffffffffffffffffb4dc0f7fffffffffffffffffffffffffffcb49b30880000000000000000000000000f2675bea188000000000000000000000004a5c383c42a580000000000000000000020594522bd519d3⟩,91,92,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe038 : confirms patch038 z038 indicator .pos=true := by decide +kernel
lemma cell038 : Plane.Sweep system tests (Passed indicator .pos system tests) patch038 patch038 :=
  cell small checked038 rfl rfl probe038
def z039 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x13800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffc23c9c1d800000000000000000000000005bb6bd246880000000000000000000000015eb42444e9a7fffffffffffffffffffffa7aed2c32396a6800000000000000000000afe9fdb4dc236bc8000000000000000004e7e6ea4b039ea67277fffffffffffffffd907706698092eaeae097fffffffffffffbe2976144d6752476e7b7680000000000043cef4ee858ca57aac8ed338800000000034823de5b971e18cdd465be4407fffffff8cab060de2d142eac52c19d89ce87fffffda508267523aa694271784aa1146d68000fd147456e817781f993da573263d5392
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f4739ab165e9e169dcb715f4e9454893
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff24ed13680000000000000000000000000161829f13b80000000000000000000000004779d4632517fffffffffffffffffffffea023957ed9dcb8000000000000000000003c718b8e14f623480000000000000000014989a906450368a567ffffffffffffffff3f621f7a5e982ac7bf37fffffffffffffed26cddc46800ba10bb6c9800000000000181bca02989e935d637f3d95800000000011ddc9a4006b9ab601cc1f1cf27fffffffc4450ded77a6d544c8f5e86425cd7fffffecf0eb0d88a2f230b8c00ecb110c7f7ffffffe932154fa4ae29e61985c2742c2ba, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000218000000000000000000000000000000033cf7fffffffffffffffffffffffffffffb5dd4c7fffffffffffffffffffffffffffca1f2fcd80000000000000000000000000f1b748fad58000000000000000000000004c3b78eed2b2800000000000000000000205df9e19df436e⟩,87,88,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe039 : confirms patch039 z039 indicator .pos=true := by decide +kernel
lemma cell039 : Plane.Sweep system tests (Passed indicator .pos system tests) patch039 patch039 :=
  cell small checked039 rfl rfl probe039
end PL01.Family.TwoQuery.Slate.Profit.Delta
