import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z100 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc5cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000046c0b9eb7fffffffffffffffffffffffffcc0cdac39580000000000000000000000015a4f4a39d2d80000000000000000000000d094e410b31f57fffffffffffffffffffd41ebab89a9d32fa8000000000000000004003f7820df7a5eba57fffffffffffffffb9f20f0c24db2a911873800000000000003cfd77d3435bdf09e5f3307fffffffffffde3aa3b76f95e66ec6c20f567fffffffffeea7e0958c019580d9104e80bc8000000058abd658475f0c64c56982c04d787fffff6c8b81fb0bc9033e1bc136fe350ef180008447720a10a0d4c23f71a441a45133cd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb8abce4d1b90233a7cdd8f42a652367b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001977f94d7fffffffffffffffffffffffffe9739882bc8000000000000000000000000e53f535588b7ffffffffffffffffffffffdce26b44eb4527ffffffffffffffffffff5120365bf402ffc80000000000000000015ab174fb71e17f2dd7fffffffffffffffe32eef75f856e8d7395c800000000000002186687546262b73d58f137fffffffffffdf1adfd51f5cd2e1febb651180000000000cc46f48c08106c13b11093df6800000002aa60be3839e0b4569e90d7dddbc7fffff8b9e4579ba2b07fb498dcadddb3c7c80000002824c6c66dd152811134376189b1c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003b7fffffffffffffffffffffffffffffffaf6b8000000000000000000000000000006785437fffffffffffffffffffffffffffb5aaa4af7fffffffffffffffffffffffffa174a8694b8000000000000000000000017bae66f96b66800000000000000000000328363aa4077764⟩,31,60,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe100 : confirms patch100 z100 indicator .neg=true := by decide +kernel
lemma cell100 : Plane.Sweep system tests (Passed indicator .neg system tests) patch100 patch100 :=
  cell small checked100 rfl rfl probe100
def z101 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc6cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000431bae5a7fffffffffffffffffffffffffcf47dc72de800000000000000000000000137b6eaa920580000000000000000000000dd6d294f810e07fffffffffffffffffffd497bb838e54e7f38000000000000000003ea6cc8a082c738c207fffffffffffffffbbad628591a8889aa895800000000000003b5e5aee124286a8f0597b7fffffffffffdf6784f20356c469dfd3aaef7fffffffffee23279ab823624475591972e480000000587705b7af685983975a88431d527fffff6d3ca51977f80551c79eeecd827051800083b45626685cd611b5906e6a4c127831
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb7ad899e63c44776920e60cc8425eb36
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001865d1b77fffffffffffffffffffffffffea91aa02818000000000000000000000000d67c5a176fc7ffffffffffffffffffffffe5ba2865538d17ffffffffffffffffffff4f651d9ce62a485800000000000000000156383a004de7708397fffffffffffffffe3b2293667e6f59108aa8000000000000020eb4d330b0fb0acd379b77fffffffffffdfbef6dae50ea052bfa2b40d80000000000c2f70b20f06eb9d2ee52dc723800000002ae4e2010ca83dc000582a2df8527fffff8bf3ce1734bd81323558d930285d1b80000009931c02f52b2b42283f63a603ce0c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003a7fffffffffffffffffffffffffffffffb0c780000000000000000000000000000065b5287fffffffffffffffffffffffffffb7d1893d7fffffffffffffffffffffffffa075848130800000000000000000000001798ea659b941800000000000000000000329b0eb9af56f9a⟩,18,35,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe101 : confirms patch101 z101 indicator .neg=true := by decide +kernel
lemma cell101 : Plane.Sweep system tests (Passed indicator .neg system tests) patch101 patch101 :=
  cell small checked101 rfl rfl probe101
def z102 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc7cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000003f9ed0f37fffffffffffffffffffffffffd25813d59e800000000000000000000000117484b16d0380000000000000000000000e8f66416646267fffffffffffffffffffd51796b6f43e360e8000000000000000003d4d857f9dde0f8f497fffffffffffffffbd5f374ffba30e0f25328000000000000039c985740e95f4d4d59f4e7fffffffffffe08c646665d9379be811b3677fffffffffeda3121020839eb436c458f447800000005840ade95111db928e50b2c9d9f97fffff6ded5d0d237a52a6a053ba5a5f314a80008321eb308a56b770539eb16b556d5ff0
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb6b13b5106682743c1ed4c5b954d354e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000175a9b0c7fffffffffffffffffffffffffeba542b16f8000000000000000000000000c86827571ec7ffffffffffffffffffffffedff8f734ba6e7ffffffffffffffffffff4e0b9dfe80f1a08800000000000000000151900dd6b617d07d97fffffffffffffffe4360b28cba46c843af9800000000000002050f87b029223cc82b7287fffffffffffe0608abe7eb409d5642c5e4180000000000b9f3291e34d4ae1e4fe88ce50800000002b1ed06bbbe3dcf395062d4442227fffff8c49cfdb0ae7701fdca7fa7106fda4800000022361845d4b59bf449c4db9e6138d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000397fffffffffffffffffffffffffffffffb21f80000000000000000000000000000063f33a7fffffffffffffffffffffffffffb9df2ea07fffffffffffffffffffffffff9f82fcd8718000000000000000000000017797d91dbf6a80000000000000000000032b298e9dc2a5ec⟩,21,41,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe102 : confirms patch102 z102 indicator .neg=true := by decide +kernel
lemma cell102 : Plane.Sweep system tests (Passed indicator .neg system tests) patch102 patch102 :=
  cell small checked102 rfl rfl probe102
def z103 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc8cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000003c48f55e7fffffffffffffffffffffffffd53f5c11978000000000000000000000000f8e6a491c1480000000000000000000000f345a4f25e5747fffffffffffffffffffd59d95d70dbb2a248000000000000000003bf856543d83192d2f7fffffffffffffffbf07a9600297fbb1f0bd80000000000000383ebec0465d2514336c577fffffffffffe1a974ebccbe3816e50ba4a77fffffffffed278054b9310da0836725e180800000005808dca7d8a73c5eb8ce45f240f77fffff6e9da6d57d3ff3d81629451a96ae008000829030bbc93b7e7d8d53c7e321bb0298
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb5b6de8c87287926f2afef921d6f0bcf
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001657c0927fffffffffffffffffffffffffecad9e1de08000000000000000000000000bb038602eec7fffffffffffffffffffffff5bc86fedaa667ffffffffffffffffffff4d018a13478338280000000000000000014cd0b89835c663f3e7fffffffffffffffe4b8f139144c862875fe800000000000001fb8be4b06e5b1e94dfa347fffffffffffe0ff71ee5dc10a88c60d4b2b80000000000b122e8446bf4c7323cc4a9c55800000002b55ec330e800e0b9bf80905ce647fffff8ca04652fe2d637e8c6c41becd90277ffffff60bbca25582103b1ca4117b45b395, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000387fffffffffffffffffffffffffffffffb371800000000000000000000000000000623a4a7fffffffffffffffffffffffffffbbdf1b227fffffffffffffffffffffffff9e99c29c1080000000000000000000000175adc706e4d880000000000000000000032ca02776d1af91⟩,25,49,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe103 : confirms patch103 z103 indicator .neg=true := by decide +kernel
lemma cell103 : Plane.Sweep system tests (Passed indicator .neg system tests) patch103 patch103 :=
  cell small checked103 rfl rfl probe103
def z104 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc9cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000003918ea6a7fffffffffffffffffffffffffd7ff82195c8000000000000000000000000dc7671f484180000000000000000000000fc6ee2fc2234a7fffffffffffffffffffd6290df1abf0ca978000000000000000003aa76d7407674cecbc7fffffffffffffffc0a6d60257f17dc330998000000000000036bdced99ee500e9acc8ac7fffffffffffe2bee83fdf2afe8c66f1c4257fffffffffecb053909ed59100ae84ed76d48000000057cf9f503e26c9d4116988ea02437fffff6f4d7f8d0b78a74867ab613722493b800081ff265884c25ebfd73e1020a4033384
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb4be6e838db4b04f0092e89ab712bc01
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000156118fc7fffffffffffffffffffffffffeda840b0d68000000000000000000000000ae5852479ce7fffffffffffffffffffffffd065ba3eaf607ffffffffffffffffffff4c1725e27bc82bc8000000000000000001483dca3070aec70e17fffffffffffffffe53602f9abd39c4ea640800000000000001f2686e3b088abb9a0f0c67fffffffffffe19b6dae26166ba0e28b9a2980000000000a836be9518bd97a982f02f54b800000002b90c5f4f63750f9fcf524c7d9aa7fffff8cf72e577fb7f67b4740f31348dc7e800000059623bec49403ec0cc4c73a27d442, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000377fffffffffffffffffffffffffffffffb4bc8000000000000000000000000000006079087fffffffffffffffffffffffffffbdf5184f7fffffffffffffffffffffffff9db245308c80000000000000000000000173742f0336a180000000000000000000032e14b1615c4e86⟩,33,65,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe104 : confirms patch104 z104 indicator .neg=true := by decide +kernel
lemma cell104 : Plane.Sweep system tests (Passed indicator .neg system tests) patch104 patch104 :=
  cell small checked104 rfl rfl probe104
def z105 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xcacc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000360d7beb7fffffffffffffffffffffffffda9a447d8e8000000000000000000000000c1dd6610cff8000000000000000000000104850838fe5107fffffffffffffffffffd6b95f035e388703800000000000000000395af41faa3f08cc657fffffffffffffffc23cdbb656e9fc67a9c58000000000000035467e7a73b82685987b6b7fffffffffffe3ccef0a24684f7aaca62bd97fffffffffec3d6db0b74cc657b04f45525c80000000579502e41a28ba938bfbaabfda657fffff6ffce468b2825d636c755482cd09c28000816ecb9444670d1ccb7d5f9f99dbb3f4
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb3c7e673ec0e82b2c066d1a8a853253f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000014705dc87fffffffffffffffffffffffffee9a09209e8000000000000000000000000a243f2253058000000000000000000000003ccc5ed103f77ffffffffffffffffffff4b8b0a8a0150621800000000000000000143741a4ddab0d6bca7fffffffffffffffe5b4b3baeda8edcda356800000000000001e942b658ede45b75fdf037fffffffffffe235025b21e87ab7a0f84704800000000009fa7eac0c009bee773f8203ee800000002bc549aefcd4d1328286b97ee10d7fffff8d4e83da40536f4b47fe9017f8f3d67ffffffee5b800283ad67476872b39e54287, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000367fffffffffffffffffffffffffffffffb6038000000000000000000000000000005ec9f17fffffffffffffffffffffffffffbfea02d77fffffffffffffffffffffffff9cd811367d8000000000000000000000017179c2dddbd380000000000000000000032f872e6b03784a⟩,45,89,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe105 : confirms patch105 z105 indicator .neg=true := by decide +kernel
lemma cell105 : Plane.Sweep system tests (Passed indicator .neg system tests) patch105 patch105 :=
  cell small checked105 rfl rfl probe105
def z106 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xcbcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000003325745e7fffffffffffffffffffffffffdd115353268000000000000000000000000a90261c2335800000000000000000000010b99fd98efbad7fffffffffffffffffffd74df3637b5450ba80000000000000000038130ec184be77744a7fffffffffffffffc3c9da0b01190489cb8c8000000000000033d897175c657e7ccefc517fffffffffffe4d3b8df9677a770ce4e440a7fffffffffebceb162603e75fee275c3348a800000005759140bedbd1825fb0f52190c347fffff70abd2b70074730e1b4cacd0958b40800080df1ff9d16d5258e293ea220c9e17db
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb2d341a6a308d70f50b2bfc91e37fd7c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000137e81447fffffffffffffffffffffffffef882293da800000000000000000000000096a841959d98000000000000000000000009f21c2d6961b7ffffffffffffffffffff4bb0c7b62fb62c480000000000000000013df5375301b5e886f7fffffffffffffffe63e59821238984ccc15800000000000001dfa2b7a9bb0d81ee6dd627fffffffffffe2cc4f4a4998a7b958b4477e80000000000981ab9d1cdf2013ede67678dc800000002be63705d32b132433265b57686a7fffff8da632c67eb2ff3ba55e5a897f5ab37fffff9ee59d4301c51fb06efc40f0597aa9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000357fffffffffffffffffffffffffffffffb7468000000000000000000000000000005d51367fffffffffffffffffffffffffffc1764d557fffffffffffffffffffffffff9c167cd8fb800000000000000000000001707dcfefc372800000000000000000000330f813a849d3a5⟩,48,95,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe106 : confirms patch106 z106 indicator .neg=true := by decide +kernel
lemma cell106 : Plane.Sweep system tests (Passed indicator .neg system tests) patch106 patch106 :=
  cell small checked106 rfl rfl probe106
def z107 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xcccc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000305f9e5f7fffffffffffffffffffffffffdf66502c5d800000000000000000000000091cd69f59fd8000000000000000000000111beb6912e65d7fffffffffffffffffffd7e63f36cd94dd3380000000000000000036cfdd3e422b786f397fffffffffffffffc54df17e3efac80fbcda800000000000003273e2e5270de03306eb487fffffffffffe5d37446548390013cb241c77fffffffffeb64020f2c446022210f6c5aa580000000571bdf195d6b29af58e5ed0b84107fffff715a47df7d2dc22525b3c3ef18dcb480008050231150326c61b997b7be726ee421
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb1e07b6fe50cc464d4bad8938c72d4f7
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000012b09f637ffffffffffffffffffffffffff058bfe26980000000000000000000000008c05b7d573780000000000000000000000102e67e1894aa7ffffffffffffffffffff4abcebd0268bd2e80000000000000000013a637136432ceae5a7fffffffffffffffe6a1cf108e8a5dfe44f2800000000000001d7fedac80735f85e3df8e7fffffffffffe36058f3b49a532c70310ca7800000000008e3bdb86140b58fdbe1c4606a800000002c388f26f0ad42d5ea9846a411bf7fffff8dfe61c8adbe54413dee7c1cd45456800000401407d5f30144da6c3de02ca674bd, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000347fffffffffffffffffffffffffffffffb87f8000000000000000000000000000005b53dc7fffffffffffffffffffffffffffc40ed7d37fffffffffffffffffffffffff9b2ddf9c328000000000000000000000016ca451c58e65800000000000000000000332663322248cf1⟩,1,2,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe107 : confirms patch107 z107 indicator .neg=true := by decide +kernel
lemma cell107 : Plane.Sweep system tests (Passed indicator .neg system tests) patch107 patch107 :=
  cell small checked107 rfl rfl probe107
def z108 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xcdcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000002dbac5f27fffffffffffffffffffffffffe19ace21f880000000000000000000000007c279db1d7c8000000000000000000000117033c52ffd787fffffffffffffffffffd881bfe8a9e2293e80000000000000000035917b412621a9beaa7fffffffffffffffc6c9435e4586d81599b98000000000000031182cde14f32baadf772d7fffffffffffe6cc4eb971545ff8baf8514f7fffffffffeafd43d8af13108971e92c108b8000000056dd70095f7eb88fe0683035df177fffff72084161fecbf72944cdc1f1cf4b0f80007fc1d46058d0b4691fca65c66502bdb5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb0ef8f2f173a6c177605be4897953bbe
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000011ce249d7ffffffffffffffffffffffffff133af28bf8000000000000000000000000818e99b4f42800000000000000000000001571d00be3b607ffffffffffffffffffff4b668b484b5d0ac800000000000000000134bbdf7eca791b9597fffffffffffffffe72a1db8b8639b303165800000000000001ce952af8589f42eecacf87fffffffffffe3f25ebfd61da3baa0c2cdf2800000000008726422ca3ce464e920f4ceb4800000002c528fc7b3e685068bd36626fcca7fffff8e56ed20491499c542c6a609e5db1e7fffffce3eaaf503283e6a44e99f40228ace, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000337fffffffffffffffffffffffffffffffb9b780000000000000000000000000000059f1697fffffffffffffffffffffffffffc57960587fffffffffffffffffffffffff9a7c2d52e88000000000000000000000016bd9fb1d3972800000000000000000000333d27266339bee⟩,1,2,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe108 : confirms patch108 z108 indicator .neg=true := by decide +kernel
lemma cell108 : Plane.Sweep system tests (Passed indicator .neg system tests) patch108 patch108 :=
  cell small checked108 rfl rfl probe108
def z109 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xcecc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000002b35b99d7fffffffffffffffffffffffffe3b051eaec800000000000000000000000067fb2c2b4a8800000000000000000000011b76b89f0f0bd7fffffffffffffffffffd91ffbaa399a969c8000000000000000003458008439ff5e9ab37fffffffffffffffc83bf1ad03521d6f0a21800000000000002fc540c6658df784c2822d7fffffffffffe7be74acda3304bb389890137fffffffffea9a5b94590e893b63d46fffd080000000569dd2865dd0d8d5c2bc1e7b4d017fffff72b5bcd60272f54290113d157e6cb180007f34336a0f19e6731185aef4810e9e52
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb000784ed0fa9f0dc718327ae0a8d0e4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000110ed9717ffffffffffffffffffffffffff1f2b040b7800000000000000000000000077f258182a8800000000000000000000001aeabfd5f0c027ffffffffffffffffffff4ad9ea5dea858128000000000000000001311c69af640cb22a47fffffffffffffffe78ac29d5fe8bd66ea89800000000000001c7320ebc89599ee6cd11d7fffffffffffe4824974d1ec8312fbb835a6800000000007d8b7c6df864dec238aff9131800000002ca163967d15574528081978149e7fffff8eafc30aa5980e8a947f48796bf1c5800000714795d5aeaffd6a88c17dc821a8a7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000327fffffffffffffffffffffffffffffffbae980000000000000000000000000000057fe3e7fffffffffffffffffffffffffffc7ff0b817fffffffffffffffffffffffff99a9a6eb7c80000000000000000000000167fcaec4c2318000000000000000000003353d3982d57392⟩,47,95,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe109 : confirms patch109 z109 indicator .neg=true := by decide +kernel
lemma cell109 : Plane.Sweep system tests (Passed indicator .neg system tests) patch109 patch109 :=
  cell small checked109 rfl rfl probe109
end PL01.Family.TwoQuery.Slate.Profit.Alpha
