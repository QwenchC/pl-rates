import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z040 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x22c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffc69387ffffffffffffffffffffffffffffd47ebb8800000000000000000000000001098ddcae97ffffffffffffffffffffffff5e6c257f52a7fffffffffffffffffffffcc1e423431ca6f8000000000000000000069dfd8f9d3308f4c800000000000000000503f4a184cdf50955c7ffffffffffffffdc5e06c3b6851eff1efdf800000000000018d8ceebfc8c16969373c3c80000000000956ae276a848f317a19d464237fffffffe90139153fe12a555df350bd5b937fffffe0ba8b7b821163041d4e73dd17201c8000f70dc22968b0d326c6f9c1f925fb9e0e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1dd6e1710c0ba3819deb3de568709ba1b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff1e597fffffffffffffffffffffffffffff78c12380000000000000000000000000040f817cd77ffffffffffffffffffffffffce725cbfc057ffffffffffffffffffffff358b734c6bbdf800000000000000000001e409ba9a1c64ea08000000000000000000fc9d6e09205c23c667fffffffffffffff5301d1ac7d8aa260aaeb80000000000000b92206b4836672ea9b5de4800000000003524aa87be5654abdb02df6f57ffffffff31af0a40a6752fe1231a06671747fffffefcef30195b3aaf473779b7dd454937ffffffde04a00b3b01de00fa8eb6a3fc250, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e17ffffffffffffffffffffffffffffffd8d2c7ffffffffffffffffffffffffffff5de607c8000000000000000000000000035860f647680000000000000000000000040ba4675b5708000000000000000000002123477d82f7360⟩,83,86,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe040 : confirms patch040 z040 indicator .falls=true := by decide +kernel
lemma cell040 : Plane.Sweep system tests (Passed indicator .falls system tests) patch040 patch040 :=
  cell small checked040 rfl rfl probe040
def z041 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x23000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffc828a7ffffffffffffffffffffffffffffd1d720680000000000000000000000000107a0a37ef7ffffffffffffffffffffffff68c22655f577fffffffffffffffffffffcbc64820ba36e080000000000000000000683f6742e4bcdc1b800000000000000000531eb913af90c7b6947ffffffffffffffdc7ca8bf67cfe180e8d0680000000000001826f12fdaf3cf3d8f074848000000000095cce1c3d1e0c3075841351ee7fffffffe91d465ac339d00fada8300276f47fffffe08ca9f7e21a6661fdc67e741916fd8000f6ee65bf75819ef54ef5cf1605fab006
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1dcf919439362a1c3759492def040b19e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff23f57fffffffffffffffffffffffffffff6e4888800000000000000000000000000409a194707ffffffffffffffffffffffffd0f889a55a47ffffffffffffffffffffff33d0a399da117800000000000000000001ddc09983b727d34800000000000000000109d063a66a18212207fffffffffffffff535d1a54eca9dd2cc8b880000000000000b5c5152c1d660b0bc6f439800000000003553f3623ca8feb9fe5fab2537ffffffff324fa55002a4bea93b0d10375f87fffffefb532f0d573c8dadba92a5cfd53e77ffffffb8fee552ec224d29277de752c8f11, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001e07ffffffffffffffffffffffffffffffd96987ffffffffffffffffffffffffffff5d4ae9c8000000000000000000000000035644221f88000000000000000000000004121876fcaa5800000000000000000000212756508724605⟩,82,85,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe041 : confirms patch041 z041 indicator .falls=true := by decide +kernel
lemma cell041 : Plane.Sweep system tests (Passed indicator .falls system tests) patch041 patch041 :=
  cell small checked041 rfl rfl probe041
def z042 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x23400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffc9c167ffffffffffffffffffffffffffffcf4299580000000000000000000000000105969f6bb7ffffffffffffffffffffffff7304524b6727fffffffffffffffffffffcb7418e75b277580000000000000000000669c4cee32d02d3f80000000000000000055f2bb89e18a8cfa267ffffffffffffffdc9c5c60f348b394c5b6f80000000000001775af4b8b6918b512bada180000000000962c1acff281afb8835995fdc7fffffffe93965bd8533e8448cf0407b68607fffffe05f00a1009ac79f3f3eb9c21d38a88000f6cedb90120cd003af79657b4ef0e8ca
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1dc838d1b14d199342c3d11a72ebca15c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff29a17fffffffffffffffffffffffffffff64130d80000000000000000000000000040350ae597ffffffffffffffffffffffffd37af6cf18a7ffffffffffffffffffffff322c37058c920800000000000000000001d76a281d81822a1800000000000000000116d7f813e4171a68b7fffffffffffffff53bd2cf91f165dfefbbb80000000000000b269ee13a704b69292beda8000000000035826f278a61708ec86a3176a7ffffffff32f0d5b5a3064965afbdc8969bd7fffffef9b8700ff9a0bb669614168d3e0f57ffffff97c459ab9d3534b1bb9448a079a9a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001df7ffffffffffffffffffffffffffffffd9fff7ffffffffffffffffffffffffffff5cb22ac80000000000000000000000000354243ab50800000000000000000000000418867704118800000000000000000000212b6b8c2c041de⟩,27,28,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe042 : confirms patch042 z042 indicator .falls=true := by decide +kernel
lemma cell042 : Plane.Sweep system tests (Passed indicator .falls system tests) patch042 patch042 :=
  cell small checked042 rfl rfl probe042
def z043 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x23800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffcb5d57ffffffffffffffffffffffffffffccc14e98000000000000000000000000010370a333e7ffffffffffffffffffffffff7d318d8f0cc7fffffffffffffffffffffcb27a910207b028000000000000000000064f6b82518cc750f80000000000000000058bb3f8058b9a272d97ffffffffffffffdcbd1d5c3dea5c22f19b8800000000000016c50e8c8fba7023082374880000000000968890150ba112246b8dcaef97fffffffe95596b894b90f83d26064f7a8fe7fffffe0318f9a930ae326464001efa83f638000f6af23d37d01c20f370134ed51d2b66a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1dc0d73dbdbb96716f366466b84fb495b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff2f577fffffffffffffffffffffffffffff5a1d6f8000000000000000000000000003fca797f67ffffffffffffffffffffffffd5f89843df67ffffffffffffffffffffff30999165f477f800000000000000000001d1101eaff4e3989800000000000000000123bb40e8f250beced7fffffffffffffff541ed25661123c06863780000000000000af122f8e2f06871cb5c91b8000000000035b0e2a6d91ac1e2920c802e77ffffffff339318228e423fb4f9cf6fc86a67fffffef81ef48d8126d67b01c89659b155b7fffffff19fd34799b302c10c2db794254de, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001de7ffffffffffffffffffffffffffffffda9677ffffffffffffffffffffffffffff5c1c05080000000000000000000000000351e49f2bb80000000000000000000000041ece7aa3b6f800000000000000000000212f8721ece5719⟩,53,55,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe043 : confirms patch043 z043 indicator .falls=true := by decide +kernel
lemma cell043 : Plane.Sweep system tests (Passed indicator .falls system tests) patch043 patch043 :=
  cell small checked043 rfl rfl probe043
def z044 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x23c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffccfbf7ffffffffffffffffffffffffffffca53636800000000000000000000000001012f8335b7ffffffffffffffffffffffff8748c4940d07fffffffffffffffffffffcae0ec85c304fa80000000000000000000634ed6b2ba0d02b68000000000000000005b78343e65a4cf83897ffffffffffffffdcdee75eab29742d988f680000000000001615142adcb91ede2a8bbde8000000000096e2442229ac5aaa15d2b6d527fffffffe971d8c7798d8870a8ff6f96a4797fffffe004570745791ae8d8404adc2fb5fa8000f68f3ec21840800fe59d4748813bf273
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1db96cecaa02d174fb01d23ffbb36e586
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff351b7fffffffffffffffffffffffffffff506b958000000000000000000000000003f5946c387ffffffffffffffffffffffffd8720116ace7ffffffffffffffffffffff2f1caa661dcb3800000000000000000001caaa76005bb2bc580000000000000000013073845717619ebd87fffffffffffffff5484f02dfa4af255ca2980000000000000abbc62b996449bd430c6c58000000000035de9855ab160dfb8cbd42b0f7ffffffff3435f6bc9074b04d7e3744a714d7fffffef686bd18a026f96e2b705839dde0680000005732c3a2116af38a5b1b4c636d57f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001dd7ffffffffffffffffffffffffffffffdb2ca7ffffffffffffffffffffffffffff5b8842b8000000000000000000000000034fa022dd58000000000000000000000004250dcecd1598000000000000000000002133a91e0ee8c0f⟩,26,27,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe044 : confirms patch044 z044 indicator .falls=true := by decide +kernel
lemma cell044 : Plane.Sweep system tests (Passed indicator .falls system tests) patch044 patch044 :=
  cell small checked044 rfl rfl probe044
def z045 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x24000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffce9cd7ffffffffffffffffffffffffffffc7f8f5c800000000000000000000000000fed41535f7ffffffffffffffffffffffff9148ec206d07fffffffffffffffffffffca9fd69a5305248000000000000000000061a4d5ff29f25b688000000000000000005e298a4a8edad599af7ffffffffffffffdd01b60f952894625fbfa80000000000001565c548bade87b1ea709c6800000000009739399b0d959e823d7167e7f7fffffffe98e2b66383a3168e01256b61ba77fffffdfd75708bb7f785586703c544aa74f8000f66f2c9467d0d467f0b00e42d0330665
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1db1f9f2c34061340d511020cd8debd5b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff3aed7fffffffffffffffffffffffffffff4702b88000000000000000000000000003ee02e4707ffffffffffffffffffffffffdae7ab3d5727ffffffffffffffffffffff2dba34d20c34b800000000000000000001c4306f7d6d29ec680000000000000000013cf8040126746519a7fffffffffffffff54f2d29d337a710be42d80000000000000a86717b30a41104865c5d680000000000360abd69149fbfa7f26a4ef727ffffffff34d8e503d6873ec6e98511d08ab7fffffef4efcb39a46572f090b6cff4b30fa800000048deab54fe4cd2bbd6a37369deb52, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001dc7ffffffffffffffffffffffffffffffdbc247ffffffffffffffffffffffffffff5af6a158000000000000000000000000034d756bb5780000000000000000000000042b66ea1d4fe8000000000000000000002137d16d4965450⟩,77,80,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe045 : confirms patch045 z045 indicator .falls=true := by decide +kernel
lemma cell045 : Plane.Sweep system tests (Passed indicator .falls system tests) patch045 patch045 :=
  cell small checked045 rfl rfl probe045
def z046 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x24400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffd03fa7ffffffffffffffffffffffffffffc5b21eb800000000000000000000000000fc5f3027b7ffffffffffffffffffffffff9b310159f7a7fffffffffffffffffffffca645a0bea8001800000000000000000005ff8e30ab96227d180000000000000000060cf3367cafbe95c3a7ffffffffffffffdd258510c3e880eb1c7a9800000000000014b726f2a947f4398511a2b80000000000978d7337d5e76919e7006009e7fffffffe9aa8e1155e6390fb6337c3b07c17fffffdfaa8fbf914111fb1081c79c4467e48000f64eed8310da5299c89a3b42ceb21d30
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1daa7e6457b58cd8c6d489e6891080fd8
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff40cb7fffffffffffffffffffffffffffff3ddf508000000000000000000000000003e60c29a97ffffffffffffffffffffffffdd588dd9b807ffffffffffffffffffffff2c6d7e7d870c7800000000000000000001bdabdd56bbe46d98000000000000000001494ffdf8b77bf9df87fffffffffffffff5565377f7b543dd333e180000000000000a513f082a4e801102bc859800000000003636195bd246d28a2ccecacfe7ffffffff357c60fc76856210aa6f2fe79007fffffef35a1fd9216c00c49859e43a8187f80000003f74155ed02c19a85cb2490264fb7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001db7ffffffffffffffffffffffffffffffdc5797ffffffffffffffffffffffffffff5a675ba8000000000000000000000000034b477d009800000000000000000000000431b9783c9e9800000000000000000000213c000fc6aedcd⟩,76,79,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe046 : confirms patch046 z046 indicator .falls=true := by decide +kernel
lemma cell046 : Plane.Sweep system tests (Passed indicator .falls system tests) patch046 patch046 :=
  cell small checked046 rfl rfl probe046
def z047 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x24800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffd1e3e7ffffffffffffffffffffffffffffc37ef22800000000000000000000000000f9d1abf557ffffffffffffffffffffffffa50009d0f8c7fffffffffffffffffffffca2e6909663c95800000000000000000005e4b2a6969f54ad9800000000000000000636922929a656de5a97ffffffffffffffdd4a4ffee367fefa3cb7d800000000000014093e1f4303af4d2b76b948000000000097def3c4a76921026bb5ee1ac7fffffffe9c70045dc207bf8a6877c16e8b97fffffdf7e014b5c6f14417867870c0c7b678000f62e81c6d89d623805c86b9a91d13d2f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1da2fa55b64f8b9a6c5c87b5a8747221d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff46b07fffffffffffffffffffffffffffff3501c68000000000000000000000000003ddb33c857ffffffffffffffffffffffffdfc46b846bf7ffffffffffffffffffffff2b365900f83fd800000000000000000001b71d6d50c930db48000000000000000001557b345bd2c4cc1097fffffffffffffff55dc0ccc87efe848f88280000000000000a1c302b09b6a4d7057aa59800000000003660ad2fe829249ace992373d7ffffffff362068bacb562382f9e62d1ac5f7fffffef1c5bc06f5661583b0bb1a8807d3380000003b357fce48067037375832b881092, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001da7ffffffffffffffffffffffffffffffdcec97ffffffffffffffffffffffffffff59da70b80000000000000000000000000349164edc7800000000000000000000000438055b69fbe8000000000000000000002140350020fd751⟩,25,26,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe047 : confirms patch047 z047 indicator .falls=true := by decide +kernel
lemma cell047 : Plane.Sweep system tests (Passed indicator .falls system tests) patch047 patch047 :=
  cell small checked047 rfl rfl probe047
def z048 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x24c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffd38927ffffffffffffffffffffffffffffc15f7f3800000000000000000000000000f72c614a57ffffffffffffffffffffffffaeb51388d5f7fffffffffffffffffffffc9fdf53724315d800000000000000000005c9bd83e8704708180000000000000000065f74bfe018863e6497ffffffffffffffdd701271f8a762766db2b8000000000000135c0faf26a9fccc8a4a31280000000000982dbe21555d3adfc3fc71add7fffffffe9e381815c98776bb4e487b4dacd7fffffdf51abcaad554c76b6ba91bfb7bd158000f60de998a36d52a1f521e1110a65056b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d9b6ddb2e30bc7e45780cd1ef4331b98
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff4c9c7fffffffffffffffffffffffffffff2c6a6f8000000000000000000000000003d4fb21dc7ffffffffffffffffffffffffe22b08c27307ffffffffffffffffffffff2a1493b81ffb0800000000000000000001b085cbb93e53fc0800000000000000000161796e8411662826b7fffffffffffffff56574054e8dfb9c87d34800000000000009e74635dad05b96617926f80000000000368a79f31137bd4155a90e3137ffffffff36c4fa5bd5ed8d962716de8ed937fffffef032a0cd9ab90893832b4bb55379b80000003c68ddaed95ecef9165097427be32, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001d87ffffffffffffffffffffffffffffffdd8147ffffffffffffffffffffffffffff594fdf780000000000000000000000000346e1d89db80000000000000000000000043e4a7493b3c8000000000000000000002144703900d407a⟩,74,77,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe048 : confirms patch048 z048 indicator .falls=true := by decide +kernel
lemma cell048 : Plane.Sweep system tests (Passed indicator .falls system tests) patch048 patch048 :=
  cell small checked048 rfl rfl probe048
def z049 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x25000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffd52f27ffffffffffffffffffffffffffffbf53d04800000000000000000000000000f470295db7ffffffffffffffffffffffffb84f34fe8d47fffffffffffffffffffffc9d2efb3c62f55800000000000000000005aeb183864b9c62c8000000000000000006879a51064f42ef3647ffffffffffffffdd96c7fdd584458eede73800000000000012afa06ce03c445244c7ab6800000000009879d54109625e88e04e224777fffffffea001141f4c6bef5981b5edea8017fffffdf258f5b0fee1546ac021a3e2dcafa8000f5ed253173ab7efea653f7f68842931d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d93d9090e3ad9d008bf91e4012c23398
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff528e7fffffffffffffffffffffffffffff2419928000000000000000000000000003cbe6e1fb7ffffffffffffffffffffffffe48c2c085637ffffffffffffffffffffff2907fbd181162800000000000000000001a9e5a3557c28df480000000000000000016d4a790505e98449f7fffffffffffffff56d6bfc2dc3da06234b2800000000000009b2827416c8bdbc9d7207e8000000000036b380bf15d58bd8b0e361b4a7ffffffff376a1405b900ae41a683cf9ce9e7fffffeeea0cf3207e9b4541b88fe6f2a3a180000004357d24b0b950a4640f3df396a0cd, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001d77ffffffffffffffffffffffffffffffde1587ffffffffffffffffffffffffffff58c7a6e80000000000000000000000000344aa10c2680000000000000000000000044488a3404b38000000000000000000002148b1b520d6892⟩,73,76,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe049 : confirms patch049 z049 indicator .falls=true := by decide +kernel
lemma cell049 : Plane.Sweep system tests (Passed indicator .falls system tests) patch049 patch049 :=
  cell small checked049 rfl rfl probe049
end PL01.Family.TwoQuery.Slate.Profit.Gamma
