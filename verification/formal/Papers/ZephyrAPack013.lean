import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z130 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe3cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000ba505d17ffffffffffffffffffffffffffbddfb76bb7ffffffffffffffffffffffffa284959ce5480000000000000000000001087629bf7d5a67fffffffffffffffffffe65dba627574fc058000000000000000001f3c81d43528f4e1e07fffffffffffffffdfcfafdf0d3cd521ece7800000000000001a9f4ce081f91d1e8f01537ffffffffffff69ae6cc7d3c5a25e2fd4f367fffffffffe551738a6f71ccdc4c1fdd15ba800000005099df8fffb67bdd4d32eee74e907fffff8071d159fb4eab907927e22284439c8000742f0e56c232840cacfc9ffc00c2988c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9ded3849e0773923d7ae38899a2c92d4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005eb96f77ffffffffffffffffffffffffffc28babccd800000000000000000000000002eefdbb87a80000000000000000000000490f7b0d2fb6d7ffffffffffffffffffff6ba8515d1a7ba538000000000000000000d0945508c6ec9140c7fffffffffffffffefc282125c832f5be5cc80000000000000133e8acf978d06c058f37f7fffffffffffee593e6507ed05e566b84e5e7fffffffffff35a166e329db544b2f4011de800000002f03c6081bccd422409d6b9b204b7fffff963af74c06338ce414fc9caeed10938000001346678ec865859e4823f037f0f68f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000217fffffffffffffffffffffffffffffffcfda8000000000000000000000000000003b71ba7fffffffffffffffffffffffffffe7df269c7fffffffffffffffffffffffff905d2262c48000000000000000000000013e3a3249d9aa8000000000000000000003511b4c7ccf872e⟩,39,86,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe130 : confirms patch130 z130 indicator .neg=true := by decide +kernel
lemma cell130 : Plane.Sweep system tests (Passed indicator .neg system tests) patch130 patch130 :=
  cell small checked130 rfl rfl probe130
def z131 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe4cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000adce0967ffffffffffffffffffffffffffc64fb57a17ffffffffffffffffffffffff9fdc240bb518000000000000000000000104c1c0092c2537fffffffffffffffffffe6f1735b1e3a8b1b8000000000000000001e71bfeed8e8ebe67a7fffffffffffffffe0a78f13d7915f9e148e8000000000000019e0b56300514f76a07fbf7ffffffffffff71e24b67956cad01e21de8b7fffffffffe52ce6df1b98e97e3361d4c1118000000050499c946088ff0c4de2044aeb2c7fffff8112b4e865e4d12f5f1527bbc5e550800073afd0a743e6c2e65bad61fb7605b521
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9d22473d81f7e208b471e1cae1dda174
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000059ad7df7ffffffffffffffffffffffffffc6d1b668580000000000000000000000000050fb98d2780000000000000000000000494f94f7094417ffffffffffffffffffff6def83aa55ab44b8000000000000000000cc5e186283de4b4f87ffffffffffffffff016184b40531df0bf4e8000000000000012e25d5c381563376ba6e57fffffffffffeebb6e98266f0736afa4408c7ffffffffffee3fa3fe6ab45c9ecab615f40800000002f0e30061aea5c3c62292a8e9b157fffff9699081149475e14c4ffdf5f609bf67ffffff7a80f83c22d496199b7d3516f48a7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000207fffffffffffffffffffffffffffffffd0aa8000000000000000000000000000003a586c7fffffffffffffffffffffffffffe90864f07fffffffffffffffffffffffff9025daa8d28000000000000000000000013c853ece9bee80000000000000000000035258b732853f7e⟩,33,73,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe131 : confirms patch131 z131 indicator .neg=true := by decide +kernel
lemma cell131 : Plane.Sweep system tests (Passed indicator .neg system tests) patch131 patch131 :=
  cell small checked131 rfl rfl probe131
def z132 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe5cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000a1ff70a7ffffffffffffffffffffffffffce2dd72ac7ffffffffffffffffffffffff9d8d58702ab8000000000000000000000100f48759f928d7fffffffffffffffffffe7830fb415611ccf8000000000000000001dab93681061a265f07fffffffffffffffe179f3100275a503d9378000000000000019271c9f06b7a47aaa53217ffffffffffff79db63585c5b8d4caac4a477fffffffffe50a5fca46a139b75a03baa6fd800000004ff8eefecd867b6f3286394aaff77fffff81b2f7853c7e5c7b658e41b595f7b980007331338aecffcd8de72edf33c60efbdc
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9c58cdee1bf1b12b6b0ab5a191658821
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000054ec3587ffffffffffffffffffffffffffcad9f4b887fffffffffffffffffffffffffdd80e6712680000000000000000000000498a82d6d37527ffffffffffffffffffff7019d675e2b6d5c8000000000000000000c8622436c2f8c85d97ffffffffffffffff0652ad05b71e8850f34800000000000001289bdcd0f347ba64f03a97fffffffffffef1d3af2a17c809ce670fe677ffffffffffe8ec11067f0a9294309c0cfd8800000002f1d421ae2b7d18285be29124f237fffff96f73582a9bc069c37b4c5f5ec6eaa7ffffffe5680201f13bd7e83fdf383a3c01b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000207fffffffffffffffffffffffffffffffd17a8000000000000000000000000000003930d07fffffffffffffffffffffffffffea46b3927fffffffffffffffffffffffff8ffa4d10a58000000000000000000000013a73960978e88000000000000000000003539424f64efb6a⟩,9,20,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe132 : confirms patch132 z132 indicator .neg=true := by decide +kernel
lemma cell132 : Plane.Sweep system tests (Passed indicator .neg system tests) patch132 patch132 :=
  cell small checked132 rfl rfl probe132
def z133 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe6cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000096db9847ffffffffffffffffffffffffffd58252fd27ffffffffffffffffffffffff9b921be0bec80000000000000000000000fd11e16fa50e27fffffffffffffffffffe812826f46fc15bd8000000000000000001ce9eb25a114eb2c137fffffffffffffffe246fbad84c60147b7ea80000000000000187262110b30bf95cbd4087ffffffffffff819b3f1a9b76f03f85902d17fffffffffe4e9cfcbcb0ae8c15e6ffb659c800000004fa7dcca314b5da050923c0cae7b7fffff825298614d5e4d283a439daa1ff56b800072b336606351a2a12a404b27521e348d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9b90c8c72c49aca616dbbe0c8a0e14f6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005063fd77ffffffffffffffffffffffffffceac6b41d7fffffffffffffffffffffffffb8916827908000000000000000000000049adfff384cab7ffffffffffffffffffff7245ee0fa8f74248000000000000000000c47710fd856b53cbc7ffffffffffffffff0b2925b2a123af98b2e800000000000001232d4df259c356017f6f07fffffffffffef7d818f49054fa259cc5a057ffffffffffe3ad313b6a09a73d087a85a7e800000002f2b8034add0a5da25fc107033ef7fffff97557d799f8bd19ac5abcf97c0f575800000071e0c1ac5f62bb00bc3e56a11c538, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001f7fffffffffffffffffffffffffffffffd246800000000000000000000000000000380c767fffffffffffffffffffffffffffeb806b007fffffffffffffffffffffffff8fd4548786800000000000000000000001385d8db3aaab800000000000000000000354cd9579123d17⟩,43,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe133 : confirms patch133 z133 indicator .neg=true := by decide +kernel
lemma cell133 : Plane.Sweep system tests (Passed indicator .neg system tests) patch133 patch133 :=
  cell small checked133 rfl rfl probe133
def z134 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe7cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000008c59e8f7ffffffffffffffffffffffffffdc54f60817ffffffffffffffffffffffff99e4af8362880000000000000000000000f91cf4dee4c717fffffffffffffffffffe89fc064cd0913c08000000000000000001c2cb5accecbf8fc047fffffffffffffffe30ec84d436d51dd7df78000000000000017c265f335a6505e42bc4a7ffffffffffff89235f23613bd21f0d79e9e7fffffffffe4cb28c4e0ca251cb8deeb8d22800000004f566bc688b076ca857449f518a87fffff82f196b9317e698cec2b5e6cd2a4df80007235d885836b06bc438138242dd81288
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9aca343e152156e918c41ed1132ed697
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000004c0b8497ffffffffffffffffffffffffffd24d5d10e7fffffffffffffffffffffffff966af360898000000000000000000000049b03a05ba2947ffffffffffffffffffff74847403d52287c8000000000000000000c08622bf433608a427ffffffffffffffff0ffddda06c60f9292f98000000000000011dcabd9a9f6c4e7bf383c7fffffffffffefdb847cffa9e179d7a5acf57ffffffffffdeb08b6b636e43f7b25e7adf2800000002f35c2e844c0a3ef8733aead1dc17fffff97b3ddfe8bd2faf58478ac943c24507ffffffeec027cdd3fb4257bd74c9c3cd11b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001f7fffffffffffffffffffffffffffffffd30d80000000000000000000000000000036f5a47fffffffffffffffffffffffffffeca73d6d7fffffffffffffffffffffffff8faf4b547f800000000000000000000001367711656dd4800000000000000000000356050741d4ac42⟩,29,65,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe134 : confirms patch134 z134 indicator .neg=true := by decide +kernel
lemma cell134 : Plane.Sweep system tests (Passed indicator .neg system tests) patch134 patch134 :=
  cell small checked134 rfl rfl probe134
def z135 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe8cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000082722b47ffffffffffffffffffffffffffe2ad288d47ffffffffffffffffffffffff987fa81f4da80000000000000000000000f518b06dab5b27fffffffffffffffffffe92ac0229bd1bce68000000000000000001b73e1308a765f0e5d7fffffffffffffffe3d177d4a013cf7678d9800000000000001717093a81f5d30069b2bb7ffffffffffff90753a172d0b1048e1fa03e7fffffffffe4ae5cf5a1cd776411d1ce7228800000004f04a19a032674df5674f51c71667fffff838ff1d4f7d550a19cf249ad9103ef800071b919576c35ae3a1858a52e647446fa
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9a050cd20812553febbe7ac26e5d7809
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000047e6ad37ffffffffffffffffffffffffffd5bd3aafb7fffffffffffffffffffffffff76b51c95dd80000000000000000000000499b98c14c31b7ffffffffffffffffffff76c6bd69c9c745b8000000000000000000bca1a894d7e0c6aea7ffffffffffffffff14bd7d3e1bacf695a77800000000000001188001eb5da9ffafaabc07ffffffffffff037d83b5edbe2ef9ae7d8707ffffffffffd9d28b5585baf0890f088c880800000002f3e8477c14cd544a598d8cf1f197fffff98125459c7944939fdf522a52c2fe37ffffff44c58af58359887e729b4b4604988, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001e7fffffffffffffffffffffffffffffffd3d180000000000000000000000000000035e45e7fffffffffffffffffffffffffffedc6946b7fffffffffffffffffffffffff8f8e298f8b80000000000000000000000134986cad7fdc8000000000000000000003573a7f5308d803⟩,4,9,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe135 : confirms patch135 z135 indicator .neg=true := by decide +kernel
lemma cell135 : Plane.Sweep system tests (Passed indicator .neg system tests) patch135 patch135 :=
  cell small checked135 rfl rfl probe135
def z136 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe9cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000791c84f7ffffffffffffffffffffffffffe891f26757ffffffffffffffffffffffff975de9e054380000000000000000000000f107ce421eb647fffffffffffffffffffe9b379ce04cff2548000000000000000001abf5b9ea5d6695ca27fffffffffffffffe48f28ab679e3bd640e58000000000000016702d93d47a49e65ca8197ffffffffffff97923d03dcedd5d36ef6d9f7fffffffffe4935efa9d1c91a6a2c36bcb2a800000004eb283c21bb4e0fef762f569e3247fffff842da907d2d5df27920f0e7ebeae5b8000713cf8328a42caea7e8ed4a87d6b52fb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x99414f0bf1283ce30be2aa773d18398d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000043fbaf67ffffffffffffffffffffffffffd8fcab9137fffffffffffffffffffffffff58e25ca131800000000000000000000004980f1eca58b67ffffffffffffffffffff78f4b60687f1e028000000000000000000b8e8144a2acf93d727ffffffffffffffff1947ec1343db0266143800000000000001135fb89eb326f4639fb827ffffffffffff093a15bdd68edfdbf3f25117ffffffffffd4d3cd7d265956f517bcfb008800000002f4a1af5168ecfad26f8f6a82dc47fffff9870df09d116be69cf6810a07707958000000195393c872556d59470ae9a846f22, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001d7fffffffffffffffffffffffffffffffd49480000000000000000000000000000034ca6e7fffffffffffffffffffffffffffeef1c39d7fffffffffffffffffffffffff8f77c8857b800000000000000000000001327a539f8e158000000000000000000003586df91960cf18⟩,23,52,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe136 : confirms patch136 z136 indicator .neg=true := by decide +kernel
lemma cell136 : Plane.Sweep system tests (Passed indicator .neg system tests) patch136 patch136 :=
  cell small checked136 rfl rfl probe136
def z137 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xeacc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000070517597ffffffffffffffffffffffffffee09ff5397ffffffffffffffffffffffff967aa44a30f80000000000000000000000ececd6e81eeb17fffffffffffffffffffea39e706f83e6d5e8000000000000000001a0f12ac1a4ed128407fffffffffffffffe547f8ba19d1966f6fdb8000000000000015cdb561033b9d074f0bcb7ffffffffffff9e7bcb99aff106a05f7e1447fffffffffe47a21ca785535a864b495e1c3800000004e601794aac8162775bfc44ae0ac7fffff84cabbafc8195a974fb0406fc2b324800070c17472a2c62fc3471e63673cc11a75
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x987ef77e619edaf8dff20aed16489ec3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000403b2747ffffffffffffffffffffffffffdc10abfaa7fffffffffffffffffffffffff3d79e685e880000000000000000000000494a0d06d14fc7ffffffffffffffffffff7b3184308aef3ee8000000000000000000b52ac5b0034a5ee727ffffffffffffffff1dcf7f88d9c4e77e3e38000000000000010e4bc09f1536400aaf6297ffffffffffff0ed38a0208336489ef985f97ffffffffffd014125e2ff692bb3ba14ba25800000002f51f1c44b6c93ba4152aff7028b7fffff98cf7b39edde9b132138ef2a5521747ffffffeaa82694a10384cf3108cea4aa16e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001d7fffffffffffffffffffffffffffffffd55280000000000000000000000000000033bd5d7ffffffffffffffffffffffffffff00b52907fffffffffffffffffffffffff8f61bd884f800000000000000000000001308991595dca8000000000000000000003599f7b41e71452⟩,37,84,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe137 : confirms patch137 z137 indicator .neg=true := by decide +kernel
lemma cell137 : Plane.Sweep system tests (Passed indicator .neg system tests) patch137 patch137 :=
  cell small checked137 rfl rfl probe137
def z138 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xebcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000006809d397fffffffffffffffffffffffffff31ba316d7ffffffffffffffffffffffff95d14e5a2ee80000000000000000000000e8ca242f3789b7fffffffffffffffffffeabe02ccee8d8b168000000000000000001962f3e0706b5f42da7fffffffffffffffe5fc056883d1451b9db380000000000000152f83b5d5c76c363be8017ffffffffffffa533406359dd004b6d964ab7fffffffffe46298b39f4aed16fac11e00fb800000004e0d6240f0f8f1bbf7a0444b09147fffff8567293562262aa47f8bba46a18041800070468d72de422e2f37e2f2fa108bac2c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x97be02c57a6b02410416f1995f07d164
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003ca958d7ffffffffffffffffffffffffffdefa0ae3c7fffffffffffffffffffffffff240eaa08e48000000000000000000000049038dd81c5027ffffffffffffffffffff7d6b468ef9ba9ca8000000000000000000b1803504949514fa27ffffffffffffffff223c95e66a5fda334d08000000000000010951cf6d6d2c1a13890757ffffffffffff14575512bcf446b4d47785a7ffffffffffcb64a5e85621e9fb100bb313a800000002f593b70b9d3f0a3dba1f5f345e97fffff992e26f940514a6c8205f7cf1473db7ffffffee75c923ace2f441d6cd2f13d11cb, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001c7fffffffffffffffffffffffffffffffd60d80000000000000000000000000000032b2b67ffffffffffffffffffffffffffff12187467fffffffffffffffffffffffff8f50fce82c8000000000000000000000012e91bc32150580000000000000000000035acf057fe55775⟩,25,57,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe138 : confirms patch138 z138 indicator .neg=true := by decide +kernel
lemma cell138 : Plane.Sweep system tests (Passed indicator .neg system tests) patch138 patch138 :=
  cell small checked138 rfl rfl probe138
def z139 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xeccc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000603ec957fffffffffffffffffffffffffff7ccdd7d57ffffffffffffffffffffffff955da2d59cb80000000000000000000000e4a1e3e2c2d897fffffffffffffffffffeb3fc96563f8e19b80000000000000000018baeca0550be50c2f7fffffffffffffffe6ab6b9ca78a5ced68b68000000000000014957c54fd927e031828dc7ffffffffffffabb9ecfd25aa70764d4690d7fffffffffe44cb75a018d93c2345a14a2a0800000004dba68d09af84c83f3d051c2f3937fffff8602f10b64453ef7f3e4cb9bdebd2780006fcc428dd2e6429157a811cd78be0128
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x96fe6d86d693a25572eebea6e02d8b61
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000039428c97ffffffffffffffffffffffffffe1bb03c8e7fffffffffffffffffffffffff0c9f9fa33b8000000000000000000000048ab202fc370a7ffffffffffffffffffff7fa6b52c78b74c48000000000000000000ade17ecd92916d84e7ffffffffffffffff2696e37905e71fc7f07800000000000001046d3c05bbbceb331de777ffffffffffff19c17d74d50917e985eabdf7ffffffffffc6d3f674dc862ec6a11feca96800000002f5efb570116d99adc9e7c2088b27fffff998ce0246ce2fbf2afa1d1a783ffde7ffffffc163c43d7268cd9b7b5d82515a08e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001c7fffffffffffffffffffffffffffffffd6c580000000000000000000000000000031adba7ffffffffffffffffffffffffffff2300bad7fffffffffffffffffffffffff8f43a9b4578000000000000000000000012ca39de47dde80000000000000000000035bfc997f16558a⟩,38,87,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe139 : confirms patch139 z139 indicator .neg=true := by decide +kernel
lemma cell139 : Plane.Sweep system tests (Passed indicator .neg system tests) patch139 patch139 :=
  cell small checked139 rfl rfl probe139
end PL01.Family.TwoQuery.Slate.Profit.Alpha
