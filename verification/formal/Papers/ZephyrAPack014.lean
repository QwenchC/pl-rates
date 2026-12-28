import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z140 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xedcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000058e9d1c7fffffffffffffffffffffffffffc235e3627ffffffffffffffffffffffff951b9cc377180000000000000000000000e0761a5df6f1b7fffffffffffffffffffebbf3843d1762bdb8000000000000000001816ea37686ecfa5767fffffffffffffffe75647b9ea76b2df293e8000000000000013ff83ad089f6f107274157ffffffffffffb2111a4b24a54a4d8a273337fffffffffe43871b4dd9a1e59b70b1caa18800000004d673028bec795d91cefa97258887fffff869e12ae80589228b87ebeeae9ed8380006f52931d8ea297da62e33adb904e4586
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x964034717560a85a11683041748eab0b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000036084047ffffffffffffffffffffffffffe4554f33e7ffffffffffffffffffffffffef6d6d52d5580000000000000000000000484999729f1c47ffffffffffffffffffff81d7d9d0ebf78c88000000000000000000aa5d5fde8b39357d37ffffffffffffffff2acf321cdce7dc7bb9d800000000000000ffa63237a9193b53e729f7ffffffffffff1f1c6d0fa21c2510e6acd4f7ffffffffffc24139fa620b4687515b7dda9800000002f6566af6a8d8267c2c0b26a25e57fffff99eba4b2db5c28d07374c7b6026f8080000003eb9fcf5108ea2ce120bc59148ed4, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001b7fffffffffffffffffffffffffffffffd77b80000000000000000000000000000030a71a7ffffffffffffffffffffffffffff34066267fffffffffffffffffffffffff8f3de29fc88000000000000000000000012a9a6cebfdeb80000000000000000000035d2838630e2495⟩,10,23,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe140 : confirms patch140 z140 indicator .neg=true := by decide +kernel
lemma cell140 : Plane.Sweep system tests (Passed indicator .neg system tests) patch140 patch140 :=
  cell small checked140 rfl rfl probe140
def z141 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xeecc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000005204b5c8000000000000000000000000000024888ae7ffffffffffffffffffffffff9507740fbad80000000000000000000000dc48a4fd851807fffffffffffffffffffec3c4df30f292f2b8000000000000000001776d9e152b62f7c467fffffffffffffffe7fcb5a08675cc1a3fde80000000000000136d7ed55006c236544efb7ffffffffffffb83a08ae68b4b6c2012b7767fffffffffe425bc0c997895643a7267d470800000004d13bd0ad2673445ad46201b0e487fffff87388da50ea58cfa54f9e189e8882080006ed97e7ba0f25ca865577f2b3368884d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9583543da464e7841f31894b09a41f37
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000032f54067ffffffffffffffffffffffffffe6cb0c3ec7ffffffffffffffffffffffffee2d3a2947c8000000000000000000000047d8ba3661f117ffffffffffffffffffff84091f8e559704a8000000000000000000a6e5a8dce0c3ad1ed7ffffffffffffffff2ef4e0ef599064ce329800000000000000faf3d3dde47d2fc1633cf7ffffffffffff245f273a62d0f56ab7f03827ffffffffffbdcaf45693798ac2ed0ddd7e3800000002f6a6b5de8f00f4adb1d34732ac47fffff9a4a727713bddecb5c33a094d1d13e800000096741141339e234fde6eeacbfd4dd, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001b7fffffffffffffffffffffffffffffffd82d8000000000000000000000000000002fa5b37ffffffffffffffffffffffffffff44995447fffffffffffffffffffffffff8f3bb0294e800000000000000000000001289930cfdc7a80000000000000000000035e51e4ddd30109⟩,29,67,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe141 : confirms patch141 z141 indicator .neg=true := by decide +kernel
lemma cell141 : Plane.Sweep system tests (Passed indicator .neg system tests) patch141 patch141 :=
  cell small checked141 rfl rfl probe141
def z142 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xefcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000004b8989080000000000000000000000000003d576f307ffffffffffffffffffffffff951d9a56d2a80000000000000000000000d81b3c70641317fffffffffffffffffffecb70a000d728d7080000000000000000016daa8d228e71a79a37fffffffffffffffe89ed0ad37c8deef00418000000000000012df538ae3ddd5c4057ae97ffffffffffffbe35f03948bad0516e568897fffffffffe4148af8a889e98d4f2e58f595800000004cc014159c2297383bf3e5401fb57fffff87d2617ec7865d75743638bbd5923c80006e610401245ed753e12750520627d551
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x94c7c9ace96808ffdb7f02de9833efd9
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003006e6b7ffffffffffffffffffffffffffe91dd03ad7ffffffffffffffffffffffffed0956faabc800000000000000000000004756d0b3fdfbd7ffffffffffffffffffff863e0292358aff78000000000000000000a37536ac810a34cae7ffffffffffffffff330d9e0ae500cd23f82800000000000000f652fc06f332bff1b71357ffffffffffff2985fbc98198da9f4cd9dc77ffffffffffb97ce260faf54c7d2f71fa71a800000002f6d40b001ad07da97974f5c521d7fffff9aa947b7120973a6bda6f68cc00132800000075ebcb0939fc1363962f83b67af26, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001a7fffffffffffffffffffffffffffffffd8dc8000000000000000000000000000002eac277ffffffffffffffffffffffffffff548596f7fffffffffffffffffffffffff8f3b26002780000000000000000000000126adb1c5773a80000000000000000000035f799e2667f053⟩,25,58,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe142 : confirms patch142 z142 indicator .neg=true := by decide +kernel
lemma cell142 : Plane.Sweep system tests (Passed indicator .neg system tests) patch142 patch142 :=
  cell small checked142 rfl rfl probe142
def z143 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf0cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000004572a71800000000000000000000000000073afe8487ffffffffffffffffffffffff955ab7d79c680000000000000000000000d3ef76e94f0cd7fffffffffffffffffffed2f6ce5d29118a18000000000000000001642443e2ccf8afe9e7fffffffffffffffe93cb3b9238a0b95e5df800000000000001254e82d75dd74400ef51c7ffffffffffffc40600e2ae71a8adde97dcc7fffffffffe404d35d7e4811a090097ea30d800000004c6c39c61ca12d0b4734c1945eb47fffff886b8dd47ef5a48f2209aa92acf0d580006de92306c7bd19892f4769a066b16b49
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x940d9189ec35464bf10da75fb730fac6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002d4422a7ffffffffffffffffffffffffffeb5027bfb7ffffffffffffffffffffffffebf3f2a89b18000000000000000000000046dccf615a6a57ffffffffffffffffffff8853015e9fa666a8000000000000000000a03917eb22c830f627ffffffffffffffff36ea9e046478725aeee800000000000000f1dbc93fd523d337ca7197ffffffffffff2eb3cf2c0747fe43091725f7ffffffffffb4ee11f53c718ed441b1e9347800000002f74e505e3c095d29e2e95d2b5717fffff9b081f903bd6cf9b2ecd2024a73b198000002a7742db314a56f97becd27f54f98d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001a7fffffffffffffffffffffffffffffffd98d8000000000000000000000000000002da31f7ffffffffffffffffffffffffffff659eed57fffffffffffffffffffffffff8f4b8c4cf28000000000000000000000012460eb8fe98a8000000000000000000003609f7ec9ce4d63⟩,3,7,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe143 : confirms patch143 z143 indicator .neg=true := by decide +kernel
lemma cell143 : Plane.Sweep system tests (Passed indicator .neg system tests) patch143 patch143 :=
  cell small checked143 rfl rfl probe143
def z144 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf1cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000003fbab0c8000000000000000000000000000a59b24257ffffffffffffffffffffffff95bba88a87780000000000000000000000cfc6ca32735cc7fffffffffffffffffffeda577faaba6523c80000000000000000015ad9960f1b2047c7b7fffffffffffffffe9d67919f23df7d4146e8000000000000011ce23bc440d9ee967de967ffffffffffffc9ab62b86d9508b4b0b23a87fffffffffe3f68a6a8dbac9541c48166a8b800000004c18327872e2b7c3358bf73d76c57fffff89041247e1e82ac07e1aea3385b38f80006d71dae4d72827966f1d59f9222e105c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9354a8a8605377115c7dc32d91937d42
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002a9a44b7ffffffffffffffffffffffffffed61a1ac97ffffffffffffffffffffffffeb04e6031a280000000000000000000000463b394f59fed7ffffffffffffffffffff8a8e6b7157b8f4a80000000000000000009cd6435edcbe7229d7ffffffffffffffff3aeb40779fc101dc932800000000000000ed5ca6d1689277d7813be7ffffffffffff33a29deae2f8344d8ce02167ffffffffffb0f23e8edba7efaf32ae07677800000002f733c741cf54b095848fdfe69fd7fffff9b66ff66b84a4eec5e5fb721abcc63800000181e3b637458f4d61f83186a558058, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000197fffffffffffffffffffffffffffffffda348000000000000000000000000000002cb9bd7ffffffffffffffffffffffffffff7438ac17fffffffffffffffffffffffff8f4d50b01380000000000000000000000122a43f5c8ac8800000000000000000000361c349b93a3c20⟩,41,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe144 : confirms patch144 z144 indicator .neg=true := by decide +kernel
lemma cell144 : Plane.Sweep system tests (Passed indicator .neg system tests) patch144 patch144 :=
  cell small checked144 rfl rfl probe144
def z145 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf2cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000003a5c8918000000000000000000000000000d35e648b7ffffffffffffffffffffffff963d795c54980000000000000000000000cba28da4b8de07fffffffffffffffffffee192d5e80bf7039800000000000000000151c9583ef101412db7fffffffffffffffea6c3aa21a623a1c93b680000000000000114aedd304a2b6d97d5f917ffffffffffffcf273610a48a17211adbe2a7fffffffffe3e9a5985563484249ec814a9a800000004bc40268ba4cc1e536c4ea7da56d7fffff899bee833568982c87b9f21298118480006cfb2af344b95b6cf9ab1da926396e6d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x929d0be4eeaac3b5a42147a589caf753
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000028130937ffffffffffffffffffffffffffef54ca17b7ffffffffffffffffffffffffea2aefcca90800000000000000000000004591e8339bcc77ffffffffffffffffffff8cc287f9e86868380000000000000000009986fda0cf210e64e7ffffffffffffffff3ed2d77cf5a465fa96b800000000000000e8f51ae5f5a39772b886b7ffffffffffff387efea5a03531ca204a52d7ffffffffffad025f788ebad9c7109d49f38800000002f7149cae9d4e90a7eb9fec5713a7fffff9bc5df9bffd75d769ebb66a290f34a80000009be42462692fbc63727e05e918c3d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000197fffffffffffffffffffffffffffffffdad88000000000000000000000000000002bd1f47ffffffffffffffffffffffffffff82aea197fffffffffffffffffffffffff8f53faccfa80000000000000000000000120de84f012cc800000000000000000000362e5317fb4f4cf⟩,20,47,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe145 : confirms patch145 z145 indicator .neg=true := by decide +kernel
lemma cell145 : Plane.Sweep system tests (Passed indicator .neg system tests) patch145 patch145 :=
  cell small checked145 rfl rfl probe145
def z146 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf3cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000355352a8000000000000000000000000000fd3b2d887ffffffffffffffffffffffff96dd658b09180000000000000000000000c783fc0401f397fffffffffffffffffffee8a8fea3c4cb379800000000000000000148f26048a6cf5a39d7fffffffffffffffeafe11a1571aad6c49a28000000000000010cb2ea6d42038f79a11c87ffffffffffffd47a93ba2710165dd6ab5f27fffffffffe3de1aa677616025fe9f2b71d7800000004b6fadb3e2ee3bed7aa15744aeff7fffff8a332239176977bb838fde5f7732fe80006c851289b100bf776e0b14104ecac62c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x91e6b8251f1c184f404b6789a46fc8e3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000025acc597fffffffffffffffffffffffffff12b3aa9e7ffffffffffffffffffffffffe964c0d3a338000000000000000000000044e1ba53e0ad77ffffffffffffffffffff8eeefaf56ae0dae8000000000000000000964b2bcae513edc847ffffffffffffffff42a1cf2cfe3006e5a20800000000000000e4a48eb535bb0282c40737ffffffffffff3d49a48a7852cbfdb1763fc7ffffffffffa91daea00e01a2f784e516a57800000002f6f16fea2e33fea2da7589059fc7fffff9c24bedae4068c4a2933928efa7afb7fffffff950f3115e0fa864a105b129d1767, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000187fffffffffffffffffffffffffffffffdb7a8000000000000000000000000000002aeba27ffffffffffffffffffffffffffff910241c7fffffffffffffffffffffffff8f5fade2518000000000000000000000011f0f31d7e40e8000000000000000000003640533524b2bdc⟩,39,92,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe146 : confirms patch146 z146 indicator .neg=true := by decide +kernel
lemma cell146 : Plane.Sweep system tests (Passed indicator .neg system tests) patch146 patch146 :=
  cell small checked146 rfl rfl probe146
def z147 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf4cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000309a6d18000000000000000000000000001236f742f7ffffffffffffffffffffffff9798d423af280000000000000000000000c36c3541b23517fffffffffffffffffffeef9a32037313fef80000000000000000014053859a067fb0bd67fffffffffffffffeb8c16e5475c0ac2532e80000000000000104ecf0326bec3fa6250f57ffffffffffffd9a68d2bf3d82d38306eea97fffffffffe3d3df99dd949eb71cfffdfb1e800000004b1b3858841d92773040bba6a4987fffff8ac9ad24414215ebfe401f4fcab51980006c0f90ff733f11d19f7fc36b6788bb95
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9131aa57420e402c938e33daec241aab
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002365e117fffffffffffffffffffffffffff2e67a4ff7ffffffffffffffffffffffffe8b119c1abf80000000000000000000000442b8312a04b27ffffffffffffffffffff91136d7f87cc7dd80000000000000000009322b31777729d5197ffffffffffffffff4658908f815b0985e42800000000000000e06a6d74d5f2ab61f304e7ffffffffffff420345d58212892068f9f487ffffffffffa5435d202bad902a845459c7d800000002f6cae9cb683823f6a8961e161dd7fffff9c839bb4aa488e20ec7736004e57ee7ffffff9e5f8137179f405636703472e6f80, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000187fffffffffffffffffffffffffffffffdc1a8000000000000000000000000000002a06a07ffffffffffffffffffffffffffff9f3508f7fffffffffffffffffffffffff8f70919f348000000000000000000000011d35aedddc96800000000000000000000365234d804ad36d⟩,19,45,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe147 : confirms patch147 z147 indicator .neg=true := by decide +kernel
lemma cell147 : Plane.Sweep system tests (Passed indicator .neg system tests) patch147 patch147 :=
  cell small checked147 rfl rfl probe147
def z148 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf5cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000002c2d72680000000000000000000000000014635cb577ffffffffffffffffffffffff986d559f86c80000000000000000000000bf5c4026bcefe7fffffffffffffffffffef666b1d9b4e2d01800000000000000000137eba18951a8bf9ce7fffffffffffffffec1662ba322b29cfcc28800000000000000fd5b846bdfe0284c685297ffffffffffffdeac2cb3b62e2201a87dbfa7fffffffffe3caeabae97c50a30e320cd209800000004ac6a637a994d55ac85cd42f00de7fffff8b5f8f074bcb1401a56f50ac8e190980006b9aa5aba1631524801ba0daa220ce97
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x907ddf7259f460b10eeb3d27d943c930
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000213deaa7fffffffffffffffffffffffffff4889056f7ffffffffffffffffffffffffe80c4017bdc800000000000000000000004374907a358a17ffffffffffffffffffff932912fcc4b61f580000000000000000009015c143a3503c1f87ffffffffffffffff49ef0351e62a6aeca31800000000000000dc4a06c96fe5863ce4cc47ffffffffffff46b4457ab0777737ede5da87ffffffffffa15d8584ecd24f91982a990fa800000002f6b7bd4ab004ddbe7fe7d4fa99b7fffff9ce274aad4bea4ab176b05506ab39f8000000226b3cad8205c9916b08a87574b11, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000177fffffffffffffffffffffffffffffffdcba800000000000000000000000000000291e227ffffffffffffffffffffffffffffad9f8677fffffffffffffffffffffffff8f8a83cafd8000000000000000000000011b39317ead3a8000000000000000000003663f7f2349593b⟩,29,69,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe148 : confirms patch148 z148 indicator .neg=true := by decide +kernel
lemma cell148 : Plane.Sweep system tests (Passed indicator .neg system tests) patch148 patch148 :=
  cell small checked148 rfl rfl probe148
def z149 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf6cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000002808347800000000000000000000000000165c58e747ffffffffffffffffffffffff9958a19f53380000000000000000000000bb550be66f3737fffffffffffffffffffefd0ec8caf1c614980000000000000000012fb98f9f3377308f37fffffffffffffffec9d0cebecbe38a7b2c3800000000000000f5fd460a33743016a7e2f7ffffffffffffe38c75a355217ed3c6c35e77fffffffffe3c33293af99966a3d12350da6800000004a71fb159b2ed11802eb78a632b87fffff8bf4c7ac750fceb3a0fcfc0cb23edd80006b264fe517cbc964267400e2f49c395e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8fcb547604d15ad704e5fe6d50961f9e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000001f302937fffffffffffffffffffffffffff6112a56e7ffffffffffffffffffffffffe77cafa86aa8000000000000000000000042b01474841267ffffffffffffffffffff95430b454f5fd6d80000000000000000008d0b659d804c17b3d7ffffffffffffffff4d7f03b0c3df83e0747800000000000000d837219af4e2b27c2a7f77ffffffffffff4b46678059c9dde28d573bc7ffffffffff9daa683b0e42dc640dbfce575800000002f676ad2471387e192dce6dcde507fffff9d4147cf90fb1244af565c177a69ca7ffffffd239244efc60ecc5d8849305c672f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000177fffffffffffffffffffffffffffffffdd54800000000000000000000000000000283fec7ffffffffffffffffffffffffffffbb3e2c77fffffffffffffffffffffffff8fa2a341e5800000000000000000000001196173c073c880000000000000000000036759cb6e55a9e8⟩,18,43,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe149 : confirms patch149 z149 indicator .neg=true := by decide +kernel
lemma cell149 : Plane.Sweep system tests (Passed indicator .neg system tests) patch149 patch149 :=
  cell small checked149 rfl rfl probe149
end PL01.Family.TwoQuery.Slate.Profit.Alpha
