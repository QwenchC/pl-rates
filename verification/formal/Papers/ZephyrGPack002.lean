import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z020 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1ef00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb1800000000000000000000000000000000b038000000000000000000000000000045b55557ffffffffffffffffffffffffff5d56e57517fffffffffffffffffffffffd440df38bd3a800000000000000000000101c2243acc9e43800000000000000000007cab638b1b51e7bc7fffffffffffffffed8d6f5de8a74468f5888000000000000023ace62e257e85f0b015c28000000000011c6dbe1e4eb46d591addc0cd7ffffffff9d7ea9661f7fbdf5385e1a409827ffffff1c87d22f0ac1d211346a4a262d08c8000f8d5418aff82ef04d17ef70c4c59c336
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e41dca72ebba58126cb2e1365dd75788
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffed8000000000000000000000000000000006c08000000000000000000000000000010a8fce7ffffffffffffffffffffffffffd382d6bb27ffffffffffffffffffffffff5b1e19110fe800000000000000000000047658b0d6059158000000000000000000007dc33fa5839aa477ffffffffffffffffa81335ccdc0063e32f9800000000000000ecf3041541c09e4a03a1380000000000063d38dca72ad4cc4bcb0bbf47ffffffffca1a62c627f3147980c42c83e397ffffff8b095f17493588cc140e74f8ceb9b80000005d4ecbcd333af1e22042cbcb7fbf1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcfc27ffffffffffffffffffffffffffffed093e6800000000000000000000000000ddf85e8ec8000000000000000000000001d39f48eeabd80000000000000000000020e88d570bed343⟩,69,71,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe020 : confirms patch020 z020 indicator .falls=true := by decide +kernel
lemma cell020 : Plane.Sweep system tests (Passed indicator .falls system tests) patch020 patch020 :=
  cell small checked020 rfl rfl probe020
def z021 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1f100000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb28000000000000000000000000000000007578000000000000000000000000000045bba3e7ffffffffffffffffffffffffff60101c6d57fffffffffffffffffffffffd3e6242e501e80000000000000000000010062bf42f40e2d8000000000000000000083b2e64ebc5258147fffffffffffffffed90707d9416e5d0a9fe800000000000002350b0cc376ea4934f69f18000000000011cfbb947418d3aa89d8c4d747ffffffff9db40b4f145b9b3a10820d6384e7ffffff1bc304df501c6dd6a0103b4cdd14d8000f8c703e1299b55ac58565fa32f7863ee
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e3e7eb7723f45d850b20126899b7a0fe
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffed8000000000000000000000000000000005e08000000000000000000000000000010ad5407ffffffffffffffffffffffffffd42986d017ffffffffffffffffffffffff5990a09575580000000000000000000004712b67d47e8f08000000000000000000009ced953ab572f337ffffffffffffffffa81685f17923507bd6f800000000000000eb3b6c1cb3bbe321c8fb5800000000000640e9398209275fe89e7de827ffffffffca2d1ffb00c8ea96f3a186fcc047ffffff8a9da698322fd7e9578573c6f290e7ffffffe8224b8568102cbaca2e376ff6553, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd00f7ffffffffffffffffffffffffffffecfd38a800000000000000000000000000ddbf683c98000000000000000000000001d55b00bb7a180000000000000000000020ea61d43a40aa5⟩,69,71,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe021 : confirms patch021 z021 indicator .falls=true := by decide +kernel
lemma cell021 : Plane.Sweep system tests (Passed indicator .falls system tests) patch021 patch021 :=
  cell small checked021 rfl rfl probe021
def z022 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1f300000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb38000000000000000000000000000000003b38000000000000000000000000000045bf6f17ffffffffffffffffffffffffff62c985e237fffffffffffffffffffffffd38cf1622f498000000000000000000000ff008a93ae57e8800000000000000000008ab0c3716defaa197fffffffffffffffed939bad6910811ceb9b8000000000000022f48ad9283de03765417d8000000000011d8843b94450937f0c77f5007ffffffff9de987b48ec790e75d4cbc8890a7ffffff1afea26def6c095fd49fd2e22a9ad8000f8b8b9edd5644041f2695bfd449b0d68
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e3b1e3f0be51463fcdf87280ccbdfd5e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffed8000000000000000000000000000000005028000000000000000000000000000010b1b957ffffffffffffffffffffffffffd4cecf3727ffffffffffffffffffffffff58025d2f93a800000000000000000000046c1a34cb6cb1f800000000000000000000bc0645672208ede7ffffffffffffffffa8179f30f21abbf1d10800000000000000e98893b23b2db1b136e42800000000000644bca801a5390699bd06c0c7ffffffffca401638d264bdea17d99b324987ffffff8a3213b8422e7ab92900f75dd870c80000004b975739571ca9dc9692034515259, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd05b7ffffffffffffffffffffffffffffecf14f5800000000000000000000000000dd79257a48000000000000000000000001d6fc955545780000000000000000000020ec3805b8b6095⟩,34,35,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe022 : confirms patch022 z022 indicator .falls=true := by decide +kernel
lemma cell022 : Plane.Sweep system tests (Passed indicator .falls system tests) patch022 patch022 :=
  cell small checked022 rfl rfl probe022
def z023 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1f500000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb38000000000000000000000000000000000168000000000000000000000000000045c0bba7ffffffffffffffffffffffffff658308c9a7fffffffffffffffffffffffd33546e9b3c48000000000000000000000fd9b926f4ca58e8000000000000000000091a4e77013e648697fffffffffffffffed96f0b34b1a3d0d9e4a8000000000000022987526b7a581e622dbac8000000000011e135db3b65a4111375499f57ffffffff9e1f1e51725a6f95f45475edb4b7ffffff1a3aab0f9c9d60b2c297933a832a78000f8aa63b7b269a5c7464aedbe2774ebfa
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e37bb4078438837686a4026f415acfda
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffed8000000000000000000000000000000004268000000000000000000000000000010b4df77ffffffffffffffffffffffffffd575d0b157ffffffffffffffffffffffff568091e78c78000000000000000000000466d43c9dbfbd7800000000000000000000dae88efc718aa037ffffffffffffffffa81c640fe42cd3f705e800000000000000e7d1156d2789eb2280f088000000000006485f5b4bf12f661263cb5f27ffffffffca52e9e48ed7740b846e35190417ffffff89c6a6b68e3612909ecc2f6dce8ca7ffffffd593b14d77f6370ac088ad9275c8f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd0a77ffffffffffffffffffffffffffffece56fb800000000000000000000000000dd3fe79418000000000000000000000001d8b74e6843a80000000000000000000020ee0fdfb41f1f1⟩,34,35,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe023 : confirms patch023 z023 indicator .falls=true := by decide +kernel
lemma cell023 : Plane.Sweep system tests (Passed indicator .falls system tests) patch023 patch023 :=
  cell small checked023 rfl rfl probe023
def z024 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1f700000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb47ffffffffffffffffffffffffffffffffc7f8000000000000000000000000000045bf8e77ffffffffffffffffffffffffff683c8c49e7fffffffffffffffffffffffd2df24cc2e7d8000000000000000000000fc33e31892b70580000000000000000000988f3f1d63fd4be57fffffffffffffffed9a6f54a9a90b5c30cc80000000000000223c708581ad6fd8ad552f8000000000011e9d07793bbe5064761342c67ffffffff9e54cee0aedb6c95d97ed0f408e7ffffff19771ef8817073b57ffb7314c78ba8000f89c0145737e6a8358d7fe5823aa47af
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e3455be349567ad92abbf9f43ac2cd96
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffed80000000000000000000000000000000034b8000000000000000000000000000010b81ae7ffffffffffffffffffffffffffd61b6000a7ffffffffffffffffffffffff54fdae69b008000000000000000000000461ab818947ca0800000000000000000000f9bb5c9fdb5f8fa7ffffffffffffffffa81eda8f96089a4cf9c800000000000000e61e640bc38161e98622b80000000000064c268bb9c4e6f4dcdadd7427ffffffffca65f87d97dd0c82c22962011b27ffffff895b5f8ed3ceb6e8b63087d291d4180000003e93cf0774c694479198b439939d5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd0f47ffffffffffffffffffffffffffffecd9ad1800000000000000000000000000dcf8fc49b8000000000000000000000001da56eeed4ad80000000000000000000020efe96926106b2⟩,67,69,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe024 : confirms patch024 z024 indicator .falls=true := by decide +kernel
lemma cell024 : Plane.Sweep system tests (Passed indicator .falls system tests) patch024 patch024 :=
  cell small checked024 rfl rfl probe024
def z025 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1f900000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb47ffffffffffffffffffffffffffffffff8f08000000000000000000000000000045bbec77ffffffffffffffffffffffffff6af5f7ba27fffffffffffffffffffffffd28a8b0303978000000000000000000000fac988d2470e1a800000000000000000009f6fb7a1e7a0af147fffffffffffffffed9e175682239b51b2518000000000000021e07dc4fc6cdec97353948000000000011f25414fb8b5cacbcbe04b1b7ffffffff9e8a991d40de96d036c078e0df97ffffff18b3fe5c3d91839132eab0121bfc48000f88d929dceb3bdfd151948fac5a3b4d7
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e30edbabeb59239ad846775aaf9da54d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffed8000000000000000000000000000000002718000000000000000000000000000010ba13f7ffffffffffffffffffffffffffd6c29b6787ffffffffffffffffffffffff5387954638b800000000000000000000045c4d92aca26e080000000000000000000118544b3862c6a567ffffffffffffffffa82510d156581762d3c800000000000000e4670d8bb7786d6ddf4fd80000000000064fbb969299690fb4694bea37ffffffffca78e25282a629534a3d6db42107ffffff88f03e67d963cebd5709e2c6da7fe7ffffffc7b99adbd27f65e620f4a20c00761, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd1407ffffffffffffffffffffffffffffeccdf3a800000000000000000000000000dcbf77b608000000000000000000000001dc10a76727480000000000000000000020f1c49cfad0bcf⟩,67,69,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe025 : confirms patch025 z025 indicator .falls=true := by decide +kernel
lemma cell025 : Plane.Sweep system tests (Passed indicator .falls system tests) patch025 patch025 :=
  cell small checked025 rfl rfl probe025
def z026 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1fb00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb57ffffffffffffffffffffffffffffffff5698000000000000000000000000000045b5dab7ffffffffffffffffffffffffff6daf32a357fffffffffffffffffffffffd2377979c63f8000000000000000000000f95c8fdec3f72a80000000000000000000a6463e7bfa6fb7f87fffffffffffffffeda1e87d61e54cd3bbca8000000000000021849db375d5120b37a7128000000000011fac0b804d028547da1d25497ffffffff9ec07cc232606f356faa932febc7ffffff17f1496de6b348229389d7e029c198000f87f17c77d507a8f6d0c888bf79ec768
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e2d8338951accc9dd8bd9c696ff6da38
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffee80000000000000000000000000000000019a8000000000000000000000000000010bc29d7ffffffffffffffffffffffffffd7685a95d7ffffffffffffffffffffffff521012ac27480000000000000000000004570e0df10e9f980000000000000000000136e0104fcbb6c447ffffffffffffffffa828e0516b8020b4fbe800000000000000e2b49111be2ddc70e4b76800000000000653769a9e670621dd92375b57ffffffffca8c09122a82a3ec70523368fc07ffffff88854352025cd93eb599a010a8a088000000368e860f718ce8a8ae850b13c815f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd18c7ffffffffffffffffffffffffffffecc257a800000000000000000000000000dc77e08048000000000000000000000001ddae466239c80000000000000000000020f3a17c4f02915⟩,33,34,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe026 : confirms patch026 z026 indicator .falls=true := by decide +kernel
lemma cell026 : Plane.Sweep system tests (Passed indicator .falls system tests) patch026 patch026 :=
  cell small checked026 rfl rfl probe026
def z027 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1fd00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb67ffffffffffffffffffffffffffffffff1e98000000000000000000000000000045ad5e47ffffffffffffffffffffffffff706824c147fffffffffffffffffffffffd1e5f00e54e88000000000000000000000f7ed047f89720e80000000000000000000ad12c17fc5c5ad507fffffffffffffffeda5e28d684111b3a578800000000000002128d11e11862a3a907dfe800000000001203166574f4a2f0482004cfe7ffffffff9ef6798a9b60a30f60d454d78747ffffff172f006008aa5bbd7446daba7411a8000f87090c93bc886aa865e419d82f8dcc0
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e2a163a36d390c716bdd2f5f62ffbb9f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffee8000000000000000000000000000000000c48000000000000000000000000000010bcfa37ffffffffffffffffffffffffffd80fb8c4c7ffffffffffffffffffffffff50a5aefd24d800000000000000000000045198e10b7e237800000000000000000001552e5f2f662f2c67ffffffffffffffffa830848fd41d98d30bd800000000000000e0fd70422d846a2b44af5800000000000656fdfe94526f24aea7c82b37ffffffffca9f08c2c76f98d42bf8350fbc17ffffff881a6e62139cd1cbcd0423dad698a7ffffffbede5bbedf0b9e1f9cba7cc433247, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd1d87ffffffffffffffffffffffffffffecb6c46800000000000000000000000000dc3e162598000000000000000000000001df66fc5ea9480000000000000000000020f58006fa04bcd⟩,33,34,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe027 : confirms patch027 z027 indicator .falls=true := by decide +kernel
lemma cell027 : Plane.Sweep system tests (Passed indicator .falls system tests) patch027 patch027 :=
  cell small checked027 rfl rfl probe027
def z028 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1ff00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb67fffffffffffffffffffffffffffffffee708000000000000000000000000000045a27c57ffffffffffffffffffffffffff7320b60307fffffffffffffffffffffffd195ee90f60b8000000000000000000000f67af2f4cfff0880000000000000000000b3d52ed73943063e7fffffffffffffffedaa054a48842b304d598000000000000020cd18d0c6ae0203efdd5580000000000120b552244868c72db0f155027ffffffff9f2c8f31a27be697661d869c7f67ffffff166d2364a589db857728104fe8aeb8000f861fda9c9b437d54a5a19e9826c8e9e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e26a6c22381ddbcc8bf47881a5e93436
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffee7fffffffffffffffffffffffffffffffffef8000000000000000000000000000010bdeee7ffffffffffffffffffffffffffd8b59122a7ffffffffffffffffffffffff4f398c76ee4800000000000000000000044c435178cd49380000000000000000000173720230c5ddb107ffffffffffffffffa835a8b4cdddd7c7950800000000000000df4b366354fa33c868e7880000000000065aace95f1815aa177423e957ffffffffcab24776248bd2658785781ea827ffffff87afbfb6249756a97268fb81a7fe3800000033d63eecefd98ff4323555d23b84d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd2257ffffffffffffffffffffffffffffecab4f1800000000000000000000000000dbf5cf5ff8000000000000000000000001e1028b9e68680000000000000000000020f7603a389c752⟩,65,67,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe028 : confirms patch028 z028 indicator .falls=true := by decide +kernel
lemma cell028 : Plane.Sweep system tests (Passed indicator .falls system tests) patch028 patch028 :=
  cell small checked028 rfl rfl probe028
def z029 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x20100000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb77fffffffffffffffffffffffffffffffeaff8000000000000000000000000000045953a27ffffffffffffffffffffffffff75d8ce8bf7fffffffffffffffffffffffd14774c4754b8000000000000000000000f506677d1c532e80000000000000000000ba8d7502005d5c7e7fffffffffffffffedae50774bf8b1c018d480000000000000207175965df1181e58a81a8000000000012137cf39eebaa25207e8a0347ffffffff9f62bd727d84ee374d50806da6a7ffffff15abb2ad35c13a9add97b1c0c0bb08000f8535e6fe9c7b78294603bd792efd29c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e2334d2db570db2f44c089070276caed
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffee7fffffffffffffffffffffffffffffffff1c8000000000000000000000000000010bd9ac7ffffffffffffffffffffffffffd95cfb4c27ffffffffffffffffffffffff4ddadff157b8000000000000000000000446b79f3df0d73800000000000000000001917476dfbfe43f07ffffffffffffffffa83eb77ba201f635cd4800000000000000dd945908c7eafb9d1bea480000000000065e26a86ed7a8453e23a00ea7ffffffffcac55cb5361e2390b8ff4c6d7127ffffff8745375893127a4216c13b84e69f27ffffffbb50b74616723f0be72c9471c7891, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f7fffffffffffffffffffffffffffffffd2717ffffffffffffffffffffffffffffec9fe1f800000000000000000000000000dbbbc024d8000000000000000000000001e2ba3d33a3c80000000000000000000020f94218a6b2aff⟩,65,67,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe029 : confirms patch029 z029 indicator .falls=true := by decide +kernel
lemma cell029 : Plane.Sweep system tests (Passed indicator .falls system tests) patch029 patch029 :=
  cell small checked029 rfl rfl probe029
end PL01.Family.TwoQuery.Slate.Profit.Gamma
