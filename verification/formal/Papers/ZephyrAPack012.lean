import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z120 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd9cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000166e6f7d7ffffffffffffffffffffffffff41cdc8fc07ffffffffffffffffffffffffd6b40318c89800000000000000000000012482b6a1442467fffffffffffffffffffe035cb388621749280000000000000000028314c35db14556b177fffffffffffffffd616e8ed7066b78c3bb58000000000000023420970804f6ac63fc3797ffffffffffff099619ecf66a51a191f1f0b7fffffffffe73bc031e7b6e0483e9286f35180000000539ff1625a414a09492b7b16c3837fffff7a072fa5ad22c7aea03a8aced2db378000794a7ee4cc6d49b1e601e3bbbab451a3
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa62e8c3b5f42e5a45f66d1ff61dac630
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000009f9f3907ffffffffffffffffffffffffff89598305e800000000000000000000000029462e83617800000000000000000000003e811c32aaa7d7ffffffffffffffffffff57e36dfa96271bb8000000000000000000fc1ec9a0b505b365d7fffffffffffffffec3ecee8ec3fadc596c680000000000000172aeb7c24d3177a5b63977fffffffffffea179339bd74ac0933654ceb800000000002f1369a4ca6a751f49dde6880800000002e24a9c24deb5f5bf65ed16dbe657fffff9296b4b1a53a4e3eb15b109c4bd17c80000005d2259b396651ce748fdfe34aa23d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000287fffffffffffffffffffffffffffffffc6cd800000000000000000000000000000480e4b7fffffffffffffffffffffffffffd9fb55807fffffffffffffffffffffffff93781430b4800000000000000000000001529dc07c34748000000000000000000003444605535bd029⟩,9,19,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe120 : confirms patch120 z120 indicator .neg=true := by decide +kernel
lemma cell120 : Plane.Sweep system tests (Passed indicator .neg system tests) patch120 patch120 :=
  cell small checked120 rfl rfl probe120
def z121 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xdacc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000151149137ffffffffffffffffffffffffff521c823137ffffffffffffffffffffffffcee27bbe1e28000000000000000000000122be11a1503e67fffffffffffffffffffe0d9d91af9cd0dbe80000000000000000027358b70f229ef51737fffffffffffffffd72ccde29ea8bdcfd7bb800000000000002249d80612b6eb6e74a9c47ffffffffffff1473c9bbcf00ece543ff2317fffffffffe6ff830c035b390118d3ba09c280000000535549995cafe9b30548c6d2a2807fffff7aae24fec7434da868ab7b52e39aa8800078c4d99b8ff97289cff45b3aa5fc34e6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa554202dc08f08022ed4cb14f1e672b0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000097bb8837ffffffffffffffffffffffffff9076a68618000000000000000000000000244ad92f53b800000000000000000000004048d82e234367ffffffffffffffffffff59a60b5a60cfab48000000000000000000f787e899f0f4cf5c87fffffffffffffffeca0b978ffceb35b8bb28000000000000016bda4ad1e1a384ade099c7fffffffffffea8cd59ebad2f334225e9b308000000000028a1de14302638b6de93f7616800000002e40417325be238107c1790276447fffff92f318491aaefe41d8736cc1aaca4e80000002fabed3a449bd1cfcf0ebbcccd077, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000287fffffffffffffffffffffffffffffffc7c780000000000000000000000000000046b7c27fffffffffffffffffffffffffffdb7985a27fffffffffffffffffffffffff930e108587800000000000000000000001509b79d8fa5c80000000000000000000034597add73e03e6⟩,25,53,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe121 : confirms patch121 z121 indicator .neg=true := by decide +kernel
lemma cell121 : Plane.Sweep system tests (Passed indicator .neg system tests) patch121 patch121 :=
  cell small checked121 rfl rfl probe121
def z122 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xdbcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000013c675047ffffffffffffffffffffffffff616c4b1f17ffffffffffffffffffffffffc7becf96ac68000000000000000000000120aeabc0a8a8c7fffffffffffffffffffe17cd308e0bb3561800000000000000000263ee6e7524ef11a397fffffffffffffffd83be27a4222b0511925800000000000002158157668b0818c1fc5657ffffffffffff1f04ec7c225c21413c043047fffffffffe6c5f3b5b82915a4459cd8e0cd800000005309f1226da4b4d27483bdcd8e487fffff7b5484564a907cf1298a5622fb40558000783fdafcc9467c5264a5e44bb03d95f1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa47b51db218a7a73c706e78e4f4cdd4c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000090300277ffffffffffffffffffffffffff973a9fd8580000000000000000000000001f99aeb20a08000000000000000000000041e0df3aa83c37ffffffffffffffffffff5b786f4702a0f278000000000000000000f2fdebb8b23a92e607fffffffffffffffed00c6cf3d38835a98598000000000000016527733ba5200b50e77ad7fffffffffffeb002a45e5fce1446283eda080000000000224b462a33e14190065f0c0a4800000002e5ab2453859223abe3b492d5cf27fffff934fb2ac9e3b5c179a7dd5dd31497780000001786c3f0946a697a7b60f558f341a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000277fffffffffffffffffffffffffffffffc8bc80000000000000000000000000000045658b7fffffffffffffffffffffffffffdcf203fd7fffffffffffffffffffffffff92aa289d708000000000000000000000014e9632f744eb800000000000000000000346e74cba3579b9⟩,31,66,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe122 : confirms patch122 z122 indicator .neg=true := by decide +kernel
lemma cell122 : Plane.Sweep system tests (Passed indicator .neg system tests) patch122 patch122 :=
  cell small checked122 rfl rfl probe122
def z123 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xdccc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000128d1cc77ffffffffffffffffffffffffff6fca909bc7ffffffffffffffffffffffffc13e54b97ad800000000000000000000011e5b19c2b14b47fffffffffffffffffffe21e90d49312529b800000000000000000254d555628bdfe19ce7fffffffffffffffd9444a5a4b6d57d6cf4380000000000000206c994a6338e2eca809cd7ffffffffffff294b7e7a1ecd9e2a68eb65a7fffffffffe68eff4b8f761a6f57778290128000000052bdefea86f47757aa4cf65598d97fffff7bfa4c52d192eb4268920995b6700e800077bb8271c8b8af6b6f35fddb81332760
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa3a41d47ec4f04cadbd2a9a463fe1a40
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000088f70c17ffffffffffffffffffffffffff9daa8248780000000000000000000000001b2f7fd96a2800000000000000000000004349d73f8e2527ffffffffffffffffffff5d5c95c0bbf36238000000000000000000ee7c785754dd47b267fffffffffffffffed5f5212d5060cfc621a8000000000000015e91cc95b9576f17de1987fffffffffffeb718467dd5e55ef193768e9800000000001c17438c211fef062670dfc97800000002e736a4ae142bbe04816c2eeaa027fffff93ac811a088d5390ee6de1bd89b8087ffffffe026f8137d83b17ee0bcde39b83d5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000267fffffffffffffffffffffffffffffffc9ad8000000000000000000000000000004419677fffffffffffffffffffffffffffde61f7947fffffffffffffffffffffffff924c022b198000000000000000000000014c971dd4661c80000000000000000000034834e29f2ae2b9⟩,29,62,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe123 : confirms patch123 z123 indicator .neg=true := by decide +kernel
lemma cell123 : Plane.Sweep system tests (Passed indicator .neg system tests) patch123 patch123 :=
  cell small checked123 rfl rfl probe123
def z124 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xddcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000116471777ffffffffffffffffffffffffff7d44217517ffffffffffffffffffffffffbb56f18055c800000000000000000000011bc9889eaad0e7fffffffffffffffffffe2beede6a1d847808000000000000000002460cc47b5428b5aa97fffffffffffffffda4628e39462483165ce800000000000001f873bdffbde4039991d7c7ffffffffffff33496f7e0f98dade1002a387fffffffffe65a936793c3f3ec37bc8d73b68000000052714da6b519fe3a3b0ea22361347fffff7c9f7baa989abd7c134a982723543680007737cf628d2912c50540d076517532c2
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa2ce7e832a622823f4256091a98c28f4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000008210b9e7ffffffffffffffffffffffffffa3c8654a28000000000000000000000000170856052e88000000000000000000000044891be674d797ffffffffffffffffffff5f4c401648c01238000000000000000000ea0a5fea48ca7c9127fffffffffffffffedbbef1940598e370a3b800000000000001581dac549534694e116d37fffffffffffebe1097e37e879daaae263808000000000015fae2b2e680872cbbeeacb9b800000002e8b33bd7f45346de9724ab14b4e7fffff940980d889222577d1e61b92208a307ffffffcdf41d9009ae42703739eb58c520f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000257fffffffffffffffffffffffffffffffca9a80000000000000000000000000000042d0e57fffffffffffffffffffffffffffdfcd3d497fffffffffffffffffffffffff91f3df597c8000000000000000000000014a9265d5f63a800000000000000000000349807047e6c55b⟩,34,73,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe124 : confirms patch124 z124 indicator .neg=true := by decide +kernel
lemma cell124 : Plane.Sweep system tests (Passed indicator .neg system tests) patch124 patch124 :=
  cell small checked124 rfl rfl probe124
def z125 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xdecc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000104babbe7ffffffffffffffffffffffffff89e5342407ffffffffffffffffffffffffb5ff15dcdc48000000000000000000000118ffc300c358c7fffffffffffffffffffe35dc905038b711a8000000000000000002379402f16a1dd1e3a7fffffffffffffffdb41a129ddf2726404ab800000000000001ea7d6688dd00373be635f7ffffffffffff3d00a30eb14b50b9a0912697fffffffffe6289e1e3814fa1b3ea142b0c280000000522411d58b10753d5bc0bd58ff067fffff7d4411230f5a5a59b768e6f56804a1800076b4c135d34fc2ce70f83086fd0ac9f6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa1fa71a67427785fcc35fe76435e2299
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000007b788bc7ffffffffffffffffffffffffffa9989717880000000000000000000000001321264570b80000000000000000000000459fe8795ba787ffffffffffffffffffff614825b1adbc6f98000000000000000000e5a52311dd2cfb0807fffffffffffffffee16d6c26e76998c517180000000000000151c8356cd345561ca27ce7fffffffffffec4eb52e75999d0bf57d67bd800000000000ffa8da1ed2c587154a19d5a5800000002ea1b91868689487dfeddf2ea22c7fffff9466af3aaf9491e9baa501235811507ffffffc16af672cfc1e91015f796d7a1691, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000257fffffffffffffffffffffffffffffffcb83800000000000000000000000000000418d0d7fffffffffffffffffffffffffffe13226887fffffffffffffffffffffffff91a1816725800000000000000000000001488d947fb9ba80000000000000000000034ac9f6840c45d8⟩,32,69,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe125 : confirms patch125 z125 indicator .neg=true := by decide +kernel
lemma cell125 : Plane.Sweep system tests (Passed indicator .neg system tests) patch125 patch125 :=
  cell small checked125 rfl rfl probe125
def z126 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xdfcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000f420bbd7ffffffffffffffffffffffffff95b96c7007ffffffffffffffffffffffffb12db4ebed88000000000000000000000116033689b22897fffffffffffffffffffe3fb041d46cee5cf8000000000000000002296a4825c99a52b697fffffffffffffffdc36d5ec8a7905308291800000000000001dce42e6f11d17297bc1727ffffffffffff4672f0b2f5a3737ae3ab61f7fffffffffe5f90dfb4fc427deb643b4e71e8000000051d643c08cfc90a354438142cd377fffff7de80b906d5f986d80fd25e4a5aec780007632575124c153dda662f6df46968d2f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa127f2d5dfbf3e31ac9caaf563710b0a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000075338fc7ffffffffffffffffffffffffffaf1afce0d80000000000000000000000000f746605c32800000000000000000000004699163b3e5607ffffffffffffffffffff6340f9d562428ab8000000000000000000e15fb24433d48bead7fffffffffffffffee6ec79bfa19d56272068000000000000014b9e863e69a93a72d35e07fffffffffffecbafae2b70183d460d6eb688000000000009f521533f269c9ffc1fe9dff800000002eb9586295c15b2c3dd4b6ccf5497fffff94c40982f2bf44df77b300ef573f80800000090825fbc86785c316ca542784b985, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000247fffffffffffffffffffffffffffffffcc6a80000000000000000000000000000040466f7fffffffffffffffffffffffffffe29c0e3a7fffffffffffffffffffffffff91569ee5ff8000000000000000000000014663c817548080000000000000000000034c117707de3142⟩,6,13,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe126 : confirms patch126 z126 indicator .neg=true := by decide +kernel
lemma cell126 : Plane.Sweep system tests (Passed indicator .neg system tests) patch126 patch126 :=
  cell small checked126 rfl rfl probe126
def z127 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe0cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000e46d8ef7ffffffffffffffffffffffffffa0cbe0fcd7ffffffffffffffffffffffffacda3ec6a968000000000000000000000112d8f8cf4a4297fffffffffffffffffffe4968411a706db4c80000000000000000021b8ebd2f713670aa37fffffffffffffffdd25e99008c509111f22800000000000001cfa5c2d6c67fcd976be897ffffffffffff4fa224332961ebfe67a7f0a7fffffffffe5cbd1ff16ba8ea67bb0c21d44800000005187ea7d91d5d4e348a180aa495a7fffff7e8b69d54959365ddcd0ada7d7a0f2800075b09118e6821569cf97e7805c3de596
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa056fe3fef5b4b65227f84019a15ece9
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000006f280787ffffffffffffffffffffffffffb45cf676d80000000000000000000000000c05ebfafb080000000000000000000000475ebcc94a57d7ffffffffffffffffffff655d28b8b91c1e78000000000000000000dd057fd16a767b0af7fffffffffffffffeec76993885a095365298000000000000014578fb99b801cda528d2e7fffffffffffed24b2975c57462538e692d980000000000044774a97ce6206566e85d72c800000002ecb65d99c69c6f9c4ce29c689127fffff95218d6d72cc9dd15918c3b7b693c87ffffffd9555a909de71231aa1fae2772526, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000237fffffffffffffffffffffffffffffffcd4a8000000000000000000000000000003f12037fffffffffffffffffffffffffffe3ead7427fffffffffffffffffffffffff910e017247800000000000000000000001447e5b1aeac080000000000000000000034d56f02e6a7360⟩,40,87,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe127 : confirms patch127 z127 indicator .neg=true := by decide +kernel
lemma cell127 : Plane.Sweep system tests (Passed indicator .neg system tests) patch127 patch127 :=
  cell small checked127 rfl rfl probe127
def z128 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe1cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000d5962067ffffffffffffffffffffffffffab2720c117ffffffffffffffffffffffffa8fc9a900b0800000000000000000000010f85cc2066e107fffffffffffffffffffe5303088e01c606280000000000000000020e007e499101afaa97fffffffffffffffde0efe17e4b59783b9b7800000000000001c2bfddb81133fba47625f7ffffffffffff588ffdd96fac09eacecb3c87fffffffffe5a0d99b49d92f1c1a2cd563268000000051390cf01c40d7f8c544e50467f67fffff7f2e2ae23316ce91e758141d7cbdce8000752f6df06731f973a40cb62d04c5714d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9f87901d7f137ea5e3ba7e7614e99aab
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000006967c4c7ffffffffffffffffffffffffffb95889474800000000000000000000000008ccc94e8d9800000000000000000000004808a737f6a267ffffffffffffffffffff6777da29e7f23878000000000000000000d8c653fab61017e6a7fffffffffffffffef1d7e48da54e5eab1288000000000000013f7a25d9411ee2bfc46f17fffffffffffed8cf363346f43842f54a0f37fffffffffffe9da0e9ae9413cfaef763b5b800000002edde53f5356de81d12d48e6f58d7fffff957f380c8bbdcd20070830d00f1e327ffffffbdcdea4a28fdc02ec18e7f8844e03, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000227fffffffffffffffffffffffffffffffce288000000000000000000000000000003ddce47fffffffffffffffffffffffffffe53b6f3d7fffffffffffffffffffffffff90cc181c3d800000000000000000000001427f15422ba880000000000000000000034e9a65ef29a810⟩,38,83,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe128 : confirms patch128 z128 indicator .neg=true := by decide +kernel
lemma cell128 : Plane.Sweep system tests (Passed indicator .neg system tests) patch128 patch128 :=
  cell small checked128 rfl rfl probe128
def z129 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe2cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000c78fcc37ffffffffffffffffffffffffffb4d53860e7ffffffffffffffffffffffffa58d20be04c800000000000000000000010c0e240e8a7ab7fffffffffffffffffffe5c7f3c09ff46e6d800000000000000000200be9c2a4be990c067fffffffffffffffdef2352172de645b5c1e800000000000001b63045b95a7c99ef4f6ce7ffffffffffff613e32b187dceba3dd151ff7fffffffffe57814b04f6b308a96d16c4ed88000000050e9b1caaacad824cb24f3a9a6f67fffff7fd04db55031d8b1b73f04c0d8dab5800074aeed39ecd3d1d81cf8b03d6e7452e1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x9eb9a4b1b2430bc76b28b56e54904e7b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000063eacb77ffffffffffffffffffffffffffbe1316c3f800000000000000000000000005c7c80377f80000000000000000000000489362a9fa66d7ffffffffffffffffffff6998f3d21314e4a8000000000000000000d49666fd2092a613a7fffffffffffffffef71df4d545bc55c9ecd80000000000000139988a2c8f91eb44b32877fffffffffffedf380bea861f4be47220d3c7fffffffffff90c6d6ee742272b3ef568c58800000002eef562862d72e2471400b9bb4c07fffff95dd070418bb7d27fcd8703a211d697ffffffb370cff6d7fa3bd26c9a6ae2893b7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000227fffffffffffffffffffffffffffffffcf018000000000000000000000000000003cabca7fffffffffffffffffffffffffffe68694597fffffffffffffffffffffffff908fa830f1800000000000000000000001407deebdaa6d80000000000000000000034fdbd8296ab83b⟩,31,68,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe129 : confirms patch129 z129 indicator .neg=true := by decide +kernel
lemma cell129 : Plane.Sweep system tests (Passed indicator .neg system tests) patch129 patch129 :=
  cell small checked129 rfl rfl probe129
end PL01.Family.TwoQuery.Slate.Profit.Alpha
