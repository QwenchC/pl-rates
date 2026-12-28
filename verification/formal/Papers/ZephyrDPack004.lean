import Papers.ZephyrDProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Delta
open PL01.Family.TwoQuery.Slate.Delta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z040 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x14000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffbe237d8a8000000000000000000000000058b8afdebe80000000000000000000000019cbd43097ff7fffffffffffffffffffffa89d81a21f31818000000000000000000007e7da428b633e278000000000000000004eca02f4ed7913d9cb7fffffffffffffffdb2dfc5e919e592e48647fffffffffffffbd46155219b60b7c74d49d8000000000004283866aa06d49289e9857938000000000358ee45762af01671dc4e3554f7fffffff8d4a210cae12a169c078143805b77fffffd96a7708196cd0579ff7654775cb638000fcee51b91b42730b7586bd7c58ea1972
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f3de949cf3253be38ebb28f43936baa5
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff1550ad180000000000000000000000000156f50a1098000000000000000000000000567686ed7167fffffffffffffffffffffea323e4e0314d68000000000000000000003022966f85457f680000000000000000014b4fc1229a3453c507ffffffffffffffff48616073d592f9a741e7fffffffffffffecdf3163b7a24d6d46ae1e80000000000017bdd5059a585189d9b377dc8000000000123e49503d2b8981f07621cf507fffffffc47b5962bf953f6a5e65b41f9f5c7fffffec79ab4340caac9ae4556e1826b24080000001fa7a6f8019b4b27860f03b640190, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000208000000000000000000000000000000034967fffffffffffffffffffffffffffffb6e29e7fffffffffffffffffffffffffffc8f8bf6180000000000000000000000000f0fd7f65448000000000000000000000004e174252ba8e8000000000000000000002062cc7b715eea6⟩,82,83,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe040 : confirms patch040 z040 indicator .pos=true := by decide +kernel
lemma cell040 : Plane.Sweep system tests (Passed indicator .pos system tests) patch040 patch040 :=
  cell small checked040 rfl rfl probe040
def z041 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x14800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffba59466380000000000000000000000000558b4c94ff8000000000000000000000001d8a73cdc7dc7fffffffffffffffffffffa9b24e2ab7a8958000000000000000000004da2553b985e9368000000000000000004efd04765864e671887fffffffffffffffdd5643389a4ebb7be6a97fffffffffffffbc6fa15e5e7f8db311a5568000000000004133c74ea158ab32aeb178f280000000003696545841599a42a2e18f240a7fffffff8dec5a3175b8d2de0a4f128eb8197fffffd885acff9f6c6e7026de253b3f2b248000fcc749b0158d8d4dde0af41fdf03b01e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f3463bb11f5e998902425750e7a54423
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff06ccdcd8000000000000000000000000014bafa8e74800000000000000000000000064fb6463e157fffffffffffffffffffffea6ba4cdad7a8180000000000000000000023f05247acbeda880000000000000000014cb1c0bb420dd042c7ffffffffffffffff516d3a74fa516b805b87fffffffffffffec9b1117a272cffc797449800000000000175e62c1c1929ea8b6803b808000000000129d3bceab039d1751024eca1b7fffffffc4b2c1cfc89a1cba6112ff024a517fffffec02d927aeb85c14cc6ccacbe60c328000000275a6f03209098ccaa4c883102c2d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001e8000000000000000000000000000000035557fffffffffffffffffffffffffffffb7ebbb7fffffffffffffffffffffffffffc7d66b3080000000000000000000000000f042b9be4e8000000000000000000000004ff230143d6e8000000000000000000002067bcd4bb080b2⟩,78,79,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe041 : confirms patch041 z041 indicator .pos=true := by decide +kernel
lemma cell041 : Plane.Sweep system tests (Passed indicator .pos system tests) patch041 patch041 :=
  cell small checked041 rfl rfl probe041
def z042 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x15000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffb6dfc4428000000000000000000000000052325159fd80000000000000000000000021252ceb434a7fffffffffffffffffffffaaebdafe93dfda8000000000000000000001d6d2044da741bd8000000000000000004f17c0fa46b6a631707fffffffffffffffdf7f99fb427eef8cd7927fffffffffffffbba622986b6d427d4ee39c8000000000003fdff8512a630258d2dd6239800000000037987d27545a2ae2f68c007bc37fffffff8e91a1bf852b84defc999bb86d097fffffd7a22a7a7bde34222959edede878fc8000fc9f5d8046a2dc4bbf2250202df0483d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f2aa97faa332bc867ba95ab4f90caa7a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffef96a15c8000000000000000000000000013fbede2d3800000000000000000000000073002dfa78a7fffffffffffffffffffffeaae311425cbd080000000000000000000017e01073d6aa9b980000000000000000014daf8a2bb4f1b3fa67ffffffffffffffff5a834b42317a28dabde7fffffffffffffec5a810dee35588de45a1380000000000016fd7905a15b0c8ec569229b800000000012fa8f0a93e0cf304e7bbc9ba97fffffffc4eb405888e591431c0f2c7661ef7fffffeb8c76f930faa070893e61a7b1d2da7ffffffed33c25196484ba35bb0ccf1889e5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001d80000000000000000000000000000000360b7fffffffffffffffffffffffffffffb8f8707fffffffffffffffffffffffffffc6b840bb80000000000000000000000000ef8830fa3180000000000000000000000051ccacb47d9b800000000000000000000206ccad099685d0⟩,75,76,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe042 : confirms patch042 z042 indicator .pos=true := by decide +kernel
lemma cell042 : Plane.Sweep system tests (Passed indicator .pos system tests) patch042 patch042 :=
  cell small checked042 rfl rfl probe042
def z043 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x15800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffb3b85cf8800000000000000000000000004eb18f7437800000000000000000000000249a34f150517fffffffffffffffffffffac48b804c1102b7ffffffffffffffffffffedf24abec6d8bb58000000000000000004f1a90a7b2f0918c387fffffffffffffffe1a957f23a8dfc15b3497fffffffffffffbae99d6462becee5a248ab8000000000003e885a48c0905e9c6bdd59ec800000000038954f06bb8a0fad7d4e19987a7fffffff8f39e7c96960a5ff6dcb2cc35dd37fffffd6bff5859bbda12bf1b86afd8272938000fc768e743af6e542366215559c07a7a7
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f20bb1a7ff5cc99df1227c1f9202f2c0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeed257e8800000000000000000000000001333a468df80000000000000000000000008081cfbff6d7fffffffffffffffffffffeaf8e8dec301ce8000000000000000000000bf72b5b4e8fc9680000000000000000014e544278e68bcbf3c7ffffffffffffffff639ca5895a0c6953ca07fffffffffffffec1cf722d03183abdb9a38800000000000169ba0ebef21d207ab270c8c80000000001356a8fe2833ced32fac32ce737fffffffc524e3178e1360a7ff99d5e4f1a57fffffeb1686ebadce86650a3637241a444a800000026c3409cd93d8d014f0601d78ca5c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001b8000000000000000000000000000000036b77fffffffffffffffffffffffffffffba08bb7fffffffffffffffffffffffffffc59e588180000000000000000000000000eec2c0a8f880000000000000000000000053a3045e18718000000000000000000002071f65481c37a2⟩,71,72,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe043 : confirms patch043 z043 indicator .pos=true := by decide +kernel
lemma cell043 : Plane.Sweep system tests (Passed indicator .pos system tests) patch043 patch043 :=
  cell small checked043 rfl rfl probe043
def z044 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x16000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffb0e40fb7800000000000000000000000004b0ce686d680000000000000000000000027e7eb99a3187fffffffffffffffffffffadc7640d72b1397ffffffffffffffffffffbf4546335b8cdf78000000000000000004f05d593bf30b89d907fffffffffffffffe3d2d6f5431102134c057fffffffffffffba3a1239ae44e2053aa86c8000000000003d2d2e180764b160bdc278b28000000000398cbb3c0f9e49594f46a40abf7fffffff8fe51c33fad6dd240ea056e966007fffffd5df140de2e9eccbf9eb6993edaa1f8000fc4cdddc7bee38de28647b01ddbb38fb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f1699108677de7a0966eb7f71eb54b25
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffee20c92a800000000000000000000000001262512f6580000000000000000000000008d75d1885367fffffffffffffffffffffeb4c288cc995038000000000000000000000039fb7e1f7f0d680000000000000000014e96ace1dd57fae3d7ffffffffffffffff6cbb2dcab81097f33ca7fffffffffffffebe30974f9353c7a3a87e380000000000016386d5c7b480ac3ce7cd918800000000013b1143c88c149604c5bfddc647fffffffc55f920f1a01bd9b120ecb48eb497fffffeaa10b2cfc12a8ecdbdbb37f19dcfd8000000159ee09c3fe4b021bf40d31e8cce2, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001a80000000000000000000000000000000375b7fffffffffffffffffffffffffffffbb1c417fffffffffffffffffffffffffffc488b55d80000000000000000000000000edfe332ecb80000000000000000000000055790c885a8b80000000000000000000020773f411485a3b⟩,68,69,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe044 : confirms patch044 z044 indicator .pos=true := by decide +kernel
lemma cell044 : Plane.Sweep system tests (Passed indicator .pos system tests) patch044 patch044 :=
  cell small checked044 rfl rfl probe044
def z045 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x16800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffae6376c48000000000000000000000000047483fcbc68000000000000000000000002b0cdb73060a7fffffffffffffffffffffaf664e7beed11d7ffffffffffffffffffff9178a716fc740f48000000000000000004ed9fb5569bb9e6c1c7fffffffffffffffe5fb73ac378b49aa22917fffffffffffffb9977db3155db0e0306a0a8000000000003bceb49a48d67db14c988ea580000000003a7eb4106b96920777f95e33c77fffffff90932eb96821bb3f59106ecc39f57fffffd4ff8bdfd3c79eae6f0708b91f58b08000fc224d0f6fa7a5fd894bdf67f15b0cd9
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f0c43e8aaae505c6a9da76eeb00d0cb0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffed81d878800000000000000000000000001189262b03800000000000000000000000099d8ae1fa617fffffffffffffffffffffeba73e1eec1b387fffffffffffffffffffff4ad1fa3c86f59280000000000000000014e7d8dcd642717dc47ffffffffffffffff75da29b47a01dbcff497fffffffffffffebac6d118bd448584104b980000000000015d42e27e5cbaba44dbb35d68000000000140a06257656a6cd3a85c0ac947fffffffc59b52f840f0c128b38fa88469b17fffffea2c05df8d23c3a24c78a43ca6378280000001a90831a3896d2d904f43a6f8661e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000188000000000000000000000000000000037f57fffffffffffffffffffffffffffffbc32ed7fffffffffffffffffffffffffffc37769fb80000000000000000000000000ed349f4ae6800000000000000000000000574cbeeccb35800000000000000000000207ca57a5691090⟩,65,66,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe045 : confirms patch045 z045 indicator .pos=true := by decide +kernel
lemma cell045 : Plane.Sweep system tests (Passed indicator .pos system tests) patch045 patch045 :=
  cell small checked045 rfl rfl probe045
def z046 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x17000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffac36c9ad8000000000000000000000000043678965728000000000000000000000002e07ba30fd407fffffffffffffffffffffb123d8f49a0d427ffffffffffffffffffff649e1c93fbd53a08000000000000000004e977694eafccf35d37fffffffffffffffe8228dd013a0f660b8d77fffffffffffffb901d8a0623061797a532c8000000000003a6d2e90519d223a0f4cdb3680000000003b6b2cd028f25ae1bf8d43e82f7fffffff91440eec401e0ecc754e45694fc87fffffd42162a73cf70efd39dbcda2ad3aa48000fbf6dd693871188bcbe6cb6402551ebb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f01bc2bc1b986389539e20b20294c8ee
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffecf599c68000000000000000000000000010a903d0ac8000000000000000000000000a5a585f5ecb7fffffffffffffffffffffec09caf5bb7a7b7ffffffffffffffffffffe954c5afe0d190980000000000000000014e0aaf688a29b0c647ffffffffffffffff7ef721028c465e676297fffffffffffffeb791deaa74c364888d60d800000000000156ef58a4f0f7905d4926918800000000014617dea833b70a174c32697137fffffffc5d8222675e25ae4c8c352a005167fffffe9b7791d8cf436772320f88c86566c800000039dbddd0ff19a8eabe1d95cbebe07, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000178000000000000000000000000000000038867fffffffffffffffffffffffffffffbd4c937fffffffffffffffffffffffffffc26a833980000000000000000000000000ec65d06992800000000000000000000000591df2b7afac800000000000000000000208228e298dcc74⟩,62,63,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe046 : confirms patch046 z046 indicator .pos=true := by decide +kernel
lemma cell046 : Plane.Sweep system tests (Passed indicator .pos system tests) patch046 patch046 :=
  cell small checked046 rfl rfl probe046
def z047 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x17800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffaa5de009800000000000000000000000003f6eb1ce2d80000000000000000000000030d768c88ac07fffffffffffffffffffffb2fe590d20813d7ffffffffffffffffffff38c66948b9954fd8000000000000000004e3ec49735e4b8f93a7fffffffffffffffea478868d60d432e00527fffffffffffffb879181983ae787a3383158000000000003908dc8da979111804b9a86380000000003c5219ca500c7c1929631dbd067fffffff91f7ac3a7ae8b4530bb3e62d70ce7fffffd3449deeed1e3780ec8ec4828ceaf08000fbca904b93ed38bbd7892d53f5c8191c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ef70264773e2029d2dfa6884ea9d4e4f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffec7c8eb6800000000000000000000000000fc265520e8000000000000000000000000b0d36e602817fffffffffffffffffffffec73e99244f8217ffffffffffffffffffffde35f8073946fa280000000000000000014d3800304a6aaf4807ffffffffffffffff8812079e2cd32193a9a7fffffffffffffeb498d9c693968a85d94058000000000001508803165b57a5a0ca8e17b800000000014b71e0a7071c56229da0a56f07fffffffc615e9bbac9385f29ba32c7c7b7e7fffffe94366fb25afb7f5e913aa20eb7bc57ffffffe6fcb9c60a3dddd9a8b6616c18672, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001580000000000000000000000000000000390e7fffffffffffffffffffffffffffffbe68dd7fffffffffffffffffffffffffffc162021a80000000000000000000000000eb9a77596b8000000000000000000000005aefc1c44a4b8000000000000000000002087c9573692afb⟩,60,61,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe047 : confirms patch047 z047 indicator .pos=true := by decide +kernel
lemma cell047 : Plane.Sweep system tests (Passed indicator .pos system tests) patch047 patch047 :=
  cell small checked047 rfl rfl probe047
def z048 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x18000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa8d8349d800000000000000000000000003b61a36b0c800000000000000000000000337af35b7a3e7fffffffffffffffffffffb4f419fcc5c0df7ffffffffffffffffffff0e015cf8fba45698000000000000000004dd06ac61423852c917fffffffffffffffec69ca0827f5e2ee9a677fffffffffffffb7fd2d93194002298acfa780000000000037a1fee62eb64edcf504f4a380000000003d33704fbe1c1f86ee53fe9ded7fffffff92adf5f080b68e9720d4d7cfa8897fffffd26943206cc278b802d61169723bfe8000fb9d671db9efdc6796aea3cd82e5b04f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1eec171f3ba9fa358c6a96edcad96a9b0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffec15a9b5800000000000000000000000000ed6f2462f8000000000000000000000000bb6767d1d7e7fffffffffffffffffffffece44699e044e57ffffffffffffffffffffd3529fe8b2c4d7380000000000000000014c16d88e0a736cf667ffffffffffffffff9123cb096cbba05202a7fffffffffffffeb1cd3ebbb7db4ed06b2cc80000000000014a1858d728065ac62dca4678000000000150b975af28a314b9b86cdad027fffffffc654c856e15c3a18dd6e12c529f07fffffe8cfd17ceaea45d292ec3b1bcf84aa80000003bb00662e632f5bd971ffb7f3eac9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000001480000000000000000000000000000000398d7fffffffffffffffffffffffffffffbf87f17fffffffffffffffffffffffffffc05e071780000000000000000000000000eac15274248000000000000000000000005cbbcedb2b99800000000000000000000208d86be54272bc⟩,57,58,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe048 : confirms patch048 z048 indicator .pos=true := by decide +kernel
lemma cell048 : Plane.Sweep system tests (Passed indicator .pos system tests) patch048 patch048 :=
  cell small checked048 rfl rfl probe048
def z049 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x18800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa7a4e8fe80000000000000000000000000374440477680000000000000000000000035f190f3d7667fffffffffffffffffffffb7035e4af527407fffffffffffffffffffee45dcf320beb8908000000000000000004d4cf63557cc0904287fffffffffffffffee88bd00b28818dde33a7fffffffffffffb78e06f45470c1dbd41a308000000000003638d59c1bc89d5b50deb80980000000003e0f26b20275ae9bf9bcb281877fffffff9366db3c2db0f7727595ec5920267fffffd18f5783be2d37b762cb12003dee738000fb6f634c3b175820463fdc2ac76686ff
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ee0faea326964ddaaa7630746305c8f0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffebc1d5c2800000000000000000000000000de6bd6f238000000000000000000000000c5545230f387fffffffffffffffffffffed5b7b0968fbf27ffffffffffffffffffffc8b0debac7fcb2780000000000000000014a98bb2eec53e9fd47ffffffffffffffff9a2ec717c99daddcaf07fffffffffffffeaf3e32eb3ffaf0b8c8d91800000000000143967eb5d75b37c6a04d8688000000000155e25a7b29386c0130d904dca7fffffffc694933d195b32dace39a49a09e17fffffe85cbaa6308a5ea886d780b7722a3f80000000da13b93a853598f90ca44d84438b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000012800000000000000000000000000000003a037fffffffffffffffffffffffffffffc0a9487fffffffffffffffffffffffffffbf5e84b380000000000000000000000000e9ecc2d4698000000000000000000000005e88d88c29b1800000000000000000000209360f2246bc85⟩,55,56,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe049 : confirms patch049 z049 indicator .pos=true := by decide +kernel
lemma cell049 : Plane.Sweep system tests (Passed indicator .pos system tests) patch049 patch049 :=
  cell small checked049 rfl rfl probe049
end PL01.Family.TwoQuery.Slate.Profit.Delta
