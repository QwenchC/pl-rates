import Papers.ZephyrBProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Beta
open PL01.Family.TwoQuery.Slate.Beta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z040 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x52b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffb8ea294ae80000000000000000000000039471a2233f17fffffffffffffffffffffd81781c817346580000000000000000000093ea902217d08798000000000000000000760beb94fa8c274847ffffffffffffffff716456bbf69de0d93948000000000000003fc61b4839df8fd2586f780000000000000737bd0e225ea7767bb047c7ffffffffffdec5409d0a944d770be32bb8d80000000018a74dd9b4bea90a3cc64ee1d767fffffffc6c3958d082c3d927a5b8cbacf807fffff375f6c60a37dfb0eb39efa65f18ae68000d6aee6cded5b6ec98a392d6331d4ecd5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1723381a88a2122f835b24fa42b66fdf4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000030356f0c98000000000000000000000000d189ef7eeb77ffffffffffffffffffffff521918536dc6880000000000000000000037a71b5ff2b1935800000000000000000016aa55e61f24196547ffffffffffffffffd81a9c1ea517ac9efb380000000000000017356948e002b11b0a51c7fffffffffffffdeb8ca6d3e426f2f3f99bf7fffffffffff611ae29fcf5338d68fc50d528000000000bc1d635258d4da198b31b9a9267fffffffb0f1561a38628cafc00d7b0ec72b7fffff8a35baeb56fcadd2fecb518f8ae6127ffffffc05a4b2c3236d38cecb04c53faa72, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000067ffffffffffffffffffffffffffffffffc0280000000000000000000000000000000b4b28000000000000000000000000000017c4a237ffffffffffffffffffffffffffd932a4f4f8000000000000000000000000190f055666a800000000000000000000001cffd14dbd57c800000000000000000000259332b15dcf362⟩,26,31,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe040 : confirms patch040 z040 indicator .falls=true := by decide +kernel
lemma cell040 : Plane.Sweep system tests (Passed indicator .falls system tests) patch040 patch040 :=
  cell small checked040 rfl rfl probe040
def z041 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x53b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff3d520733980000000000000000000000038e27434f6237fffffffffffffffffffffda8bbb4d314a118000000000000000000007bbdccff67e2e0280000000000000000007ad13ab523e9611977ffffffffffffffff75285c616c8429f4a338000000000000003becf178c25d8eccb7e23800000000000008aac905ec07ba6737306767ffffffffffdeed008b305fec7728a42f1da8000000001822aff1a051cda966bcd87e8147fffffffcb5682dbfa79ea9e081930872a7c7fffff36f18a9dff9eafd2007d5c9d610c758000d5e60e864535095db03fbce6252dd4dd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x16fe8026ddda931c263789d727a67ff52
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000e1b9203d8000000000000000000000000d35abceb6667ffffffffffffffffffffff5ae059c24ae7080000000000000000000031196eea709ef488000000000000000000188db08808409c2f97ffffffffffffffffd8c7a39308a9271bf9b80000000000000016280a33e145661cf12227fffffffffffffe749a43a15fd13ba6183887fffffffffff6044d1618db81497466d68b48000000000b9c189749406f9030052ee801b7fffffffb33b83b643da81841b20c08552ef7fffff8999ea5bcb1a6432f8a35ee4a60a587ffffffd1d0161ed865afd0f01bc7df1153e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000067ffffffffffffffffffffffffffffffffc2d800000000000000000000000000000009d0d800000000000000000000000000001800e427ffffffffffffffffffffffffffd998e72be800000000000000000000000018840ff082f800000000000000000000001d2139a0141c780000000000000000000025b042da507e7a5⟩,61,73,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe041 : confirms patch041 z041 indicator .falls=true := by decide +kernel
lemma cell041 : Plane.Sweep system tests (Passed indicator .falls system tests) patch041 patch041 :=
  cell small checked041 rfl rfl probe041
def z042 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x54b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffed117d42258000000000000000000000003826ecc8d32c7fffffffffffffffffffffdcf9b9481f5bda8000000000000000000006517ecf9b805a9780000000000000000007ec3d8e3fdeffbe947ffffffffffffffff790f389290119baa505800000000000000382ea196f0f4b685c7e8a80000000000000a070e16b957229b770aa177ffffffffffdf1bc680c8e73e821b9f54da4800000000179ebf3b49b5deaa7f39e3a45357fffffffcfd0a25bb31e7129f232be24965c7fffff368cb5e2c09faad2015fc0a5cbcca98000d51ccce7806e27f94074a5352c35735f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x16d9e9f7c24f7ca35740438b0f394fdd4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffef9e622028000000000000000000000000d38fa4139b07ffffffffffffffffffffff63c74a4261f8f8000000000000000000002addc8029a4efd980000000000000000001a34cbf387b40d64f7ffffffffffffffffd98736192f2d05c732f800000000000000151d6573c2284d124a9cb7fffffffffffffef741072a0d04f2e7ae2f57fffffffffff5faa98f003daed854f211a358000000000b7597cfc2f6b756919b90432637fffffffb57826ed47bb427a77195f4d0d7b7fffff8902a4f97d49cefcc069f2724cd9ef7fffffde9f44f1d8f01286b7309c957d083a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000067ffffffffffffffffffffffffffffffffc57800000000000000000000000000000008674800000000000000000000000000001833ebb7ffffffffffffffffffffffffffd9fe62fa9800000000000000000000000018006d6b675800000000000000000000001d45ad2869e6880000000000000000000025cd748f5ba43c6⟩,5,6,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe042 : confirms patch042 z042 indicator .falls=true := by decide +kernel
lemma cell042 : Plane.Sweep system tests (Passed indicator .falls system tests) patch042 patch042 :=
  cell small checked042 rfl rfl probe042
def z043 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x55b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffe735edcf07800000000000000000000000371fb85828cf7fffffffffffffffffffffdf5dfe40d78bc68000000000000000000004ff3ed39ac5a55b800000000000000000081f16f33868c5d24c7ffffffffffffffff7d128c8a378395a7cf6800000000000000348c08f5242252b9c65d980000000000000b4d300a5ee9ed70f3275887ffffffffffdf512232a0a2009630795f5dc800000000171b96ed274c3ec7460c8bb0d4a7fffffffd4321719a584414f68114dc728517fffff3630bcb57bcf05fc98a36fa3d74ec98000d4532ae5e3de82cedaf8709067ef9535
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x16b5771a5282beee98d312ace2afb5e43
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffd484239c18000000000000000000000000d2a1d5cba887ffffffffffffffffffffff6c88e86bcf7f380000000000000000000024ffff4bc7b7bc880000000000000000001badb30f46bd3cc807ffffffffffffffffda4a8fd6bbabbb21e9f800000000000000141bb628d257ea124cd4b7ffffffffffffff74a76936185ce82af5ddc7fffffffffff5f102204c87bcbcbc3c3068d8000000000b500ef4b2a6333cb59587828987fffffffb7bce7a40bc0820cae77836e2d447fffff886fe34aec9823fcc7fe3f7acff7e880000004e1ef9e381dd98ac37e5dd886b02f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000057ffffffffffffffffffffffffffffffffc818000000000000000000000000000000070b38000000000000000000000000000018644107ffffffffffffffffffffffffffda68ce0d180000000000000000000000001770d9c44fd800000000000000000000001d5f663f567bf80000000000000000000025eac49ef3cd29e⟩,34,41,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe043 : confirms patch043 z043 indicator .falls=true := by decide +kernel
lemma cell043 : Plane.Sweep system tests (Passed indicator .falls system tests) patch043 patch043 :=
  cell small checked043 rfl rfl probe043
def z044 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x56b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffe23400a73d80000000000000000000000035d761aa90337fffffffffffffffffffffe1b584625df45b8000000000000000000003c4ac241186ae6880000000000000000008467703d25aba5af37ffffffffffffffff812c65fe1a23086c4808000000000000003105d9cb02ba19748b4f380000000000000c7dd757d3b67d5a5b10c777ffffffffffdf8ca69491c72c327074cd9a880000000016995082f8f8f37a54d635c3cbe7fffffffd87b0913c63a182541e1b41b0ae07fffff35dd6de7dfb894cefcedecf1e8fad58000d38931445fad009268ec455a67176df2
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1691290934004a898af231d8405e5adfe
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffbcb326e0b8000000000000000000000000d067152d1a27ffffffffffffffffffffff754e4686a557e8000000000000000000001f73fa8c074682280000000000000000001ceff4236b0b9e7827ffffffffffffffffdb1d85be850e2fb5cf5800000000000000131d4613c4c08dd3b35407ffffffffffffffebd9612fa9895326108f97fffffffffff5eaf89f9f98bb0cf1dbd242e8000000000b29c99814b3592abbe8ed4e0067fffffffb9f3704378487d337cebab6d983c7fffff87e191ae0f1c0a575aeaf2992ab04a80000008c54e0c34df441044479d7b950a4c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000057ffffffffffffffffffffffffffffffffcaa800000000000000000000000000000005bf780000000000000000000000000000188bc717ffffffffffffffffffffffffffdad212ca7800000000000000000000000016e92d4e981800000000000000000000001d7c91a4cabe8800000000000000000000260833b09ccbfd0⟩,19,23,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe044 : confirms patch044 z044 indicator .falls=true := by decide +kernel
lemma cell044 : Plane.Sweep system tests (Passed indicator .falls system tests) patch044 patch044 :=
  cell small checked044 rfl rfl probe044
def z045 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x57b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffddfce0b44d8000000000000000000000003457c3a20e167fffffffffffffffffffffe3fdb60b22166b8000000000000000000002a13a06191399ac80000000000000000008633071d62108931a7ffffffffffffffff85573d25479c20e1a148000000000000002d9c9e263e154c7690b0d80000000000000d99b02969efac6b30b09137ffffffffffdfcde9ee6e2ce0ae39311361f800000000161803caefcdab503c91c7bae217fffffffdcaba4e6c3250063f5a83580b7217fffff359298a042f71efe1838742052f6ff8000d2bee894df3dfe282621edeaf00cf485
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x166d012d047231110a3c4f8986cec8a9e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffa8016ad548000000000000000000000000cd0d71f04777ffffffffffffffffffffff7e039766576078000000000000000000001a3b85c12ea144980000000000000000001dff4ad6c2e2f5eaf7ffffffffffffffffdbfd145a856c048dd8b80000000000000012232d101c15f762fa3f08000000000000005cf66b3ecfbc7d7f563e57fffffffffff5e814b3912b847882a6579d28000000000b03034a5b301590f10bd9661307fffffffbc1db39a01a5c85c7e30e5f81fff7fffff8757a48cd057311064a4f55fe4e8537ffffff421a01a08bc3dc3ed4fc82c626c1d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000057ffffffffffffffffffffffffffffffffcd28000000000000000000000000000000048388000000000000000000000000000018ab7147ffffffffffffffffffffffffffdb3a939f9800000000000000000000000016676cc1eac800000000000000000000001d9bec51b5cff8000000000000000000002625bfdacf0eb88⟩,14,17,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe045 : confirms patch045 z045 indicator .falls=true := by decide +kernel
lemma cell045 : Plane.Sweep system tests (Passed indicator .falls system tests) patch045 patch045 :=
  cell small checked045 rfl rfl probe045
def z046 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x58b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffda818f7e7080000000000000000000000032aa05f51c1d7fffffffffffffffffffffe63466299fe38180000000000000000000019443f7b61da2938000000000000000000876108e69f3dcee3b7ffffffffffffffff898df2407570a4df1448000000000000002a50bacbbc71b20faa58f80000000000000ea169747f671802f89bb7c7ffffffffffe01485ec34167b6d3d09536cd8000000001597c6f31fd50329f8f9972d3207fffffffe0c41b7eba60babf9b573d8b36d87fffff35500c6291f25cb482980e7a8a82108000d1f45938a25f737a34ac3910ed1f7b9a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x164900dcc98b0e42720839e88b79e9d0a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff96298b0658000000000000000000000000c8e1aab143b7ffffffffffffffffffffff8685dbf55cd6d8000000000000000000001559028554fdeb380000000000000000001ee5152d064c3e58c7ffffffffffffffffdce1383f666a004934380000000000000011305b5e62f3bc379ba43800000000000000c8dd4f3f9ff193feaedcb7fffffffffff5e64b33a1f5bfa367221e8b08000000000adc9cd0dab60a39bc605f3415f7fffffffbe4783e1fe2468899623395c10077fffff86d20e938d2353759d7216bb8ff4667ffffffc793ab95b4a2682b4f29927771b42, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000057ffffffffffffffffffffffffffffffffcf98000000000000000000000000000000035558000000000000000000000000000018c6c3b7ffffffffffffffffffffffffffdba579ed6800000000000000000000000015e184dced1800000000000000000000001db5fac793232800000000000000000000264367c039159cf⟩,73,89,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe046 : confirms patch046 z046 indicator .falls=true := by decide +kernel
lemma cell046 : Plane.Sweep system tests (Passed indicator .falls system tests) patch046 patch046 :=
  cell small checked046 rfl rfl probe046
def z047 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x59b80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd7b3177f8080000000000000000000000030d69c73bf9f7fffffffffffffffffffffe857c88353476780000000000000000000009d119ee2986bb2800000000000000000087fde85ffb96073607ffffffffffffffff8dcbcab72fb23f219c180000000000000027227205fbd18a88ccb3c80000000000000f95b4223e0df99646de0ad7ffffffffffe06017a9e44be008808b089f08000000001518ae9729d72590457e0d2b9997fffffffe4c4a1ca7bfb8e86a7e55f50157c7fffff35159918a093cf6c26accbe540bef18000d1298b609f14653c80ea3c188866ff00
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1625295e61809194a29ee39c7ca865f33
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff8707b10e68000000000000000000000000c3e9d016fee7ffffffffffffffffffffff8edbcb0d2e8b680000000000000000000010c8800ff021de580000000000000000001f9ff519ac72dfa577ffffffffffffffffddccec5d3e938fd00d580000000000000010433f7f325419d328bdf8000000000000012f343cad61682a63a13187fffffffffff5e6c67a6fec3b782c510a3fa8000000000ab6103dec2d2de60ff93f02ddf7fffffffc0691815814f91767d4220a681b57fffff8650c1700bb5065e67921783b5bf197ffffffeb3f6fef9dd728768d2ef3529b4cf, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000057ffffffffffffffffffffffffffffffffd1f80000000000000000000000000000000235a8000000000000000000000000000018dbe617ffffffffffffffffffffffffffdc108b3878000000000000000000000000155e186555e800000000000000000000001dcfaa1136bac80000000000000000000026612a5383a9614⟩,67,82,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe047 : confirms patch047 z047 indicator .falls=true := by decide +kernel
lemma cell047 : Plane.Sweep system tests (Passed indicator .falls system tests) patch047 patch047 :=
  cell small checked047 rfl rfl probe047
def z048 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x5ab80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd582b700e78000000000000000000000002ee5487b44857fffffffffffffffffffffea6669fff63bff7fffffffffffffffffffffbada6b5e936dd380000000000000000008815abe4e9f5255707ffffffffffffffff920c6ddba092936cd458000000000000002411e65dfe52763ae27f2800000000000010774248f39c7fd732390067ffffffffffe0b03fbb4da2d241e3643adc7800000000149acdce0c46044d644b5e231717fffffffe8ad70715f7356c9fb5f5869ec657fffff34e30f19e5119a951950eadef6bca78000d05e870deb662891b3fec56c261c766c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x16017be6f3d4793e6f2c1c0c3110abc52
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff7a685b6c98000000000000000000000000be487ee50b27ffffffffffffffffffffff96fb3db0c88018000000000000000000000c887531afe9f518000000000000000000203348ca618ef3b987ffffffffffffffffdebe575ac0af54c35458000000000000000f5c44bf254c775725c08800000000000001902e49ca98808cbe3bc627fffffffffff5e94063c9a247017a96f9fd58000000000a8f78c7eca432c1433ee3d1a4b7fffffffc283780fa736300ac7a1eca1e6f07fffff85d3af8c1d712e4ec15aadac5868c77fffffff8fdc2965ca66805ba23f450ae7c1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000057ffffffffffffffffffffffffffffffffd448000000000000000000000000000000012408000000000000000000000000000018eb67b7ffffffffffffffffffffffffffdc7bf9b5e800000000000000000000000014dc44903c1800000000000000000000001de85427fc2e4800000000000000000000267f064c6a2ff9a⟩,35,43,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe048 : confirms patch048 z048 indicator .falls=true := by decide +kernel
lemma cell048 : Plane.Sweep system tests (Passed indicator .falls system tests) patch048 patch048 :=
  cell small checked048 rfl rfl probe048
def z049 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x5bb80000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffd3e2040a7a8000000000000000000000002cdd1c423ab37fffffffffffffffffffffec5f290f2999e37ffffffffffffffffffffeecc8ebe4adce4c800000000000000000087b3e53a385ea50937ffffffffffffffff964be16547305c551e3800000000000000211f1d3c881ab06205d4280000000000001146c67578b79acd5e1b8027ffffffffffe104a2301fa0896eecf089e96800000000141e36380bcb230f031ba1f60887fffffffec7ec38bb2d18da9677057ad2e047fffff34b83f32a0fd3873325a49f0d31fd58000cf9354122ea72485174ba125ee1cadc6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x15ddf99b622ea8a3a01179c37182c60cc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff7018d43428000000000000000000000000b81bec7099b7ffffffffffffffffffffff9edcb47f1afbd8000000000000000000000896c52c9cb14f0800000000000000000020a2121419b7925757ffffffffffffffffdfb40c8add8027572c78000000000000000e7ba71da0c9b9699a779800000000000001ebf8aec411bb74e4a32b87fffffffffff5ed8b77822e16f7a8354a37a8000000000a68e60c1c9e26d562a699b0aff7fffffffc4971f2f6fc740db0d64ebcbd31d7fffff855acb1b3a15d14b1eea500d75468f8000000139b6f064d9adda13a84bf0310b2e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000057ffffffffffffffffffffffffffffffffd688000000000000000000000000000000002008000000000000000000000000000018f5acd7ffffffffffffffffffffffffffdce7d2c6d8000000000000000000000000145ba515c66800000000000000000000001dffad20b8c8c800000000000000000000269cfa754e44e29⟩,30,37,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe049 : confirms patch049 z049 indicator .falls=true := by decide +kernel
lemma cell049 : Plane.Sweep system tests (Passed indicator .falls system tests) patch049 patch049 :=
  cell small checked049 rfl rfl probe049
end PL01.Family.TwoQuery.Slate.Profit.Beta
