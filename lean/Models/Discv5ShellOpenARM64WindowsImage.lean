import Models.Discv5ShellNowARM64SystemImages

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline

set_option maxHeartbeats 5000000

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xd108c3ff,
   0xaa0003f3, 0xaa0103f4, 0xaa0203f5, 0xd2800709, 0xf90002a9, 0xd28000c9,
   0xf90006a9, 0xf9000abf, 0x910062a9, 0xa9007d3f, 0xa9017d3f, 0x92800016,
   0xf9000296, 0xf9000a9f, 0xf9400669, 0xf9000689, 0xd284e7f7, 0xf100113f,
   0x54000060, 0xf100193f, 0x54000a01, 0x52804040, 0x910223e1, 0x94000365,
   0x34000060, 0x2a0003f7, 0x1400004a, 0xd2800029, 0xf9000a89, 0x5284ed97,
   0x794113e9, 0x7108093f, 0x540007e1, 0xf9400689, 0x52800040, 0xf100113f,
   0x54000040, 0x528002e0, 0x52800041, 0x52800002, 0x94000357, 0xb100041f,
   0x54000660, 0xaa0003f6, 0xf9400689, 0xf100193f, 0x54000121, 0xb90087ff,
   0xaa1603e0, 0x52800521, 0x52800362, 0x910213e3, 0x52800084, 0x9400034d,
   0x350003c0, 0x52800029, 0xb90087e9, 0xaa1603e0, 0x528ccfc1, 0x72b00081,
   0x910213e2, 0x94000348, 0x350002c0, 0xaa1303e0, 0xf9400681, 0x910003e2,
   0x97ffff40, 0x2a0003e2, 0xaa1603e0, 0x910003e1, 0x94000342, 0x350001a0,
   0x52801009, 0xb90083e9, 0xaa1603e0, 0x910003e1, 0x910203e2, 0x9400033e,
   0x350000c0, 0x910003e0, 0x910062a1, 0x97ffff59, 0xf9000296, 0x14000012,
   0x9400033a, 0x2a0003f7, 0xaa1603e0, 0x9400033a, 0x340000e0, 0xf9000296,
   0xd2800049, 0xf9000a89, 0x14000008, 0x94000331, 0x2a0003f7, 0x94000335,
   0x7100001f, 0xd2800069, 0x9a8903e9, 0xf9000a89, 0xf9000ab7, 0xd2800000,
   0x9108c3ff, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c47bfd, 0xd65f03c0]

def startupThunk : List (BitVec 32) := [0xb0000010, 0xf945c610, 0xd61f0200]
def socketThunk : List (BitVec 32) := [0xb0000010, 0xf945e610, 0xd61f0200]
def optionThunk : List (BitVec 32) := [0xb0000010, 0xf945e210, 0xd61f0200]
def ioctlThunk : List (BitVec 32) := [0xb0000010, 0xf945d610, 0xd61f0200]
def bindThunk : List (BitVec 32) := [0xb0000010, 0xf945ca10, 0xd61f0200]
def nameThunk : List (BitVec 32) := [0xb0000010, 0xf945d210, 0xd61f0200]
def errorThunk : List (BitVec 32) := [0xb0000010, 0xf945be10, 0xd61f0200]
def closeThunk : List (BitVec 32) := [0xb0000010, 0xf945ce10, 0xd61f0200]
def cleanupThunk : List (BitVec 32) := [0xb0000010, 0xf945ba10, 0xd61f0200]

def thunks : List (List (BitVec 32)) :=
  [startupThunk, socketThunk, optionThunk, ioctlThunk, bindThunk,
   nameThunk, errorThunk, closeThunk, errorThunk, cleanupThunk]

def startupPC (base : Address) : Address := base + 0xe08
def socketPC (base : Address) : Address := base + 0xe14
def optionPC (base : Address) : Address := base + 0xe20
def ioctlPC (base : Address) : Address := base + 0xe2c
def sockaddrPC (base : Address) : Address := base - 0x1e0
def bindPC (base : Address) : Address := base + 0xe38
def namePC (base : Address) : Address := base + 0xe44
def endpointPC (base : Address) : Address := base - 0x140
def errorPC (base : Address) : Address := base + 0xe50
def closePC (base : Address) : Address := base + 0xe5c
def cleanupPC (base : Address) : Address := base + 0xe68

def body : List UInt8 := arm64Image words
def image : List UInt8 := arm64Image (words ++ thunks.flatten)
def instructions : List Instr := words.filterMap decode

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def importInstructions (offset : Address) : List Instr :=
  [.adr true (.gpr 16) 0x1000,
   .ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) offset), .br (.gpr 16)]

def bodyCalls : List (Nat × Address) :=
  instructions.zipIdx.filterMap fun (i, index) =>
    match i with
    | .bl delta => some (index, BitVec.ofNat 64 (4 * index) + delta)
    | _ => none

theorem import_decode :
    startupThunk.map decode = (importInstructions 0xb88).map some ∧
    socketThunk.map decode = (importInstructions 0xbc8).map some ∧
    optionThunk.map decode = (importInstructions 0xbc0).map some ∧
    ioctlThunk.map decode = (importInstructions 0xba8).map some ∧
    bindThunk.map decode = (importInstructions 0xb90).map some ∧
    nameThunk.map decode = (importInstructions 0xba0).map some ∧
    errorThunk.map decode = (importInstructions 0xb78).map some ∧
    closeThunk.map decode = (importInstructions 0xb98).map some ∧
    cleanupThunk.map decode = (importInstructions 0xb70).map some := by decide +kernel

theorem call_targets :
    bodyCalls =
      [(29, startupPC 0), (46, socketPC 0), (59, optionPC 0),
       (67, ioctlPC 0), (72, sockaddrPC 0), (76, bindPC 0),
       (83, namePC 0), (87, endpointPC 0), (90, errorPC 0),
       (93, closePC 0), (99, errorPC 0), (101, cleanupPC 0)] := by decide +kernel

end Discv5.ShellOpen.ARM64.Windows
