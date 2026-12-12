import Models.Discv5ShellNowARM64SystemImages

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xd10283ff,
   0xaa0003f3, 0xaa0103f4, 0xaa0203f5, 0x97ffff2b, 0xf9400289, 0xeb000122,
   0x9a9f8042, 0xb2407be9, 0xeb09005f, 0x9a893042, 0x2a0203f6, 0xf9400269,
   0xf90047e9, 0x52802009, 0xb90093e9, 0x910223e0, 0x52800021, 0x940002e9,
   0xd2800017, 0x3100041f, 0x540004e0, 0x340003e0, 0x52801009, 0xb90083e9,
   0xf9400260, 0x9100e2a1, 0x5280a002, 0x52800003, 0x910003e4, 0x910203e5,
   0x940002df, 0x3100041f, 0x54000360, 0x2a0003f6, 0x910003e0, 0x910042a1,
   0x97fffee6, 0xd284e7f7, 0xb40002e0, 0xf9001ab6, 0x9100fec9, 0x927df129,
   0xf90002a9, 0xd280002a, 0xf90006aa, 0x9100e2aa, 0x8b16014a, 0x8b0902ab,
   0xeb0b015f, 0x54000222, 0x3800155f, 0x17fffffd, 0x34000136, 0x97fffef9,
   0xf9400289, 0xeb09001f, 0x540000a2, 0x52809ab7, 0x14000003, 0x940002b3,
   0x2a0003f7, 0xd280030a, 0xf90002aa, 0xd280010a, 0xf90006aa, 0xf9000ab7,
   0xd2800000, 0x910283ff, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c47bfd,
   0xd65f03c0]

def pollThunk : List (BitVec 32) :=
  [0xb0000010, 0xf945c210, 0xd61f0200]

def receiveThunk : List (BitVec 32) :=
  [0xb0000010, 0xf945da10, 0xd61f0200]

def errorThunk : List (BitVec 32) :=
  [0xb0000010, 0xf945be10, 0xd61f0200]

def body : List UInt8 := arm64Image words
def image : List UInt8 := arm64Image (words ++ pollThunk ++ receiveThunk ++ errorThunk)

def instructions : List Instr := words.filterMap decode

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

private def importInstructions (offset : Address) : List Instr :=
  [.adr true (.gpr 16) 0x1000,
   .ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) offset), .br (.gpr 16)]

theorem import_decode :
    pollThunk.map decode = (importInstructions 0xb80).map some ∧
    receiveThunk.map decode = (importInstructions 0xbb0).map some ∧
    errorThunk.map decode = (importInstructions 0xb78).map some := by decide +kernel

def clockPC (base : Address) : Address := base - 0x330
def endpointPC (base : Address) : Address := base - 0x3c0
def pollPC (base : Address) : Address := base + 0xc00
def receivePC (base : Address) : Address := base + 0xc0c
def errorPC (base : Address) : Address := base + 0xbd0

def bodyCalls : List (Nat × Address) :=
  (instructions.zipIdx).filterMap fun (i, index) =>
    match i with
    | .bl delta => some (index, BitVec.ofNat 64 (4 * index) + delta)
    | _ => none

theorem call_targets :
    bodyCalls = [(9, clockPC 0), (23, pollPC 0), (36, receivePC 0),
      (42, endpointPC 0), (59, clockPC 0), (65, errorPC 0)] := by decide +kernel

end Discv5.ShellReceive.ARM64.Windows
