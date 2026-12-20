import ImportedProofs.Discv5ENRDecode.X86FirstReturn

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope CallAccess DataRace)
open Crypto.X86_64 (Event Environment platformState)
open Discv5.IDVerify.X86_64 (verifierRegion)

/-- Distances from the linked Hash wrapper to each external digest entry. -/
def shaDistance : LinkLayout → Int
  | .linuxNode => 0x4be0
  | .unixRunner => 0x46a0
  | .macosNode => 0x4e10
  | .windows => -0x57f0

def keccakDistance (layout : LinkLayout) : Int := shaDistance layout + 0x4b0

def linkedSHA (layout : LinkLayout) (base : Val) : Val :=
  hashBase base + BitVec.ofInt 64 (shaDistance layout)

def linkedKeccak (layout : LinkLayout) (base : Val) : Val :=
  hashBase base + BitVec.ofInt 64 (keccakDistance layout)

def shaRelocation (layout : LinkLayout) : UInt32 :=
  UInt32.ofNat (BitVec.ofInt 32 (shaDistance layout - 74)).toNat

def keccakRelocation (layout : LinkLayout) : UInt32 :=
  UInt32.ofNat (BitVec.ofInt 32 (keccakDistance layout - 81)).toNat

structure Deployment (layout : LinkLayout) where
  base : Val
  encoded : Region
  scratch : Region
  output : Val
  sp : Val

namespace Deployment

variable {layout : LinkLayout} (d : Deployment layout)

def sha := linkedSHA layout d.base
def keccak := linkedKeccak layout d.base
def out : Region := ⟨d.output, 3208⟩
def stack : Region := ⟨d.sp - 1920#64, 1920⟩
def link : Region := ⟨d.sp, 8⟩

def resident (p : Val) :=
  (Region.mk d.base 1178).Contains p ∨ (Region.mk (namePtr d.base) keyTable.length).Contains p ∨
  (clearCode d.base).Contains p ∨ (loadCode d.base).Contains p ∨ (copyCode d.base).Contains p ∨
  (Region.mk (parseBase d.base layout) 1394).Contains p ∨ (headerCode d.base).Contains p ∨
  (pointRegion (pointBase d.base layout)).Contains p ∨ (verifierRegion (verifyBase d.base layout)).Contains p ∨
  hashResidentByte (hashBase d.base) d.sha d.keccak p

def scope : BorrowScope where
  shared p := d.resident p ∨ d.encoded.Contains p ∨ d.link.Contains p
  exclusive p := d.scratch.Contains p ∨ d.out.Contains p ∨ d.stack.Contains p

def visible (p : Val) := d.scope.shared p ∨ (Region.mk d.scratch.base 8).Contains p

/-- Independently supplied allocation bounds. The return slot is read-only
    and accounts for the last eight bytes of the 1,928-byte stack allowance. -/
structure Storage : Prop where
  inputValid : d.encoded.Valid
  scratchValid : d.scratch.Valid
  headerFits : 8 ≤ d.scratch.bytes
  outputValid : d.out.Valid
  stackRoom : 1920 ≤ d.sp.toNat
  stackValid : d.stack.Valid
  returnValid : d.link.Valid
  alignInput : d.encoded.base.toNat % 8 = 0
  alignScratch : d.scratch.base.toNat % 8 = 0
  alignOutput : d.output.toNat % 8 = 0
  alignStack : d.sp.toNat % 16 = 8
  exclusive : ∀ p, d.scope.exclusive p → ¬d.scope.shared p
  separate : d.scratch.Disjoint d.out
  scratchStack : d.scratch.Disjoint d.stack
  outputStack : d.out.Disjoint d.stack

end Deployment

variable {layout : LinkLayout}

structure Invocation (d : Deployment layout) where
  cpu : Cpu
  off : Nat
  wire : ByteArray
  caller : Authority
  point : Authority
  verify : Authority
  storage : d.Storage
  input : cpu.regs.get .rdi = d.encoded.base
  work : cpu.regs.get .rsi = d.scratch.base
  dst : cpu.regs.get .rdx = d.output
  stack : cpu.regs.get .rsp = d.sp
  forward : cpu.flags.df = false
  header : scratchCapacity cpu = d.scratch.bytes
  encoded : Rlp.Layout.ByteListAt cpu.mem.read d.encoded off wire
  grants : DecoderGrants d.scope caller point verify
  entry : DecoderEntry d.base layout caller point verify d.sha d.keccak (shaRelocation layout)
    (keccakRelocation layout) cpu d.encoded.bytes off wire
  external : ExternalPC d.base layout caller d.sha d.keccak (returnPC cpu)

end Discv5.ENRDecode.X86_64
