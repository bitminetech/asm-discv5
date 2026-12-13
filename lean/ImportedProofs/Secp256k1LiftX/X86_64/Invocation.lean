import ImportedProofs.Secp256k1LiftX.X86_64.CallReplay
import ImportedProofs.Secp256k1LiftX.Arithmetic

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable)
open Crypto.P256.ModMul.X86_64 (readLimbs)

def stackReserve (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 432
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 33⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def linkedImage (s : Cpu) : Region := ⟨s.rip, 0x14e8⟩
def constantsRegion (s : Cpu) : Region := regionSlice (linkedImage s) 0x1358 104
def sevenRegion (s : Cpu) : Region := regionSlice (linkedImage s) 0x1488 32
def exponentRegion (s : Cpu) : Region := regionSlice (linkedImage s) 0x14c8 32

def scope (s : Cpu) : BorrowScope where
  shared p := (inputRegion s).Contains p ∨ (linkedImage s).Contains p ∨ (returnSlot s).Contains p
  exclusive p := (stackReserve s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (s : Cpu) (a : Authority) : Prop where
  live : s.ms = none
  code : ∀ r : Routine, loaded (r.bytes) (r.address s.rip) s
  executable : ∀ r : Routine, CodeAuthority r.bytes (r.address s.rip) a
  image : (linkedImage s).Valid
  near : ∀ i < (linkedImage s).bytes, canonical (s.rip + BitVec.ofNat 64 i) = true
  stackRead : Readable (stackReserve s) a
  stackWrite : Writable (stackReserve s) a
  link : Readable (returnSlot s) a
  input : Readable (inputRegion s) a
  outputRead : Readable (outputRegion s) a
  outputWrite : Writable (outputRegion s) a
  constants : Readable (constantsRegion s) a
  seven : Readable (sevenRegion s) a
  exponent : Readable (exponentRegion s) a
  room : 432 ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  returns : canonical (returnPC s) = true
  stackInput : (stackReserve s).Disjoint (inputRegion s)
  stackOutput : (stackReserve s).Disjoint (outputRegion s)
  stackCode : (stackReserve s).Disjoint (linkedImage s)
  outputInput : (outputRegion s).Disjoint (inputRegion s)
  outputCode : (outputRegion s).Disjoint (linkedImage s)
  linkOutput : (returnSlot s).Disjoint (outputRegion s)
  returnOutside : ¬ (linkedImage s).Contains (returnPC s)
  modulus : (readLimbs s.mem (constantsRegion s).base).value = prime
  inverse : (s.mem.readSize .q ((constantsRegion s).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs s.mem ((constantsRegion s).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  montR2 : (readLimbs s.mem ((constantsRegion s).base + 72#64)).value = 0x1000007a2000e90a1
  montSeven : (readLimbs s.mem (sevenRegion s).base).value = Crypto.P256.ModPow.encodeMont prime 7
  sqrtExponent : (readLimbs s.mem (exponentRegion s).base).value = (prime + 1) / 4

/-- Wrapper state at a child preparation boundary. -/
structure BodyContext (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 248#64
  output : t.regs.get .rbx = s.regs.get .rdi
  input : t.regs.get .rbp = s.regs.get .rsi
  table : t.regs.get .r15 = (constantsRegion s).base

theorem Entered.context {s t : Cpu} (h : Entered s t) : BodyContext s t :=
  ⟨h.live, h.stack, h.output, h.input, h.modulus⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
