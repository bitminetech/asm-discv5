import ImportedProofs.Secp256k1PointAffine.X86_64.PowerEffect
import ImportedProofs.Secp256k1PointAffine.Arithmetic

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModPow.X86_64 (Readable Writable)
open Crypto.P256.ModMul.X86_64 (readLimbs)

def callStack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 304
def callReturn (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def callOutput (s : Cpu) : Region := ⟨s.regs.get .rdi, 64⟩
def callInput (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩
def callImage (s : Cpu) : Region := ⟨s.rip, 0x798⟩
def fieldRecord (s : Cpu) : Region := regionSlice (callImage s) modulusOffset 72
def exponentRecord (s : Cpu) : Region := regionSlice (callImage s) exponentOffset 32

def scope (s : Cpu) : BorrowScope where
  shared p := (callInput s).Contains p ∨ (callImage s).Contains p ∨ (callReturn s).Contains p
  exclusive p := (callStack s).Contains p ∨ (callOutput s).Contains p

structure WrapperEntry (s : Cpu) (a : Authority) : Prop where
  live : s.ms = none
  wrapper : loaded instructions s.rip s
  power : loaded ((familyAt s.rip).bytes .exponentiate) ((familyAt s.rip).address .exponentiate) s
  multiplier : loaded ((familyAt s.rip).bytes .multiply) ((familyAt s.rip).address .multiply) s
  wrapperCode : CodeAuthority instructions s.rip a
  powerCode : CodeAuthority ((familyAt s.rip).bytes .exponentiate) ((familyAt s.rip).address .exponentiate) a
  multiplierCode : CodeAuthority ((familyAt s.rip).bytes .multiply) ((familyAt s.rip).address .multiply) a
  imageValid : (callImage s).Valid
  stackRead : Readable (callStack s) a
  stackWrite : Writable (callStack s) a
  link : Readable (callReturn s) a
  outputRead : Readable (callOutput s) a
  outputWrite : Writable (callOutput s) a
  input : Readable (callInput s) a
  field : Readable (fieldRecord s) a
  exponent : Readable (exponentRecord s) a
  stackSize : 304 ≤ (s.regs.get .rsp).toNat
  stackAlignment : (s.regs.get .rsp).toNat % 16 = 8
  linkCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stackPoint : (callStack s).Disjoint (callInput s)
  stackOutput : (callStack s).Disjoint (callOutput s)
  stackCode : (callStack s).Disjoint (callImage s)
  outputPoint : (callOutput s).Disjoint (callInput s)
  outputCode : (callOutput s).Disjoint (callImage s)
  linkOutput : (callReturn s).Disjoint (callOutput s)
  fieldValue : (readLimbs s.mem (fieldRecord s).base).value = prime
  n0Value : (s.mem.readSize .q ((fieldRecord s).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs s.mem ((fieldRecord s).base + 40#64)).value = 0x1000003d1
  exponentValue : (readLimbs s.mem (exponentRecord s).base).value = inverseExponent
  xReduced : (readLimbs s.mem (callInput s).base).value < prime
  yReduced : (readLimbs s.mem ((callInput s).base + 32#64)).value < prime
  zReduced : (readLimbs s.mem ((callInput s).base + 64#64)).value < prime

theorem Readable.slice {r : Region} {a : Authority} (h : Readable r a) (off size : Nat)
    (fits : off + size ≤ r.bytes) : Readable (regionSlice r off size) a :=
  ⟨regionSlice_valid _ _ _ h.extent fits, fun p hit => h.read p (regionSlice_inside _ _ _ h.extent fits p hit)⟩

theorem Writable.slice {r : Region} {a : Authority} (h : Writable r a) (off size : Nat)
    (fits : off + size ≤ r.bytes) : Writable (regionSlice r off size) a :=
  ⟨regionSlice_valid _ _ _ h.extent fits, fun p hit => h.write p (regionSlice_inside _ _ _ h.extent fits p hit)⟩

end Discv5.Imported.Secp256k1PointAffine.X86_64
