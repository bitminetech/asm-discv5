import ImportedProofs.Secp256k1PointMul.X86_64.Code
import ImportedProofs.Secp256k1PointAdd.X86_64.Replay
import ImportedProofs.Secp256k1PointDouble.X86_64.Replay
import ImportedProofs.Secp256k1PointMul.Scalar

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Secp256k1PointDouble (Valid prime)

abbrev Readable := Secp256k1PointAdd.X86_64.Readable
abbrev Writable := Secp256k1PointAdd.X86_64.Writable
abbrev ValueAt := Secp256k1PointAdd.X86_64.ValueAt
abbrev pointAt := Secp256k1PointAdd.X86_64.pointAt
abbrev AddImage := Secp256k1PointAdd.X86_64.Image
abbrev DoubleImage := Secp256k1PointDouble.X86_64.Image

inductive Image
  | wrapper
  | add (i : AddImage)
  | double (i : DoubleImage)

def addBase (base : Val) : Val := base + BitVec.ofNat 64 addOffset
def doubleBase (base : Val) : Val := base + BitVec.ofNat 64 doubleOffset

def imageBytes : Image → List (Array UInt8)
  | .wrapper => instructions
  | .add i => Secp256k1PointAdd.X86_64.imageBytes i
  | .double i => Secp256k1PointDouble.X86_64.imageBytes i

def imageAddress (base : Val) : Image → Val
  | .wrapper => base
  | .add i => Secp256k1PointAdd.X86_64.imageAddress (addBase base) i
  | .double i => Secp256k1PointDouble.X86_64.imageAddress (doubleBase base) i

def imageRegion (base : Val) (i : Image) : Region :=
  ⟨imageAddress base i, byteLength (imageBytes i)⟩

def privateBytes : Nat := 912

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - BitVec.ofNat 64 privateBytes, privateBytes⟩
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def source (s : Cpu) : Region := ⟨s.regs.get .rdx, 96⟩
def scalar (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def destination (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def modulus (base : Val) : Region := ⟨base + BitVec.ofNat 64 modulusOffset, 72⟩
def b3 (base : Val) : Region := Secp256k1PointAdd.X86_64.b3 (addBase base)

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ i, (imageRegion base i).Contains p) ∨ (link s).Contains p ∨
    (modulus base).Contains p ∨ (b3 base).Contains p ∨
    (((source s).Contains p ∨ (scalar s).Contains p) ∧ ¬(destination s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

def scalarAt (s : Cpu) : Nat := ValueAt s.mem (scalar s).base

structure Reduced (m : Mem) (p : Val) : Prop where
  x : ValueAt m p < prime
  y : ValueAt m (p + 32#64) < prime
  z : ValueAt m (p + 64#64) < prime

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  image : ∀ i, loaded (imageBytes i) (imageAddress base i) cpu
  codeValid : ∀ i, (imageRegion base i).Valid
  code : ∀ i, CodeAuthority (imageBytes i) (imageAddress base i) authority
  continuationCanonical : canonical (cpu.mem.readSize .q (link cpu).base) = true
  continuationOutside : ∀ i, ¬(imageRegion base i).Contains (cpu.mem.readSize .q (link cpu).base)
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  sourceValid : (source cpu).Valid
  scalarValid : (scalar cpu).Valid
  destinationValid : (destination cpu).Valid
  modulusValid : (modulus base).Valid
  b3Valid : (b3 base).Valid
  aligned : (cpu.regs.get .rsp).toNat % 16 = 8
  sourceAligned : (source cpu).base.toNat % 8 = 0
  scalarAligned : (scalar cpu).base.toNat % 8 = 0
  destinationAligned : (destination cpu).base.toNat % 8 = 0
  modulusAligned : (modulus base).base.toNat % 8 = 0
  b3Aligned : (b3 base).base.toNat % 8 = 0
  stackInput : (stack cpu).Disjoint (source cpu)
  stackScalar : (stack cpu).Disjoint (scalar cpu)
  stackOutput : (stack cpu).Disjoint (destination cpu)
  stackLink : (stack cpu).Disjoint (link cpu)
  stackCode : ∀ i, (stack cpu).Disjoint (imageRegion base i)
  stackModulus : (stack cpu).Disjoint (modulus base)
  stackB3 : (stack cpu).Disjoint (b3 base)
  outputLink : (destination cpu).Disjoint (link cpu)
  outputCode : ∀ i, (destination cpu).Disjoint (imageRegion base i)
  outputModulus : (destination cpu).Disjoint (modulus base)
  outputB3 : (destination cpu).Disjoint (b3 base)
  inputRead : Readable authority (source cpu)
  scalarRead : Readable authority (scalar cpu)
  stackRead : Readable authority (stack cpu)
  stackWrite : Writable authority (stack cpu)
  linkRead : Readable authority (link cpu)
  outputWrite : Writable authority (destination cpu)
  modulusRead : Readable authority (modulus base)
  b3Read : Readable authority (b3 base)
  modulusValue : ValueAt cpu.mem (modulus base).base = prime
  inverseValue : cpu.mem.readSize .q ((modulus base).base + 32#64) = 0xd838091dd2253531
  oneValue : ValueAt cpu.mem ((modulus base).base + 40#64) = 0x1000003d1
  b3Value : ValueAt cpu.mem (b3 base).base = 0x1500005025
  reduced : Reduced cpu.mem (source cpu).base
  point : Valid (pointAt cpu.mem (source cpu).base)
  permissions : ScopedAuthority (scopeAt base cpu) authority

inductive Local where
  | accumulator | candidate | base
  deriving DecidableEq

def Local.offset : Local → Nat
  | .accumulator => 568
  | .candidate => 664
  | .base => 760

def localRegion (s : Cpu) (i : Local) : Region := regionSlice (stack s) i.offset 96
def spill (s : Cpu) : Region := regionSlice (stack s) 864 48
def coreSP (s : Cpu) : Val := s.regs.get .rsp - 344#64

def nested (s : Cpu) (bytes : Nat) : Region := regionSlice (stack s) (560 - bytes) bytes
def childLink (s : Cpu) : Region := regionSlice (stack s) 560 8

theorem local_valid {s : Cpu} (h : (stack s).Valid) (slot : Local) : (localRegion s slot).Valid :=
  regionSlice_valid _ _ _ h (by change slot.offset + 96 ≤ 912; cases slot <;> decide)

theorem local_inside {s : Cpu} (h : (stack s).Valid) (slot : Local) (p : Val) :
    (localRegion s slot).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ h (by change slot.offset + 96 ≤ 912; cases slot <;> decide) p

theorem local_base (s : Cpu) (i : Local) :
    (localRegion s i).base = coreSP s + BitVec.ofNat 64 (i.offset - 568) := by
  cases i <;> simp only [localRegion, regionSlice, stack, coreSP, privateBytes, Local.offset]
  all_goals bv_omega

theorem child_link_base (s : Cpu) : (childLink s).base = coreSP s - 8#64 := by
  change s.regs.get .rsp - 912#64 + 560#64 = s.regs.get .rsp - 344#64 - 8#64
  bv_omega

theorem nested_base (s : Cpu) {bytes : Nat} (fit : bytes ≤ 560) :
    (nested s bytes).base = coreSP s - 8#64 - BitVec.ofNat 64 bytes := by
  change s.regs.get .rsp - 912#64 + BitVec.ofNat 64 (560 - bytes) =
    s.regs.get .rsp - 344#64 - 8#64 - BitVec.ofNat 64 bytes
  have eq : 560 - bytes + bytes = 560 := by omega
  have bit := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add] at bit
  bv_omega

end Discv5.Imported.Secp256k1PointMul.X86_64
