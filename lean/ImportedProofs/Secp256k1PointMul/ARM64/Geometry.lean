import ImportedProofs.Secp256k1PointMul.ARM64.Replay
import ImportedProofs.Secp256k1PointMul.Scalar

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointDouble (FieldElement Valid prime)

abbrev Readable := Secp256k1PointAdd.ARM64.Readable
abbrev Writable := Secp256k1PointAdd.ARM64.Writable
abbrev ValueAt := Secp256k1PointAdd.ARM64.ValueAt
abbrev pointAt := Secp256k1PointAdd.ARM64.pointAt

def privateBytes : Nat := 928

def stack (s : Arm64.State) : Region := stackRegion s.sp privateBytes

def scalar (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def source (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 96⟩
def destination (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 96⟩

def modulus (base : Word) : Region := ⟨base + BitVec.ofNat 64 modulusOffset, 72⟩
def b3 (base : Word) : Region := Secp256k1PointAdd.ARM64.b3 (addBase base)

def codeRegion (base : Word) : Image → Region
  | .wrapper => ⟨base, 364⟩
  | .add i => Secp256k1PointAdd.ARM64.codeRegion (addBase base) i
  | .double i => Secp256k1PointDouble.ARM64.codeRegion (doubleBase base) i

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image, (codeRegion base image).Contains p) ∨
    (modulus base).Contains p ∨ (b3 base).Contains p ∨
    (((scalar s).Contains p ∨ (source s).Contains p) ∧ ¬ (destination s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

def scalarAt (s : Arm64.State) : Nat := ValueAt s.mem (scalar s).base

structure Reduced (memory : Arm64.Memory) (addr : Word) : Prop where
  x : ValueAt memory addr < prime
  y : ValueAt memory (addr + 32) < prime
  z : ValueAt memory (addr + 64) < prime

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  loaded : ImagesLoaded base cpu.mem
  codeValid : ∀ image, (codeRegion base image).Valid
  stackAvailable : privateBytes ≤ cpu.sp.toNat
  stackAligned : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ image, ¬ (codeRegion base image).Contains (cpu.readReg64 .lr)
  sourceValid : (source cpu).Valid
  scalarValid : (scalar cpu).Valid
  outputValid : (destination cpu).Valid
  sourceAligned : (source cpu).base.toNat % 8 = 0
  scalarAligned : (scalar cpu).base.toNat % 8 = 0
  outputAligned : (destination cpu).base.toNat % 8 = 0
  modulusValid : (modulus base).Valid
  b3Valid : (b3 base).Valid
  modulusAligned : (modulus base).base.toNat % 8 = 0
  b3Aligned : (b3 base).base.toNat % 8 = 0
  stackSource : (stack cpu).Disjoint (source cpu)
  stackScalar : (stack cpu).Disjoint (scalar cpu)
  stackOutput : (stack cpu).Disjoint (destination cpu)
  stackCode : ∀ image, (stack cpu).Disjoint (codeRegion base image)
  stackModulus : (stack cpu).Disjoint (modulus base)
  stackB3 : (stack cpu).Disjoint (b3 base)
  outputCode : ∀ image, (destination cpu).Disjoint (codeRegion base image)
  outputModulus : (destination cpu).Disjoint (modulus base)
  outputB3 : (destination cpu).Disjoint (b3 base)
  sourceRead : Readable (source cpu) cpu.mem
  scalarRead : Readable (scalar cpu) cpu.mem
  stackRead : Readable (stack cpu) cpu.mem
  stackWrite : Writable (stack cpu) cpu.mem
  outputWrite : Writable (destination cpu) cpu.mem
  modulusRead : Readable (modulus base) cpu.mem
  b3Read : Readable (b3 base) cpu.mem
  modulusValue : ValueAt cpu.mem (modulus base).base = prime
  inverseValue : cpu.mem.read64 ((modulus base).base + 32) = 0xd838091dd2253531
  oneValue : ValueAt cpu.mem ((modulus base).base + 40) = 0x1000003d1
  b3Value : ValueAt cpu.mem (b3 base).base = 0x1500005025
  reduced : Reduced cpu.mem (source cpu).base
  point : Valid (pointAt cpu.mem (source cpu).base)
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

theorem Invocation.stackValid {base : Word} (inv : Invocation base) : (stack inv.cpu).Valid :=
  stackRegion_valid _ _ inv.stackAvailable

inductive Local where
  | accumulator | candidate | base
  deriving DecidableEq

def Local.offset : Local → Nat
  | .accumulator => 544
  | .candidate => 640
  | .base => 736

def localRegion (s : Arm64.State) (slot : Local) : Region :=
  regionSlice (stack s) slot.offset 96

def childStack (s : Arm64.State) (bytes : Nat) : Region :=
  regionSlice (stack s) (544 - bytes) bytes

def spill (s : Arm64.State) : Region :=
  regionSlice (stack s) 832 96

theorem local_valid {s : Arm64.State} (hs : (stack s).Valid) (slot : Local) :
    (localRegion s slot).Valid :=
  regionSlice_valid _ _ _ hs (by change slot.offset + 96 ≤ 928; cases slot <;> decide)

theorem local_inside {s : Arm64.State} (hs : (stack s).Valid) (slot : Local) (p : Word) :
    (localRegion s slot).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ hs (by change slot.offset + 96 ≤ 928; cases slot <;> decide) p

theorem child_stack_valid {s : Arm64.State} (hs : (stack s).Valid) {bytes : Nat}
    (fit : bytes ≤ 544) : (childStack s bytes).Valid :=
  regionSlice_valid _ _ _ hs (by change 544 - bytes + bytes ≤ 928; omega)

theorem child_stack_inside {s : Arm64.State} (hs : (stack s).Valid) {bytes : Nat}
    (fit : bytes ≤ 544) (p : Word) :
    (childStack s bytes).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ hs (by change 544 - bytes + bytes ≤ 928; omega) p

theorem child_stack_disjoint {s : Arm64.State} (hs : (stack s).Valid) {bytes : Nat}
    (fit : bytes ≤ 544) (slot : Local) :
    (childStack s bytes).Disjoint (localRegion s slot) :=
  regionSlices_disjoint _ _ _ _ _ hs (by cases slot <;> simp [Local.offset] <;> omega)
    (by change slot.offset + 96 ≤ 928; cases slot <;> decide)

theorem local_disjoint {s : Arm64.State} (hs : (stack s).Valid) {a b : Local} (ne : a ≠ b) :
    (localRegion s a).Disjoint (localRegion s b) := by
  have apart : a.offset + 96 ≤ b.offset ∨ b.offset + 96 ≤ a.offset := by
    cases a <;> cases b <;> first | contradiction | decide
  rcases apart with earlier | later
  · exact regionSlices_disjoint _ _ _ _ _ hs earlier (by change b.offset + 96 ≤ 928; cases b <;> decide)
  · have reverse := regionSlices_disjoint (stack s) b.offset 96 a.offset 96 hs later
      (by change a.offset + 96 ≤ 928; cases a <;> decide)
    exact fun p both => reverse p both.symm

theorem local_base (s : Arm64.State) (slot : Local) :
    (localRegion s slot).base = s.sp - 384#64 + BitVec.ofNat 64 (slot.offset - 544) := by
  cases slot <;> simp only [localRegion, regionSlice, stack, stackRegion, privateBytes, Local.offset]
  all_goals bv_omega

theorem child_stack_base (s : Arm64.State) {bytes : Nat} (fit : bytes ≤ 544) :
    childStack s bytes = stackRegion (s.sp - 384#64) bytes := by
  unfold childStack stack
  rw [stackRegion_slice _ _ _ _ (by unfold privateBytes; omega)]
  unfold stackRegion
  congr 1
  have h : privateBytes - (544 - bytes) = 384 + bytes := by unfold privateBytes; omega
  rw [h, BitVec.ofNat_add, ← BitVec.sub_sub]

end Discv5.Imported.Secp256k1PointMul.ARM64
