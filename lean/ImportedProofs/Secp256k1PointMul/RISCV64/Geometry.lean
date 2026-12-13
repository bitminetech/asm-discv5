import ImportedProofs.Secp256k1PointMul.RISCV64.Replay
import ImportedProofs.Secp256k1PointAdd.RISCV64.Geometry
import ImportedProofs.Secp256k1PointDouble.RISCV64.Geometry
import ImportedProofs.Secp256k1PointMul.Scalar

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Secp256k1PointDouble (Valid prime)

abbrev pointAt := Secp256k1PointAdd.RISCV64.pointAt
abbrev ValueAt := Secp256k1PointDouble.RISCV64.ValueAt

def privateBytes : Nat := 992

def stack (s : CPU) : Region := ⟨s.reg 2 - BitVec.ofNat 64 privateBytes, privateBytes⟩
def coreSP (s : CPU) : Addr := s.reg 2 - 400#64

def source (s : CPU) : Region := ⟨s.reg 12, 96⟩
def scalar (s : CPU) : Region := ⟨s.reg 11, 32⟩
def destination (s : CPU) : Region := ⟨s.reg 10, 96⟩
def modulus (base : Addr) : Region := ⟨base + BitVec.ofNat 64 modulusOffset, 72⟩
def b3 (base : Addr) : Region := Secp256k1PointAdd.RISCV64.b3 (addBase base)

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ i, (fetchRegion base i).Contains p) ∨ (modulus base).Contains p ∨
    (b3 base).Contains p ∨
    (((source s).Contains p ∨ (scalar s).Contains p) ∧ ¬(destination s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

def scalarAt (s : CPU) : Nat := ValueAt s.mem (scalar s).base

structure Reduced (m : Memory) (p : Addr) : Prop where
  x : ValueAt m p < prime
  y : ValueAt m (p + 32#64) < prime
  z : ValueAt m (p + 64#64) < prime

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  loaded : Loaded (familyAt base) cpu.mem
  codeValid : ∀ i, (fetchRegion base i).Valid
  codeAligned : ∀ i, (fetchRegion base i).base.toNat % 2 = 0
  codeExecutable : ∀ i, cpu.mem.canExec (fetchRegion base i).base (fetchRegion base i).bytes = true
  stackSize : privateBytes ≤ (cpu.reg 2).toNat
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  returnOutside : ∀ i, ¬(imageRegion base i).Contains (cpu.reg 1)
  sourceValid : (source cpu).Valid
  scalarValid : (scalar cpu).Valid
  destinationValid : (destination cpu).Valid
  modulusValid : (modulus base).Valid
  b3Valid : (b3 base).Valid
  stackInput : (stack cpu).Disjoint (source cpu)
  stackScalar : (stack cpu).Disjoint (scalar cpu)
  stackOutput : (stack cpu).Disjoint (destination cpu)
  stackCode : ∀ i, (stack cpu).Disjoint (fetchRegion base i)
  stackModulus : (stack cpu).Disjoint (modulus base)
  stackB3 : (stack cpu).Disjoint (b3 base)
  outputCode : ∀ i, (destination cpu).Disjoint (fetchRegion base i)
  outputModulus : (destination cpu).Disjoint (modulus base)
  outputB3 : (destination cpu).Disjoint (b3 base)
  inputRead : Readable cpu.mem (source cpu)
  scalarRead : Readable cpu.mem (scalar cpu)
  stackRead : Readable cpu.mem (stack cpu)
  stackWrite : Writable cpu.mem (stack cpu)
  outputWrite : Writable cpu.mem (destination cpu)
  modulusRead : Readable cpu.mem (modulus base)
  b3Read : Readable cpu.mem (b3 base)
  modulusValue : ValueAt cpu.mem (modulus base).base = prime
  inverseValue : (cpu.mem.read64 ((modulus base).base + 32#64)).toNat = 0xd838091dd2253531
  oneValue : ValueAt cpu.mem ((modulus base).base + 40#64) = 0x1000003d1
  b3Value : ValueAt cpu.mem (b3 base).base = 0x1500005025
  reduced : Reduced cpu.mem (source cpu).base
  point : Valid (pointAt cpu.mem (source cpu).base)
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

inductive Local where
  | accumulator | candidate | base
  deriving DecidableEq

def Local.offset : Local → Nat
  | .accumulator => 592
  | .candidate => 688
  | .base => 784

def localRegion (s : CPU) (slot : Local) : Region := regionSlice (stack s) slot.offset 96
def spill (s : CPU) : Region := regionSlice (stack s) 880 104

def nested (s : CPU) (bytes : Nat) : Region := regionSlice (stack s) (592 - bytes) bytes

theorem stack_valid {base : Addr} (inv : Invocation base) : (stack inv.cpu).Valid := by
  change (inv.cpu.reg 2 - 992#64).toNat + 992 ≤ 2 ^ 64
  rw [BitVec.toNat_sub_of_le]
  · change (inv.cpu.reg 2).toNat - 992 + 992 ≤ 2 ^ 64
    have := (inv.cpu.reg 2).isLt
    have bound := inv.stackSize
    change 992 ≤ (inv.cpu.reg 2).toNat at bound
    omega
  · exact inv.stackSize

theorem local_base (s : CPU) (slot : Local) :
    (localRegion s slot).base = coreSP s + BitVec.ofNat 64 (slot.offset - 592) := by
  cases slot <;> simp only [localRegion, regionSlice, stack, coreSP, privateBytes, Local.offset]
  all_goals bv_omega

theorem local_valid {s : CPU} (h : (stack s).Valid) (slot : Local) : (localRegion s slot).Valid :=
  regionSlice_valid _ _ _ h (by change slot.offset + 96 ≤ 992; cases slot <;> decide)

theorem local_inside {s : CPU} (h : (stack s).Valid) (slot : Local) (p : Addr) :
    (localRegion s slot).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ h (by change slot.offset + 96 ≤ 992; cases slot <;> decide) p

theorem nested_base (s : CPU) {bytes : Nat} (fit : bytes ≤ 592) :
    (nested s bytes).base = coreSP s - BitVec.ofNat 64 bytes := by
  change s.reg 2 - 992#64 + BitVec.ofNat 64 (592 - bytes) =
    s.reg 2 - 400#64 - BitVec.ofNat 64 bytes
  have eq : 592 - bytes + bytes = 592 := by omega
  have bit := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add] at bit
  bv_omega

theorem nested_valid {s : CPU} (h : (stack s).Valid) {bytes : Nat} (fit : bytes ≤ 592) :
    (nested s bytes).Valid :=
  regionSlice_valid _ _ _ h (by omega : 592 - bytes + bytes ≤ 992)

theorem nested_inside {s : CPU} (h : (stack s).Valid) {bytes : Nat} (fit : bytes ≤ 592) (p : Addr) :
    (nested s bytes).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ h (by omega : 592 - bytes + bytes ≤ 992) p

end Discv5.Imported.Secp256k1PointMul.RISCV64
