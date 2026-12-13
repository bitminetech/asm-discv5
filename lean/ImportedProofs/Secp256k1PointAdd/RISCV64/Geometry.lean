import ImportedProofs.Secp256k1PointAdd.RISCV64.Replay
import ImportedProofs.Secp256k1PointAffine.RISCV64.MemoryGrants

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)

def stack (s : CPU) : Region := ⟨s.reg 2 - 592#64, 592⟩
inductive Input where
  | first | second

def Input.register : Input → Crypto.RISCV64.Reg
  | .first => 11
  | .second => 12

def Input.offset : Input → Nat
  | .first => 0
  | .second => 96

def source (s : CPU) (input : Input) : Region := ⟨s.reg input.register, 96⟩
def destination (s : CPU) : Region := ⟨s.reg 10, 96⟩
def modulus (base : Addr) : Region := ⟨base + BitVec.ofNat 64 modulusOffset, 40⟩
def b3 (base : Addr) : Region := ⟨base + BitVec.ofNat 64 b3Offset, 32⟩

def codeRegion (base : Addr) (r : Image) : Region :=
  ⟨imageAddress base r, byteLength (imageBytes r)⟩

/-- Sail Linux user-mode fetch reads the four-byte window starting at the
instruction PC. The last instruction in each image is a compressed return. -/
def fetchRegion (base : Addr) (r : Image) : Region :=
  ⟨(codeRegion base r).base, (codeRegion base r).bytes + 2⟩

def nestedStack (s : CPU) : Region := regionSlice (stack s) 0 32
def slotRegion (s : CPU) (slot : Slot) : Region := regionSlice (stack s) (32 + slot.offset) 32
def spillRegion (s : CPU) : Region := regionSlice (stack s) 480 104

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ i, (fetchRegion base i).Contains p) ∨
    (modulus base).Contains p ∨ (b3 base).Contains p ∨
    ((∃ input, (source s input).Contains p) ∧ ¬ (destination s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

def pointAt (m : Crypto.RISCV64.Memory) (p : Addr) :=
  montgomeryPoint (ValueAt m p) (ValueAt m (p + 32#64)) (ValueAt m (p + 64#64))

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  loaded : Loaded (familyAt base) cpu.mem
  codeValid : ∀ i, (fetchRegion base i).Valid
  codeAligned : ∀ i, (fetchRegion base i).base.toNat % 2 = 0
  codeExecutable : ∀ i, cpu.mem.canExec (fetchRegion base i).base (fetchRegion base i).bytes = true
  stackSize : 592 ≤ (cpu.reg 2).toNat
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  returnOutside : ∀ i, ¬ (codeRegion base i).Contains (cpu.reg 1)
  compatible : ∀ input, (destination cpu).base = (source cpu input).base ∨
    (destination cpu).Disjoint (source cpu input)
  stackInput : ∀ input, (stack cpu).Disjoint (source cpu input)
  stackOutput : (stack cpu).Disjoint (destination cpu)
  stackCode : ∀ i, (stack cpu).Disjoint (fetchRegion base i)
  stackModulus : (stack cpu).Disjoint (modulus base)
  stackB3 : (stack cpu).Disjoint (b3 base)
  outputCode : ∀ i, (destination cpu).Disjoint (fetchRegion base i)
  outputModulus : (destination cpu).Disjoint (modulus base)
  outputB3 : (destination cpu).Disjoint (b3 base)
  inputRead : ∀ input, Readable cpu.mem (source cpu input)
  stackRead : Readable cpu.mem (stack cpu)
  stackWrite : Writable cpu.mem (stack cpu)
  outputWrite : Writable cpu.mem (destination cpu)
  modulusRead : Readable cpu.mem (modulus base)
  b3Read : Readable cpu.mem (b3 base)
  modulusValue : ValueAt cpu.mem (modulus base).base = prime
  inverseValue : (cpu.mem.read64 ((modulus base).base + 32#64)).toNat = 0xd838091dd2253531
  b3Value : ValueAt cpu.mem (b3 base).base = 0x1500005025
  xReduced : ∀ input, ValueAt cpu.mem (source cpu input).base < prime
  yReduced : ∀ input, ValueAt cpu.mem ((source cpu input).base + 32#64) < prime
  zReduced : ∀ input, ValueAt cpu.mem ((source cpu input).base + 64#64) < prime
  point : ∀ input, Valid (pointAt cpu.mem (source cpu input).base)
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

theorem slot_fit (slot : Slot) : 32 + slot.offset + 32 ≤ 480 := by cases slot <;> decide

theorem slot_aligned (slot : Slot) : (32 + slot.offset) % 8 = 0 := by cases slot <;> decide

theorem code_inside {base : Addr} {r : Image} {p : Addr}
    (hit : (codeRegion base r).Contains p) : (fetchRegion base r).Contains p := by
  change (codeRegion base r).base.toNat ≤ p.toNat ∧
    p.toNat < (codeRegion base r).base.toNat + (codeRegion base r).bytes at hit
  change (codeRegion base r).base.toNat ≤ p.toNat ∧
    p.toNat < (codeRegion base r).base.toNat + ((codeRegion base r).bytes + 2)
  omega

theorem slot_valid {s : CPU} (stackValid : (stack s).Valid) (slot : Slot) :
    (slotRegion s slot).Valid :=
  regionSlice_valid _ _ _ stackValid (Nat.le_trans (slot_fit slot) (by change 480 ≤ 592; decide))

theorem slot_inside {s : CPU} (stackValid : (stack s).Valid) (slot : Slot) (p : Addr) :
    (slotRegion s slot).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ stackValid (Nat.le_trans (slot_fit slot) (by change 480 ≤ 592; decide)) p

end Discv5.Imported.Secp256k1PointAdd.RISCV64
