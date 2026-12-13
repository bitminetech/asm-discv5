import ImportedProofs.Secp256k1PointAdd.ARM64.Replay
import Proofs.HMACSHA256.RegionSlice

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (cells_preserved)

abbrev Word := BitVec 64

def stack (s : Arm64.State) : Region := ⟨s.sp - 544#64, 544⟩
inductive Input where
  | first | second

def Input.register : Input → Arm64.Reg
  | .first => .x1
  | .second => .x2

def source (s : Arm64.State) (input : Input) : Region :=
  ⟨s.readReg64 input.register, 96⟩
def destination (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 96⟩
def modulus (base : Word) : Region := ⟨base + BitVec.ofNat 64 modulusOffset, 40⟩
def b3 (base : Word) : Region := ⟨base + BitVec.ofNat 64 b3Offset, 32⟩

def codeRegion (base : Word) : Image → Region
  | .wrapper => ⟨base, 952⟩
  | .child op => ⟨base + BitVec.ofNat 64 (childOffset op), 4 * childSteps op⟩

def slotRegion (s : Arm64.State) (slot : Slot) : Region :=
  regionSlice (stack s) slot.offset 32

def spillRegion (s : Arm64.State) : Region := regionSlice (stack s) 448 96

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ i, (codeRegion base i).Contains p) ∨
    (modulus base).Contains p ∨ (b3 base).Contains p ∨
    ((∃ input, (source s input).Contains p) ∧ ¬ (destination s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

def Readable (r : Region) (m : Arm64.Memory) : Prop :=
  ∀ p, r.Contains p → m.canRead p 1 = true

def Writable (r : Region) (m : Arm64.Memory) : Prop :=
  ∀ p, r.Contains p → m.canWrite p 1 = true

def ValueAt (m : Arm64.Memory) (p : Word) := (readLimbs m p).value

def pointAt (m : Arm64.Memory) (p : Word) :=
  montgomeryPoint (ValueAt m p) (ValueAt m (p + 32#64)) (ValueAt m (p + 64#64))

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  loaded : ImagesLoaded base cpu.mem
  codeValid : ∀ i, (codeRegion base i).Valid
  stackValid : (stack cpu).Valid
  inputValid : ∀ input, (source cpu input).Valid
  outputValid : (destination cpu).Valid
  modulusValid : (modulus base).Valid
  b3Valid : (b3 base).Valid
  aligned : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : ∀ input, (source cpu input).base.toNat % 8 = 0
  outputAligned : (destination cpu).base.toNat % 8 = 0
  modulusAligned : (modulus base).base.toNat % 8 = 0
  b3Aligned : (b3 base).base.toNat % 8 = 0
  returnOutside : ∀ i, ¬ (codeRegion base i).Contains (cpu.readReg64 .lr)
  compatible : ∀ input, (destination cpu).base = (source cpu input).base ∨
    (destination cpu).Disjoint (source cpu input)
  stackInput : ∀ input, (stack cpu).Disjoint (source cpu input)
  stackOutput : (stack cpu).Disjoint (destination cpu)
  stackCode : ∀ i, (stack cpu).Disjoint (codeRegion base i)
  stackModulus : (stack cpu).Disjoint (modulus base)
  stackB3 : (stack cpu).Disjoint (b3 base)
  outputCode : ∀ i, (destination cpu).Disjoint (codeRegion base i)
  outputModulus : (destination cpu).Disjoint (modulus base)
  outputB3 : (destination cpu).Disjoint (b3 base)
  inputRead : ∀ input, Readable (source cpu input) cpu.mem
  stackRead : Readable (stack cpu) cpu.mem
  stackWrite : Writable (stack cpu) cpu.mem
  outputWrite : Writable (destination cpu) cpu.mem
  modulusRead : Readable (modulus base) cpu.mem
  b3Read : Readable (b3 base) cpu.mem
  modulusValue : ValueAt cpu.mem (modulus base).base = prime
  inverseValue : cpu.mem.read64 ((modulus base).base + 32#64) = 0xd838091dd2253531
  b3Value : ValueAt cpu.mem (b3 base).base = 0x1500005025
  xReduced : ∀ input, ValueAt cpu.mem (source cpu input).base < prime
  yReduced : ∀ input, ValueAt cpu.mem ((source cpu input).base + 32#64) < prime
  zReduced : ∀ input, ValueAt cpu.mem ((source cpu input).base + 64#64) < prime
  point : ∀ input, Valid (pointAt cpu.mem (source cpu input).base)
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

theorem slot_fit (slot : Slot) : slot.offset + 32 ≤ 448 := by cases slot <;> decide

theorem slot_valid {s : Arm64.State} (h : (stack s).Valid) (slot : Slot) :
    (slotRegion s slot).Valid :=
  regionSlice_valid _ _ _ h (Nat.le_trans (slot_fit slot) (by change 448 ≤ 544; decide))

theorem slot_inside {s : Arm64.State} (h : (stack s).Valid) (slot : Slot) (p : Word) :
    (slotRegion s slot).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ h (Nat.le_trans (slot_fit slot) (by change 448 ≤ 544; decide)) p

theorem spill_inside {s : Arm64.State} (h : (stack s).Valid) (p : Word) :
    (spillRegion s).Contains p → (stack s).Contains p := regionSlice_inside _ 448 96 h (by change 448 + 96 ≤ 544; decide) p

theorem spill_valid {s : Arm64.State} (h : (stack s).Valid) : (spillRegion s).Valid :=
  regionSlice_valid _ 448 96 h (by change 448 + 96 ≤ 544; decide)

theorem slice_apart {r : Region} {i j : Nat} (valid : r.Valid) (hi : i + 32 ≤ r.bytes)
    (hj : j + 32 ≤ r.bytes) (separate : i + 32 ≤ j ∨ j + 32 ≤ i) :
    (regionSlice r i 32).Disjoint (regionSlice r j 32) := by
  have noWrap (k : Nat) (hk : k + 32 ≤ r.bytes) :
      (r.base + BitVec.ofNat 64 k).toNat = r.base.toNat + k := by
    change r.base.toNat + r.bytes ≤ 2 ^ 64 at valid
    have bound : r.base.toNat + k < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt bound]
  intro p h
  change ((r.base + BitVec.ofNat 64 i).toNat ≤ p.toNat ∧
    p.toNat < (r.base + BitVec.ofNat 64 i).toNat + 32) ∧
    ((r.base + BitVec.ofNat 64 j).toNat ≤ p.toNat ∧
    p.toNat < (r.base + BitVec.ofNat 64 j).toNat + 32) at h
  rw [noWrap i hi, noWrap j hj] at h
  omega

theorem slots_apart {s : Arm64.State} (valid : (stack s).Valid) {i j : Slot} (ne : i ≠ j) :
    (slotRegion s i).Disjoint (slotRegion s j) := by
  refine slice_apart valid (Nat.le_trans (slot_fit i) (by change 448 ≤ 544; decide))
    (Nat.le_trans (slot_fit j) (by change 448 ≤ 544; decide)) ?_
  cases i <;> cases j <;> first | exact (ne rfl).elim | decide

theorem read_block {m : Arm64.Memory} {r : Region} (valid : r.Valid) (read : Readable r m)
    (off : Nat) (fit : off + 32 ≤ r.bytes) : ReadBlock m (r.base + BitVec.ofNat 64 off) := by
  have h (d : Nat) (b : d + 8 ≤ 32) :
      m.canRead (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 d) 8 = true := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ valid read _ _ (by omega)
  exact ⟨by simpa using h 0 (by decide), h 8 (by decide), h 16 (by decide), h 24 (by decide)⟩

theorem write_block {m : Arm64.Memory} {r : Region} (valid : r.Valid) (write : Writable r m)
    (off : Nat) (fit : off + 32 ≤ r.bytes) : WriteBlock m (r.base + BitVec.ofNat 64 off) := by
  have h (d : Nat) (b : d + 8 ≤ 32) :
      m.canWrite (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 d) 8 = true := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ valid write _ _ (by omega)
  exact ⟨by simpa using h 0 (by decide), h 8 (by decide), h 16 (by decide), h 24 (by decide)⟩

theorem read_limbs_eq {m n : Arm64.Memory} (r : Region) (valid : r.Valid) (off : Nat)
    (fit : off + 32 ≤ r.bytes) (same : ∀ p, r.Contains p → m.cells p = n.cells p) :
    readLimbs m (r.base + BitVec.ofNat 64 off) = readLimbs n (r.base + BitVec.ofNat 64 off) := by
  have word (d : Nat) (hd : d + 8 ≤ 32) :
      m.read64 (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 d) =
        n.read64 (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 d) := by
    apply read64_eq_of_cells
    intro i
    apply same
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by have := i.isLt; omega)
  unfold readLimbs
  rw [word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  simpa using word 0 (by decide)

theorem other_limbs {m : Arm64.Memory} {s : Arm64.State} (valid : (stack s).Valid)
    {i j : Slot} (apart : i ≠ j) (value : Words) :
    readLimbs (writeLimbs m (slotRegion s i).base value) (slotRegion s j).base =
      readLimbs m (slotRegion s j).base := by
  have safe := slots_apart valid apart
  have h := read_limbs_eq (slotRegion s j) (slot_valid valid j) 0 (by rfl)
    (fun p hp => cells_preserved m _ value p (by rfl) (slot_valid valid i) (fun ht => safe p ⟨ht, hp⟩))
  simpa using h

end Discv5.Imported.Secp256k1PointAdd.ARM64
