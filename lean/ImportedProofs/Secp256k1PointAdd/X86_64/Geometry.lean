import ImportedProofs.Secp256k1PointAdd.X86_64.Frame
import Proofs.X86_64.LinkedExecution

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)

inductive Image where
  | wrapper
  | child (op : Operation)

def imageBytes : Image → List (Array UInt8)
  | .wrapper => instructions
  | .child op => childInstructions op

def imageAddress (base : Val) : Image → Val
  | .wrapper => base
  | .child op => base + BitVec.ofNat 64 (childOffset op)

def imageRegion (base : Val) (i : Image) : Region :=
  ⟨imageAddress base i, byteLength (imageBytes i)⟩

/-- Six saved registers, the 456-byte wrapper allocation, and the
56-byte call slot plus largest child spill. The incoming link is shared. -/
def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 560#64, 560⟩
def nested (s : Cpu) : Region := regionSlice (stack s) 0 56
def locals (s : Cpu) : Region := regionSlice (stack s) 56 448
def stackSlot (s : Cpu) (slot : Slot) : Region := regionSlice (stack s) (56 + slot.offset) 32
def spills (s : Cpu) : Region := regionSlice (stack s) 512 48
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def source (s : Cpu) (i : Input) : Region := ⟨s.regs.get i.register, 96⟩
def destination (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def modulus (base : Val) : Region := ⟨base + BitVec.ofNat 64 modulusOffset, 40⟩
def b3 (base : Val) : Region := ⟨base + BitVec.ofNat 64 b3Offset, 32⟩

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ i, (imageRegion base i).Contains p) ∨ (link s).Contains p ∨
    (modulus base).Contains p ∨ (b3 base).Contains p ∨
    ((∃ input, (source s input).Contains p) ∧ ¬ (destination s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

def Readable (a : Authority) (r : Region) : Prop :=
  ∀ p, r.Contains p → canonical p = true ∧ a.readable p

def Writable (a : Authority) (r : Region) : Prop :=
  ∀ p, r.Contains p → canonical p = true ∧ a.writable p

def pointAt (m : Mem) (p : Val) :=
  montgomeryPoint (ValueAt m p) (ValueAt m (p + 32#64)) (ValueAt m (p + 64#64))

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  image : ∀ i, loaded (imageBytes i) (imageAddress base i) cpu
  codeValid : ∀ i, (imageRegion base i).Valid
  code : ∀ i, CodeAuthority (imageBytes i) (imageAddress base i) authority
  continuationCanonical : canonical (cpu.mem.readSize .q (link cpu).base) = true
  continuationOutside : ∀ i, ¬ (imageRegion base i).Contains (cpu.mem.readSize .q (link cpu).base)
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  sourceValid : ∀ input, (source cpu input).Valid
  destinationValid : (destination cpu).Valid
  modulusValid : (modulus base).Valid
  b3Valid : (b3 base).Valid
  aligned : (cpu.regs.get .rsp).toNat % 16 = 8
  sourceAligned : ∀ input, (source cpu input).base.toNat % 8 = 0
  destinationAligned : (destination cpu).base.toNat % 8 = 0
  modulusAligned : (modulus base).base.toNat % 8 = 0
  b3Aligned : (b3 base).base.toNat % 8 = 0
  compatible : ∀ input, (source cpu input).base = (destination cpu).base ∨ (source cpu input).Disjoint (destination cpu)
  stackInput : ∀ input, (stack cpu).Disjoint (source cpu input)
  stackOutput : (stack cpu).Disjoint (destination cpu)
  stackLink : (stack cpu).Disjoint (link cpu)
  stackCode : ∀ i, (stack cpu).Disjoint (imageRegion base i)
  stackModulus : (stack cpu).Disjoint (modulus base)
  stackB3 : (stack cpu).Disjoint (b3 base)
  outputLink : (destination cpu).Disjoint (link cpu)
  outputCode : ∀ i, (destination cpu).Disjoint (imageRegion base i)
  outputModulus : (destination cpu).Disjoint (modulus base)
  outputB3 : (destination cpu).Disjoint (b3 base)
  inputRead : ∀ input, Readable authority (source cpu input)
  stackRead : Readable authority (stack cpu)
  stackWrite : Writable authority (stack cpu)
  linkRead : Readable authority (link cpu)
  outputWrite : Writable authority (destination cpu)
  modulusRead : Readable authority (modulus base)
  b3Read : Readable authority (b3 base)
  modulusValue : ValueAt cpu.mem (modulus base).base = prime
  inverseValue : cpu.mem.readSize .q ((modulus base).base + 32#64) = 0xd838091dd2253531
  b3Value : ValueAt cpu.mem (b3 base).base = 0x1500005025
  xReduced : ∀ input, ValueAt cpu.mem (source cpu input).base < prime
  yReduced : ∀ input, ValueAt cpu.mem ((source cpu input).base + 32#64) < prime
  zReduced : ∀ input, ValueAt cpu.mem ((source cpu input).base + 64#64) < prime
  point : ∀ input, Valid (pointAt cpu.mem (source cpu input).base)
  permissions : ScopedAuthority (scopeAt base cpu) authority

theorem slot_fits (slot : Slot) : 56 + slot.offset + 32 ≤ 504 := by cases slot <;> decide

theorem slot_base (s : Cpu) (slot : Slot) :
    (stackSlot s slot).base = s.regs.get .rsp - 504#64 + BitVec.ofNat 64 slot.offset := by
  change s.regs.get .rsp - 560#64 + BitVec.ofNat 64 (56 + slot.offset) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  bv_omega

theorem slot_valid {s : Cpu} (valid : (stack s).Valid) (slot : Slot) :
    (stackSlot s slot).Valid :=
  regionSlice_valid _ _ _ valid (Nat.le_trans (slot_fits slot) (by decide : 504 ≤ 560))

theorem slot_within {s : Cpu} (valid : (stack s).Valid) (slot : Slot) (p : Val) :
    (stackSlot s slot).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ valid (Nat.le_trans (slot_fits slot) (by decide : 504 ≤ 560)) p

theorem child_slot_apart {s : Cpu} (valid : (stack s).Valid) (slot : Slot) :
    (nested s).Disjoint (stackSlot s slot) :=
  regionSlices_disjoint _ _ _ _ _ valid (by omega) (Nat.le_trans (slot_fits slot) (by decide : 504 ≤ 560))

theorem child_stack (entry current : Cpu) (sp : current.regs.get .rsp = entry.regs.get .rsp - 512#64) :
    mulStack current = nested entry := by
  change Region.mk (current.regs.get .rsp - 48#64) 56 =
    Region.mk (entry.regs.get .rsp - 560#64 + BitVec.ofNat 64 0) 56
  rw [sp, BitVec.add_zero, BitVec.sub_sub]
  rfl

theorem read_value_agree {m n : Mem} {r : Region} (valid : r.Valid) (off : Nat) (fits : off + 32 ≤ r.bytes)
    (same : ∀ p, r.Contains p → m.read p = n.read p) :
    ValueAt m (r.base + BitVec.ofNat 64 off) = ValueAt n (r.base + BitVec.ofNat 64 off) := by
  have word (d : Nat) (bound : d + 8 ≤ 32) :
      m.readSize .q (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 d) =
        n.readSize .q (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 d) := by
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    apply same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  unfold ValueAt readLimbs
  simp only [← Crypto.X86_64.byteView_read64]
  rw [word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  have h := word 0 (by decide)
  change m.readSize .q (_ + 0#64) = n.readSize .q (_ + 0#64) at h
  rw [BitVec.add_zero] at h
  rw [h]

end Discv5.Imported.Secp256k1PointAdd.X86_64
