import Models.Discv5EntrySetRISCV64
import Requirements.Discv5CopyRISCV64
import Proofs.Discv5BucketRISCV64Boundary

noncomputable section
namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

def stateAddress (s : Machine) : Address := (s.regs.get? .x10).getD 0
def keyLoan (s : Machine) : Region := ⟨(s.regs.get? .x11).getD 0, ((s.regs.get? .x12).getD 0).toNat⟩
def valueLoan (s : Machine) : Region := ⟨(s.regs.get? .x13).getD 0, ((s.regs.get? .x14).getD 0).toNat⟩
def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64,112⟩
def countAddress (s : Machine) : Address := stateAddress s + BitVec.ofNat 64 countOffset
def tableAddress (s : Machine) : Address := stateAddress s + BitVec.ofNat 64 entriesOffset
def table (s : Machine) : Region := ⟨countAddress s,8+capacity*slotSize⟩
def slotAddress (s : Machine) (i : Nat) : Address := tableAddress s + BitVec.ofNat 64 (slotSize * i)
def count (p : Placement) (s : Machine) : Nat := (mappedBytes (view p s) (countAddress s) 8).toNat

def bytes (p : Placement) (s : Machine) (a : Address) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec ((view p s).byteAt (a+BitVec.ofNat 64 i))
def slotByte (p : Placement) (initial current : Machine) (i off : Nat) : UInt8 :=
  UInt8.ofBitVec ((view p current).byteAt (slotAddress initial i+BitVec.ofNat 64 off))
def readSlot (p : Placement) (initial current : Machine) (i : Nat) : Discv5.EntrySet.Entry :=
  ⟨bytes p current (slotAddress initial i+BitVec.ofNat 64 keyOffset) (slotByte p initial current i 0).toNat,
   bytes p current (slotAddress initial i+BitVec.ofNat 64 valueOffset) (slotByte p initial current i 1).toNat⟩
def entries (p : Placement) (initial current : Machine) (n : Nat) : List Discv5.EntrySet.Entry :=
  (List.range n).map (readSlot p initial current)
def input (p : Placement) (s : Machine) : Discv5.EntrySet.Entry :=
  ⟨bytes p s (keyLoan s).base (keyLoan s).size,bytes p s (valueLoan s).base (valueLoan s).size⟩
def oldEntries (p : Placement) (s : Machine) : List Discv5.EntrySet.Entry := entries p s s (count p s)

def copyCode (base : Address) : Region := ⟨copyPC base,Discv5.Copy.Image.riscv64.length⟩
def text (base : Address) : List Region := [callerCode base,copyCode base]
def readRegions (s : Machine) : List Region := [stack s,table s,keyLoan s,valueLoan s]
def writeRegions (s : Machine) : List Region := [stack s,table s]
def Readable (s : Machine) (a : Address) : Prop := ∃ r ∈ readRegions s, r.Contains a
def Writable (s : Machine) (a : Address) : Prop := ∃ r ∈ writeRegions s, r.Contains a
def Text (base a : Address) : Prop := ∃ r ∈ text base, r.Contains a

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 |
    .x8 | .x9 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 |
    .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false
structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Loaded (p : Placement) (s : Machine) (base : Address) (bs : List UInt8) : Prop :=
  ∀ i < bs.length, (view p s).byteAt (base+BitVec.ofNat 64 i) = bs[i]!.toBitVec

structure Boundary (p : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ t, Kept initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    (∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t)
  fetch : ∀ t, Stable p initial t → ∀ a n, (n=2 ∨ n=4) →
    (∀ i < n, Text base (a+BitVec.ofNat 64 i)) →
    ReadAt (view p t) t a (p.physical a) n (.InstructionFetch ())
  readByte : ∀ t, Stable p initial t → ∀ a, Readable initial a →
    ReadAt (view p t) t a (p.physical a) 1 (.Load .Data)
  readWord : ∀ t, Stable p initial t → ∀ a, (∀ i < 8, Readable initial (a+BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  writeByte : ∀ t, Stable p initial t → ∀ a, Writable initial a →
    Discv5.StoreBE.RISCV64.OrdinaryByteWrite t a (p.physical a)
  writeWord : ∀ t, Stable p initial t → ∀ a, (∀ i < 8, Writable initial (a+BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → OrdinaryWordWrite t a (p.physical a)
  addressUnmasked : ∀ t, Stable p initial t → ∀ a, Readable initial a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  execGrant : ∀ a, Text base a → p.executable a ∧ p.ordinary (p.physical a)
  readGrant : ∀ a, Readable initial a → p.readable a ∧ p.ordinary (p.physical a)
  writeGrant : ∀ a, Writable initial a → p.writable a ∧ p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ j < 8, Writable initial (a+BitVec.ofNat 64 j)) → a.toNat % 8 = 0 →
    ∀ i < 8, p.physical (a+BitVec.ofNat 64 i) = p.physical a+BitVec.ofNat 64 i
  backingSeparate : ∀ a b, a ≠ b → Writable initial a → (Readable initial b ∨ Writable initial b) →
    p.physical a ≠ p.physical b
  codeSeparate : ∀ a b, Writable initial a → Text base b → p.physical a ≠ p.physical b

structure Entry (p : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  loaded : Loaded p s base image
  copyLoaded : Loaded p s (copyPC base) Discv5.Copy.Image.riscv64
  textValid : ∀ r ∈ text base, r.Valid
  textDisjoint : (callerCode base).Disjoint (copyCode base)
  alignment : base.toNat % 2 = 0
  calleeBelow : 4464 ≤ base.toNat
  copyAlignment : (copyPC base).toNat % 4 = 0
  stateReg : s.regs.get? .x10 = some (stateAddress s)
  keyReg : s.regs.get? .x11 = some (keyLoan s).base
  keyLengthReg : s.regs.get? .x12 = some (BitVec.ofNat 64 (keyLoan s).size)
  valueReg : s.regs.get? .x13 = some (valueLoan s).base
  valueLengthReg : s.regs.get? .x14 = some (BitVec.ofNat 64 (valueLoan s).size)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackBelow : 112 ≤ (stackPointer s).toNat
  stackAligned : (stackPointer s).toNat % 16 = 0
  stateValid : (stateAddress s).toNat + entriesOffset + capacity*slotSize ≤ 2^64
  stateAligned : (stateAddress s).toNat % 8 = 0
  keySize : 0 < (keyLoan s).size ∧ (keyLoan s).size ≤ keyCapacity
  valueSize : (valueLoan s).size ≤ valueCapacity
  countBound : count p s ≤ capacity
  slotsValid : ∀ e ∈ oldEntries p s, e.Valid
  sorted : (oldEntries p s).Pairwise (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1)
  readValid : ∀ r ∈ readRegions s, r.Valid
  stackApart : ∀ r ∈ [table s,keyLoan s,valueLoan s,callerCode base,copyCode base], (stack s).Disjoint r
  tableApart : ∀ r ∈ [keyLoan s,valueLoan s,callerCode base,copyCode base], (table s).Disjoint r
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkOutside : ¬Text base (link s)
  platform : Boundary p s base

end Discv5.EntrySet.RISCV64
