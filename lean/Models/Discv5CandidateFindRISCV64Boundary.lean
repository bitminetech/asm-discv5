import Models.Discv5CandidateFindRISCV64
import Proofs.Discv5BucketRISCV64Boundary

noncomputable section

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)

open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)
open Discv5.Reference.CandidateFind

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x17 |
    .x8 | .x9 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  nondeterminism : t.choiceState = s.choiceState

def Stable (placement : Placement) (initial current : Machine) : Prop :=
  Kept initial current ∧ RAMFrame placement.ordinary initial current

def InputCode (base : Address) (address : Address) : Prop :=
  (callerCode base).Contains address ∨ (calleeCode base).Contains address

def tableLoan (s : Machine) : Region := ⟨lookup s, lookupSize⟩
def needleLoan (s : Machine) : Region := ⟨needle s, identifierSize⟩
def countAddress (s : Machine) : Address := lookup s + BitVec.ofNat 64 countOffset
def count (p : Placement) (s : Machine) : Nat := (mappedBytes (view p s) (countAddress s) 8).toNat
def request (p : Placement) (s : Machine) (i : Nat) : BitVec 8 :=
  (view p s).byteAt (needle s + BitVec.ofNat 64 i)
def slotData (p : Placement) (s : Machine) (i j : Nat) : BitVec 8 :=
  (view p s).byteAt (slotAddress (lookup s) i + BitVec.ofNat 64 j)

def InputData (s : Machine) (addr : Address) : Prop :=
  (tableLoan s).Contains addr ∨ (needleLoan s).Contains addr

/-- The Linux loader and caller keep code and both input IDs mapped, and
lend an exclusive normal stack frame. The physical frame does not alias
any bytes of the caller, callee, lookup or query IDs, or active translation metadata. -/
structure Boundary (placement : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable placement initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
    (∃ enabled, (currentlyEnabled .Ext_Zmmul).run s = .ok enabled s)
  fetchRam : ∀ s, Stable placement initial s → ∀ addr width, (width = 2 ∨ width = 4) →
    (Span (callerCode base) addr width ∨ Span (calleeCode base) addr width) →
    ReadAt (view placement s) s addr (placement.physical addr) width (.InstructionFetch ())
  idsRam : ∀ s, Stable placement initial s → ∀ addr, InputData initial addr →
    ReadAt (view placement s) s addr (placement.physical addr) 1 (.Load .Data)
  countRam : ∀ s, Stable placement initial s →
    ReadAt (view placement s) s (countAddress initial) (placement.physical (countAddress initial)) 8 (.Load .Data)
  stackReadRam : ∀ s, Stable placement initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → ReadAt (view placement s) s addr (placement.physical addr) 8 (.Load .Data)
  stackWriteRam : ∀ s, Stable placement initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite s addr (placement.physical addr)
  readAddress : ∀ s, Stable placement initial s → ∀ addr,
    InputData initial addr ∨ (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  dataProfile : ∀ s, Stable placement initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  execGrant : ∀ addr, InputCode base addr → placement.executable addr
  readGrant : ∀ addr, InputData initial addr ∨ (stack initial).Contains addr → placement.readable addr
  writeGrant : ∀ addr, (stack initial).Contains addr → placement.writable addr
  normal : ∀ addr, (stack initial).Contains addr → placement.ordinary (placement.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    placement.physical (addr + BitVec.ofNat 64 i) = placement.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, InputCode base a ∨ InputData initial a →
    (stack initial).Contains b → placement.physical a ≠ placement.physical b
  distinct : ∀ a b, (stack initial).Contains a → (stack initial).Contains b →
    placement.physical a = placement.physical b → a = b

def Loaded (placement : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i < image.length, (view placement s).byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

structure Entry (placement : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  calleeValid : (calleeCode base).Valid
  calleeBelow : 10048 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view placement s) (target base)
  codeApart : (calleeCode base).Disjoint (callerCode base)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  stackApart : ∀ addr, (stack s).Contains addr → ¬ InputCode base addr ∧ ¬ InputData s addr
  leftReg : s.regs.get? .x10 = some (lookup s)
  rightReg : s.regs.get? .x11 = some (needle s)
  tableValid : (tableLoan s).Valid
  needleValid : (needleLoan s).Valid
  countAligned : (countAddress s).toNat % 8 = 0
  countLimit : count placement s ≤ capacity
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  linkApart : ¬ InputCode base (link s) ∧ ∀ i < 4, ¬ (stack s).Contains (link s + BitVec.ofNat 64 i)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  platform : Boundary placement s base

end Discv5.CandidateFind.RISCV64
