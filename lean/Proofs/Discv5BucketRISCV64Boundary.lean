import Proofs.Discv5BucketRISCV64
import Proofs.Discv5BucketRISCV64RAM

noncomputable section

namespace Discv5.Bucket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)

structure Placement where
  physical : Address → Address
  executable : Address → Prop
  readable : Address → Prop
  writable : Address → Prop
  ordinary : Address → Prop

def view (layout : Placement) (s : Machine) : LinuxMapping :=
  ⟨fun addr => (s.mem.get? (layout.physical addr).toNat).getD 0, layout.executable, layout.readable⟩

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 |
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

def InputData (s : Machine) (addr : Address) : Prop :=
  (localId s).Contains addr ∨ (candidateId s).Contains addr

/-- The Linux loader and caller keep code and both input IDs mapped, and
lend an exclusive normal stack frame. The physical frame does not alias
any bytes of the caller, callee, input IDs or active translation metadata. -/
structure Boundary (placement : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable placement initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRam : ∀ s, Stable placement initial s → ∀ addr width, (width = 2 ∨ width = 4) →
    (Span (callerCode base) addr width ∨ Span (calleeCode base) addr width) →
    ReadAt (view placement s) s addr (placement.physical addr) width (.InstructionFetch ())
  idsRam : ∀ s, Stable placement initial s → ∀ addr, InputData initial addr →
    ReadAt (view placement s) s addr (placement.physical addr) 1 (.Load .Data)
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

def savedGpr (s : Machine) : Nat → Option Address
  | 0 => s.regs.get? .x1
  | 1 => s.regs.get? .x8
  | 2 => s.regs.get? .x9
  | 3 => s.regs.get? .x18
  | 4 => s.regs.get? .x19
  | 5 => s.regs.get? .x20
  | 6 => s.regs.get? .x21
  | 7 => s.regs.get? .x22
  | 8 => s.regs.get? .x23
  | 9 => s.regs.get? .x24
  | 10 => s.regs.get? .x25
  | 11 => s.regs.get? .x26
  | 12 => s.regs.get? .x27
  | _ => none

structure Entry (placement : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  calleeValid : (calleeCode base).Valid
  calleeBelow : 6688 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : Discv5.LogDistance.RISCV64.LoadedImage (view placement s) (target base)
  codeApart : (calleeCode base).Disjoint (callerCode base)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  stackApart : ∀ addr, (stack s).Contains addr → ¬ InputCode base addr ∧ ¬ InputData s addr
  leftReg : s.regs.get? .x10 = some (pointer s)
  rightReg : s.regs.get? .x11 = some (rightPointer s)
  stateExtent : (pointer s).toNat + 104 ≤ 2^64
  leftValid : (localId s).Valid
  rightValid : (candidateId s).Valid
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  linkApart : ¬ InputCode base (link s) ∧ ∀ i < 4, ¬ (stack s).Contains (link s + BitVec.ofNat 64 i)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  platform : Boundary placement s base

end Discv5.Bucket.RISCV64
