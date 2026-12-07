import Models.Discv5ChallengeFindRISCV64
import Proofs.Discv5BucketRISCV64Boundary

noncomputable section

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)

open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x13 | .x17 |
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

def slotAddress (base : Address) (index : Nat) : Address :=
  base + BitVec.ofNat 64 (index * slotSize)

def clockAddress (s : Machine) : Address := scratch s + 24#64
def clockLoan (s : Machine) : Region := ⟨clockAddress s, 8⟩
def clock (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (clockAddress s) 8
def context (s : Machine) : Address := scratch s + 8#64
def contextLoan (s : Machine) : Region := ⟨context s, 8⟩
def statePointer (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (context s) 8
def table (p : Placement) (s : Machine) : Address := statePointer p s + BitVec.ofNat 64 challengesOffset
def tableLoan (p : Placement) (s : Machine) : Region := ⟨table p s, slotCount * slotSize⟩
def sentAddress (p : Placement) (s : Machine) (i : Nat) : Address :=
  slotAddress (table p s) i + 64#64
def sentLoan (p : Placement) (s : Machine) (i : Nat) : Region := ⟨sentAddress p s i, 8⟩
def Written (p : Placement) (s : Machine) (a : Address) : Prop :=
  (stack s).Contains a ∨ ∃ i < slotCount, (sentLoan p s i).Contains a
def needleLoan (s : Machine) : Region := ⟨needle s, 32⟩

def endpointLoan (s : Machine) : Region := ⟨endpoint s, 32⟩

def request (p : Placement) (s : Machine) (i : Nat) : BitVec 8 :=
  (view p s).byteAt (needle s + BitVec.ofNat 64 i)

def endpointBytes (p : Placement) (s : Machine) (j : Nat) : BitVec 8 :=
  (view p s).byteAt (endpoint s + BitVec.ofNat 64 j)

def inputBytes (p : Placement) (s : Machine) (ep : Bool) : Nat → BitVec 8 :=
  if ep then endpointBytes p s else request p s

def slotData (p : Placement) (s : Machine) (i : Nat) : Slot :=
  let slot := slotAddress (table p s) i
  ⟨mappedBytes (view p s) (slot + 64#64) 8,
    (fun j => (view p s).byteAt (slot + 0#64 + BitVec.ofNat 64 j)),
    fun j => (view p s).byteAt (slot + 32#64 + BitVec.ofNat 64 j)⟩

def DataBytes (p : Placement) (s : Machine) (addr : Address) : Prop :=
  (tableLoan p s).Contains addr ∨ (needleLoan s).Contains addr ∨ (endpointLoan s).Contains addr

def InputData (p : Placement) (s : Machine) (addr : Address) : Prop :=
  ((contextLoan s).Contains addr ∨ (clockLoan s).Contains addr) ∨ DataBytes p s addr

/-- The caller lends the context word, challenge table, identifier and endpoint through return.
The exclusive stack frame is backed by ordinary RAM at distinct physical
bytes and does not alias any live code, inputs or translation metadata.
The exclusive sent words are ordinary RAM, are physically disjoint from
every other virtual byte in the live footprint, and can be cleared atomically
by the modeled native 64-bit store. -/
structure Boundary (placement : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable placement initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRam : ∀ s, Stable placement initial s → ∀ addr width, (width = 2 ∨ width = 4) →
    (Span (callerCode base) addr width ∨ Span (calleeCode base) addr width) →
    ReadAt (view placement s) s addr (placement.physical addr) width (.InstructionFetch ())
  bytesRam : ∀ s, Stable placement initial s → ∀ addr, DataBytes placement initial addr →
    ReadAt (view placement s) s addr (placement.physical addr) 1 (.Load .Data)
  markerRam : ∀ s, Stable placement initial s → ∀ addr, Span (tableLoan placement initial) addr 8 →
    addr.toNat % 8 = 0 → ReadAt (view placement s) s addr (placement.physical addr) 8 (.Load .Data)
  contextRam : ∀ s, Stable placement initial s →
    ReadAt (view placement s) s (context initial) (placement.physical (context initial)) 8 (.Load .Data)
  clockRam : ∀ s, Stable placement initial s →
    ReadAt (view placement s) s (clockAddress initial) (placement.physical (clockAddress initial)) 8 (.Load .Data)
  sentWriteRam : ∀ s, Stable placement initial s → ∀ i < slotCount,
    OrdinaryWordWrite s (sentAddress placement initial i) (placement.physical (sentAddress placement initial i))
  sentGrant : ∀ i < slotCount, ∀ addr, (sentLoan placement initial i).Contains addr →
    placement.writable addr ∧ placement.ordinary (placement.physical addr)
  sentContiguous : ∀ i < slotCount, ∀ j < 8,
    placement.physical (sentAddress placement initial i + BitVec.ofNat 64 j) =
      placement.physical (sentAddress placement initial i) + BitVec.ofNat 64 j
  sentDataApart : ∀ addr b, (InputCode base addr ∨ InputData placement initial addr ∨
    (stack initial).Contains addr) → ∀ i < slotCount, (sentLoan placement initial i).Contains b →
    addr ≠ b → placement.physical addr ≠ placement.physical b
  sentCodeApart : ∀ i < slotCount, ∀ addr, (sentLoan placement initial i).Contains addr → ¬InputCode base addr
  sentQueryApart : ∀ i < slotCount, ∀ addr, (sentLoan placement initial i).Contains addr →
    ¬(needleLoan initial).Contains addr ∧ ¬(endpointLoan initial).Contains addr ∧
    ¬(clockLoan initial).Contains addr ∧ ¬(contextLoan initial).Contains addr
  stackReadRam : ∀ s, Stable placement initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → ReadAt (view placement s) s addr (placement.physical addr) 8 (.Load .Data)
  stackWriteRam : ∀ s, Stable placement initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite s addr (placement.physical addr)
  readAddress : ∀ s, Stable placement initial s → ∀ addr,
    InputData placement initial addr ∨ (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  dataProfile : ∀ s, Stable placement initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  execGrant : ∀ addr, InputCode base addr → placement.executable addr
  readGrant : ∀ addr, InputData placement initial addr ∨ (stack initial).Contains addr → placement.readable addr
  writeGrant : ∀ addr, (stack initial).Contains addr → placement.writable addr
  normal : ∀ addr, (stack initial).Contains addr → placement.ordinary (placement.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    placement.physical (addr + BitVec.ofNat 64 i) = placement.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, InputCode base a ∨ InputData placement initial a →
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
  calleeBelow : 6240 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view placement s) (target base)
  codeApart : (calleeCode base).Disjoint (callerCode base)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  stackApart : ∀ addr, (stack s).Contains addr → ¬ InputCode base addr ∧ ¬ InputData placement s addr
  contextReg : s.regs.get? .x10 = some (scratch s)
  rightReg : s.regs.get? .x11 = some (needle s)
  endpointReg : s.regs.get? .x12 = some (endpoint s)
  fallbackReg : s.regs.get? .x13 = some (any s)
  clockAligned : (clockAddress s).toNat % 8 = 0
  contextValid : (scratch s).toNat + 32 ≤ 2^64
  tableValid : (statePointer placement s).toNat + challengesOffset + slotCount * slotSize ≤ 2^64
  needleValid : (needleLoan s).Valid
  endpointValid : (endpointLoan s).Valid
  tableNonzero : table placement s ≠ 0#64
  tableAligned : (table placement s).toNat % 8 = 0
  contextAligned : (context s).toNat % 8 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  linkApart : ¬ InputCode base (link s) ∧ ∀ i < 4, ¬ (stack s).Contains (link s + BitVec.ofNat 64 i)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  platform : Boundary placement s base

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, .Regidx 2, _) | .LOAD (imm, .Regidx 2, _, _, _) =>
    stackPointer s + imm.signExtend 64
  | .LOAD (imm, .Regidx 26, _, _, _) => (s.regs.get? .x26).getD 0 + imm.signExtend 64
  | .STORE (imm, _, .Regidx 20, _) | .LOAD (imm, .Regidx 20, _, _, _) =>
    (s.regs.get? .x20).getD 0 + imm.signExtend 64
  | .LOAD (imm, .Regidx 22, _, _, _) => (s.regs.get? .x22).getD 0 + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

def childAccess (x : Discv5.Model.ByteEqual.RISCV64.Observation) : Access :=
  ⟨x.pc, x.fetches, x.data.map (fun address => (address, 1)), none⟩

inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | caller {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u
  | callee {s t u : Machine} {tail : List Access} (site : Discv5.LoadBE.RISCV64.Site)
      (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
      (pc : s.regs.get? .PC = some (target base + BitVec.ofNat 64 site.offset))
      (inside : target base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s =
        .ok (Discv5.Model.ByteEqual.RISCV64.fetchResult site.encoding) s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr).run s =
        .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (childAccess (Discv5.Model.ByteEqual.RISCV64.observe (target base) site s) :: tail) u

end Discv5.ChallengeFind.RISCV64
