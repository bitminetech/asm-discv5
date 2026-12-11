import Models.Discv5PrefixEqualImage
import Models.Discv5IPFitsRISCV64
import Proofs.Discv5BucketRISCV64Boundary
import Reference.Discv5IPFits

noncomputable section

namespace Discv5.IPFits.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

def slots : Nat := 442
def stride : Nat := 448

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def returnPC (s : Machine) : Address := (s.regs.get? .x1).getD 0
def context (s : Machine) : Address := (s.regs.get? .x10).getD 0 + 8#64
def stateBase (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (context s) 8
def candidateBase (s : Machine) : Address := (s.regs.get? .x11).getD 0
def tableBase (p : Placement) (s : Machine) : Address := stateBase p s + 0x830#64
def slotBase (p : Placement) (s : Machine) (i : Nat) : Address := tableBase p s + BitVec.ofNat 64 (i * stride)

def endpoint (m : LinuxMapping) (addr : Address) : Endpoint :=
  ⟨Discv5.IPLAN.RISCV64.family m addr, Discv5.IPLAN.RISCV64.address m addr⟩

def candidate (p : Placement) (s : Machine) : Endpoint := endpoint (view p s) (candidateBase s)

def policy (p : Placement) (s : Machine) : Policy :=
  let m := view p s
  let a := stateBase p s
  ⟨mappedBytes m (a + 0x810#64) 8, mappedBytes m (a + 0x808#64) 8,
    mappedBytes m (a + 0x818#64) 8, mappedBytes m (a + 0x820#64) 8,
    mappedBytes m (a + 0x828#64) 8 != 0⟩

def slot (p : Placement) (s : Machine) (i : Nat) : Slot :=
  let m := view p s
  let a := slotBase p s i
  ⟨a, m.byteAt (a + 0x68#64) != 0, m.byteAt (a + 0x69#64), endpoint m (a + 0x48#64)⟩

def result (p : Placement) (s : Machine) : Word :=
  reference (policy p s) (candidate p s) ((s.regs.get? .x12).getD 0) ((s.regs.get? .x13).getD 0)
    (List.ofFn (fun i : Fin slots => slot p s i.val))


end Discv5.IPFits.RISCV64

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

def callerCode (base : Address) : Region := ⟨base, 320⟩
def lanTarget (base : Address) : Address := base - 240#64
def prefixTarget (base : Address) : Address := base - 64#64
def lanCode (base : Address) : Region := ⟨lanTarget base, 172⟩
def prefixCode (base : Address) : Region := ⟨prefixTarget base, 60⟩

def contextLoan (s : Machine) : Region := ⟨context s, 8⟩
def candidateLoan (s : Machine) : Region := ⟨candidateBase s + 8#64, 24⟩
def policyLoan (p : Placement) (s : Machine) : Region := ⟨stateBase p s + 0x808#64, 40⟩
def tableLoan (p : Placement) (s : Machine) : Region := ⟨tableBase p s, slots * stride⟩

def InputCode (base addr : Address) : Prop :=
  (callerCode base).Contains addr ∨ (lanCode base).Contains addr ∨ (prefixCode base).Contains addr

def InputData (p : Placement) (s : Machine) (addr : Address) : Prop :=
  (contextLoan s).Contains addr ∨ (candidateLoan s).Contains addr ∨
    (policyLoan p s).Contains addr ∨ (tableLoan p s).Contains addr

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x8 | .x9 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 |
    .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  nondeterminism : t.choiceState = s.choiceState

def Stable (p : Placement) (initial current : Machine) : Prop :=
  Kept initial current ∧ RAMFrame p.ordinary initial current

structure Boundary (p : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable p initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRam : ∀ s, Stable p initial s → ∀ addr width, (width = 2 ∨ width = 4) →
    (Span (callerCode base) addr width ∨ Span (lanCode base) addr width ∨ Span (prefixCode base) addr width) →
    ReadAt (view p s) s addr (p.physical addr) width (.InstructionFetch ())
  inputRam : ∀ s, Stable p initial s → ∀ addr width, (width = 1 ∨ width = 8) →
    addr.toNat % width = 0 → (∀ i < width, InputData p initial (addr + BitVec.ofNat 64 i)) →
    ReadAt (view p s) s addr (p.physical addr) width (.Load .Data)
  stackReadRam : ∀ s, Stable p initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → ReadAt (view p s) s addr (p.physical addr) 8 (.Load .Data)
  stackWriteRam : ∀ s, Stable p initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite s addr (p.physical addr)
  readAddress : ∀ s, Stable p initial s → ∀ addr,
    InputData p initial addr ∨ (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  dataProfile : ∀ s, Stable p initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  execGrant : ∀ addr, InputCode base addr → p.executable addr
  readGrant : ∀ addr, InputData p initial addr ∨ (stack initial).Contains addr → p.readable addr
  writeGrant : ∀ addr, (stack initial).Contains addr → p.writable addr
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, InputCode base a ∨ InputData p initial a →
    (stack initial).Contains b → p.physical a ≠ p.physical b
  distinct : ∀ a b, (stack initial).Contains a → (stack initial).Contains b →
    p.physical a = p.physical b → a = b

def Loaded (p : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i < Image.riscv64.length, (view p s).byteAt (base + BitVec.ofNat 64 i) = Image.riscv64[i]!.toBitVec

/-- The loader supplies the three linked symbols and the caller lends stable
input regions and a disjoint private spill frame in ordinary Linux RAM. -/
structure Entry (p : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  lanValid : (lanCode base).Valid
  prefixValid : (prefixCode base).Valid
  codeBelow : 240 ≤ base.toNat
  callerLoaded : Loaded p s base
  lanLoaded : ∀ i < Discv5.IPLAN.Image.riscv64.length,
    (view p s).byteAt (lanTarget base + BitVec.ofNat 64 i) = Discv5.IPLAN.Image.riscv64[i]!.toBitVec
  prefixLoaded : ∀ i < Discv5.Model.PrefixEqual.Image.riscv64Bytes.length,
    (view p s).byteAt (prefixTarget base + BitVec.ofNat 64 i) = Discv5.Model.PrefixEqual.Image.riscv64Bytes[i]!.toBitVec
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  contextReg : s.regs.get? .x10 = some ((s.regs.get? .x10).getD 0)
  candidateReg : s.regs.get? .x11 = some (candidateBase s)
  bucketReg : s.regs.get? .x12 = some ((s.regs.get? .x12).getD 0)
  excludeReg : s.regs.get? .x13 = some ((s.regs.get? .x13).getD 0)
  contextAligned : ((s.regs.get? .x10).getD 0).toNat % 8 = 0
  candidateAligned : (candidateBase s).toNat % 8 = 0
  stateAligned : (stateBase p s).toNat % 8 = 0
  contextValid : ((s.regs.get? .x10).getD 0).toNat + 16 ≤ 2^64
  candidateValid : (candidateBase s).toNat + 32 ≤ 2^64
  tableValid : (stateBase p s).toNat + 0x830 + slots * stride ≤ 2^64
  candidateFamily : (candidate p s).family = 4 ∨ (candidate p s).family = 6
  prefixFits : (policy p s).prefix (candidate p s) ≤ 128
  linkReg : s.regs.get? .x1 = some (returnPC s)
  linkAligned : Sail.BitVec.access (returnPC s) 0 = 0#1
  linkExecutable : p.executable (returnPC s)
  linkApart : ¬ InputCode base (returnPC s) ∧ ∀ i < 4, ¬ (stack s).Contains (returnPC s + BitVec.ofNat 64 i)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  platform : Boundary p s base

end Discv5.IPFits.RISCV64
