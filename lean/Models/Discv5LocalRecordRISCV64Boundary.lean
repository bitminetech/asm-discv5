import Models.Discv5LocalRecordRISCV64
import Requirements.Discv5CopyRISCV64
import Models.Discv5ActionRISCV64Boundary

noncomputable section

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer OrdinaryWordWrite savedGpr)
open Discv5.Reference.ResultRecord (localLengthOffset localRecordOffset)
open EthLib.Networking.Enr

def callerCode (base : Address) : Region := ⟨base, 112⟩

def Loaded (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

def copyPlacement (p : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.readable, p.ordinary⟩

def stack (s : Machine) : Region :=
  ⟨Discv5.Bucket.RISCV64.stackPointer s - 112#64, 112⟩

def stateRoot (s : Machine) : Address := (s.regs.get? .x10).getD 0
def bufferRoot (s : Machine) : Address := (s.regs.get? .x11).getD 0
def lengthField (s : Machine) : Address := stateRoot s + localLengthOffset
def bytesField (s : Machine) : Address := stateRoot s + localRecordOffset
def lengthLoan (s : Machine) : Region := ⟨lengthField s, 8⟩
def sizeLoan (s : Machine) : Region := ⟨bufferRoot s, 8⟩
def lengthWord (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (lengthField s) 8
def sizeWord (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (bufferRoot s) 8
def originSize (p : Placement) (s : Machine) : Nat := (lengthWord p s).toNat
def bufferSize (p : Placement) (s : Machine) : Nat := (sizeWord p s).toNat
def origin (p : Placement) (s : Machine) : Region := ⟨bytesField s, originSize p s⟩
def bufferLoan (p : Placement) (s : Machine) : Region := ⟨bufferRoot s + 8#64, bufferSize p s - 8⟩
def payload (p : Placement) (s : Machine) : Region := ⟨bufferRoot s + 24#64, originSize p s⟩
def sourceBytes (p : Placement) (s : Machine) : List (BitVec 8) :=
  Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s (originSize p s) (bytesField s)

abbrev Fits (p : Placement) (s : Machine) : Prop := headerSize + originSize p s ≤ bufferSize p s

def Encodes (p : Placement) (s : Machine) (record : Enr) : Prop :=
  ∃ bytes, record.encode = .ok bytes ∧ sourceBytes p s = bytes.data.toList.map UInt8.toBitVec

theorem source_eq_ethlib {p : Placement} {s : Machine} {record : Enr} (encoded : Encodes p s record) :
    copyRecord (bufferSize p s) (sourceBytes p s) = ethlibRecord (bufferSize p s) record := by
  obtain ⟨bytes, wire, source⟩ := encoded
  rw [source]
  exact copy_eq_ethlib (bufferSize p s) record bytes wire

def TextLoan (base : Address) (a : Address) : Prop :=
  (callerCode base).Contains a ∨ (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains a

def ReadOnly (p : Placement) (s : Machine) (a : Address) : Prop :=
  (lengthLoan s).Contains a ∨ (sizeLoan s).Contains a ∨ (origin p s).Contains a

def CanWrite (p : Placement) (s : Machine) (a : Address) : Prop :=
  (stack s).Contains a ∨ (bufferLoan p s).Contains a

def CanRead (p : Placement) (s : Machine) (a : Address) : Prop := ReadOnly p s a ∨ CanWrite p s a

def volatile (r : Register) : Bool :=
  Discv5.Action.RISCV64.volatile r || match r with
    | .x6 | .x8 | .x9 | .x12 | .x17 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
    | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

/-- The wrapper and linked copy use a fixed ordinary RAM mapping.
The readable inputs and code have backing disjoint from writable caller loans. -/
structure Boundary (p : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetch : ∀ s, Stable p initial s → ∀ a n, (n = 2 ∨ n = 4) →
    (∀ i < n, TextLoan base (a + BitVec.ofNat 64 i)) →
    ReadAt (view p s) s a (p.physical a) n (.InstructionFetch ())
  readWord : ∀ s, Stable p initial s → ∀ a, (∀ i < 8, CanRead p initial (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ReadAt (view p s) s a (p.physical a) 8 (.Load .Data)
  readByte : ∀ s, Stable p initial s → ∀ a, CanRead p initial a →
    ReadAt (view p s) s a (p.physical a) 1 (.Load .Data)
  writeWord : ∀ s, Stable p initial s → ∀ a, (∀ i < 8, CanWrite p initial (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → OrdinaryWordWrite s a (p.physical a)
  writeByte : ∀ s, Stable p initial s → ∀ a, CanWrite p initial a →
    Discv5.StoreBE.RISCV64.OrdinaryByteWrite s a (p.physical a)
  readAddress : ∀ s, Stable p initial s → ∀ a, CanRead p initial a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, Stable p initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  executable : ∀ a, TextLoan base a → p.executable a
  readable : ∀ a, CanRead p initial a → p.readable a
  writable : ∀ a, CanWrite p initial a → p.writable a
  normal : ∀ a, CanWrite p initial a → p.ordinary (p.physical a)
  readNormal : ∀ a, TextLoan base a ∨ ReadOnly p initial a → p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ i < 8, CanWrite p initial (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ∀ i < 8, p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  readBlind : ∀ a b, TextLoan base a ∨ ReadOnly p initial a → CanWrite p initial b →
    p.physical a ≠ p.physical b
  writeDistinct : ∀ a b, CanWrite p initial a → CanWrite p initial b →
    p.physical a = p.physical b → a = b

structure Entry (p : Placement) (s : Machine) (base : Address) : Prop where
  platform : Boundary p s base
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  callerLoaded : Loaded (view p s) base
  copyValid : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Valid
  copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (copyPlacement p) (copyPC base) s
  codeBelow : 2352 ≤ base.toNat
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  stackApart : ∀ a, (stack s).Contains a →
    ¬ TextLoan base a ∧ ¬ ReadOnly p s a ∧ ¬ (bufferLoan p s).Contains a
  bufferApart : ∀ a, (bufferLoan p s).Contains a → ¬ TextLoan base a ∧ ¬ ReadOnly p s a
  stateReg : s.regs.get? .x10 = some (stateRoot s)
  bufferReg : s.regs.get? .x11 = some (bufferRoot s)
  lengthAligned : (lengthField s).toNat % 8 = 0
  bufferAligned : (bufferRoot s).toNat % 8 = 0
  lengthValid : (lengthLoan s).Valid
  sizeValid : (sizeLoan s).Valid
  originValid : (origin p s).Valid
  countFits : originSize p s ≤ recordCapacity
  bufferValid : (bufferRoot s).toNat + bufferSize p s ≤ 2^64
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬ TextLoan base (link s) ∧ ¬ CanWrite p s (link s)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value

end Discv5.LocalRecord.RISCV64
