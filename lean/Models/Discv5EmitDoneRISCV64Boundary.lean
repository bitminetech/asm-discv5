import Models.Discv5EmitDoneRISCV64
import Requirements.Discv5ActionRISCV64
import Requirements.Discv5CopyRISCV64

noncomputable section

namespace Discv5.EmitDone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer OrdinaryWordWrite savedGpr)

abbrev image : List UInt8 := riscv64Image

def callerCode (base : Address) : Region := ⟨base, 92⟩

def Loaded (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

def copyPlacement (p : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.readable, p.ordinary⟩

def stack (s : Machine) : Region :=
  ⟨Discv5.Bucket.RISCV64.stackPointer s - 112#64, 112⟩

def nestedStack (s : Machine) : Region :=
  ⟨(stack s).base - 112#64, 112⟩

def targetPointer (s : Machine) : Address := (s.regs.get? .x11).getD 0
def foundValue (s : Machine) : Address := (s.regs.get? .x12).getD 0
def targetRegion (s : Machine) : Region := ⟨targetPointer s, 32⟩

def outputRegion (p : Placement) (s : Machine) : Region :=
  ⟨Discv5.Action.RISCV64.output p s, length⟩

def countRegion (p : Placement) (s : Machine) : Region :=
  ⟨Discv5.Action.RISCV64.countField p s, 8⟩

def targetContents (p : Placement) (s : Machine) (i : Nat) : BitVec 8 :=
  (view p s).byteAt (targetPointer s + BitVec.ofNat 64 i)

def expected (p : Placement) (s : Machine) : Option Record :=
  reference (Discv5.Action.RISCV64.capacity p s) (Discv5.Action.RISCV64.used p s)
    (targetContents p s) (foundValue s)

def PrivateStack (s : Machine) (a : Address) : Prop :=
  (stack s).Contains a ∨ (nestedStack s).Contains a

def outputPhysical (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ a, ((outputRegion p s).Contains a ∨ (countRegion p s).Contains a) ∧ p.physical a = phys

def privatePhysical (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ a, PrivateStack s a ∧ p.physical a = phys

def Published (p : Placement) (s : Machine) (r : Record) (t : Machine) : Prop :=
  mappedBytes (view p t) (countRegion p s).base 8 = BitVec.ofNat 64 r.reservation.usedAfter ∧
  (∀ i < targetOffset, (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = r.reservation.byte i) ∧
  (∀ i < 32, (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 targetOffset + BitVec.ofNat 64 i) =
    r.target i) ∧
  mappedBytes (view p t) ((outputRegion p s).base + BitVec.ofNat 64 foundOffset) 8 = r.found

def Result (p : Placement) (s t : Machine) : Prop :=
  match expected p s with
  | none => ∀ a, ¬ privatePhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?
  | some record => Published p s record t ∧
      ∀ a, ¬ privatePhysical p s a → ¬ outputPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?

def TextLoan (base : Address) (a : Address) : Prop :=
  (callerCode base).Contains a ∨ Discv5.Action.RISCV64.TextLoan (actionPC base) a ∨
    (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains a

def ReadOnly (s : Machine) (a : Address) : Prop :=
  (Discv5.Action.RISCV64.scratchLoan s).Contains a ∨ (targetRegion s).Contains a

def CanWrite (p : Placement) (s : Machine) (a : Address) : Prop :=
  PrivateStack s a ∨ (Discv5.Action.RISCV64.bufferLoan p s).Contains a

def CanRead (p : Placement) (s : Machine) (a : Address) : Prop := ReadOnly s a ∨ CanWrite p s a

def volatile (r : Register) : Bool :=
  Discv5.Action.RISCV64.volatile r || match r with
    | .x8 | .x9 | .x12 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
    | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

/-- Stable ordinary RAM grants for the wrapper and both child calls. Virtual
loans with disjoint roles are also separated by the physical backing. -/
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
  readNormal : ∀ a, TextLoan base a ∨ ReadOnly initial a → p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ i < 8, CanWrite p initial (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ∀ i < 8, p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  readBlind : ∀ a b, TextLoan base a ∨ ReadOnly initial a → CanWrite p initial b →
    p.physical a ≠ p.physical b
  writeDistinct : ∀ a b, CanWrite p initial a → CanWrite p initial b →
    p.physical a = p.physical b → a = b

structure Entry (p : Placement) (actual : Nat) (s : Machine) (base : Address) : Prop where
  platform : Boundary p s base
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  callerLoaded : Loaded (view p s) base
  actionValid : (Discv5.Action.RISCV64.callerCode (actionPC base)).Valid
  actionLoaded : Discv5.Action.RISCV64.Loaded p s (actionPC base)
  zeroValid : (Discv5.Action.RISCV64.calleeCode (actionPC base)).Valid
  zeroLoaded : Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) s
    (Discv5.Action.RISCV64.target (actionPC base))
  copyValid : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Valid
  copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (copyPlacement p) (copyPC base) s
  codeBelow : 9328 ≤ base.toNat
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 224 ≤ (stackPointer s).toNat
  stackApart : ∀ a, PrivateStack s a → ¬ TextLoan base a ∧ ¬ ReadOnly s a ∧
    ¬ (Discv5.Action.RISCV64.bufferLoan p s).Contains a
  bufferApart : ∀ a, (Discv5.Action.RISCV64.bufferLoan p s).Contains a →
    ¬ TextLoan base a ∧ ¬ ReadOnly s a
  scratchReg : s.regs.get? .x10 = some (Discv5.Action.RISCV64.argScratch s)
  targetReg : s.regs.get? .x11 = some (targetPointer s)
  foundReg : s.regs.get? .x12 = some (foundValue s)
  contextValid : (Discv5.Action.RISCV64.argScratch s).toNat + 24 ≤ 2^64
  scratchAligned : (Discv5.Action.RISCV64.argScratch s).toNat % 8 = 0
  targetValid : (targetRegion s).Valid
  bufferValid : (Region.mk (Discv5.Action.RISCV64.buffer p s) actual).Valid
  bufferAligned : (Discv5.Action.RISCV64.buffer p s).toNat % 8 = 0
  capacityHeader : Discv5.Action.RISCV64.capacity p s = actual
  usedFits : Discv5.Action.bufferHeader + Discv5.Action.RISCV64.used p s ≤ actual
  usedAligned : Discv5.Action.RISCV64.used p s % 8 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬ TextLoan base (link s) ∧ ¬ CanWrite p s (link s)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value

end Discv5.EmitDone.RISCV64
