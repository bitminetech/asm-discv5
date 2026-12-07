import Models.Discv5ActionRISCV64
import Requirements.Discv5ZeroRISCV64
import Proofs.Discv5BucketRISCV64Prologue

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr OrdinaryWordWrite)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite)

def calleeCode (base : Address) : Region := Discv5.Zero.RISCV64.code (target base)

def zeroPlacement (p : Placement) : Discv5.StoreBE.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.ordinary⟩

def argScratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def argKind (s : Machine) : Address := (s.regs.get? .x11).getD 0
def argSize (s : Machine) : Address := (s.regs.get? .x12).getD 0

def scratchField (s : Machine) : Address := argScratch s + 16#64

def readWord (p : Placement) (s : Machine) (a : Address) : Address := mappedBytes (view p s) a 8

def buffer (p : Placement) (s : Machine) : Address := readWord p s (scratchField s)
def capacity (p : Placement) (s : Machine) : Nat := (readWord p s (buffer p s)).toNat
def countField (p : Placement) (s : Machine) : Address := buffer p s + 16#64
def used (p : Placement) (s : Machine) : Nat := (readWord p s (countField p s)).toNat
def size (s : Machine) : Nat := (argSize s).toNat
def available (p : Placement) (s : Machine) : Nat := capacity p s - bufferHeader - used p s
def output (p : Placement) (s : Machine) : Address := buffer p s + BitVec.ofNat 64 (bufferHeader + used p s)

def scratchLoan (s : Machine) : Region := ⟨scratchField s, 8⟩
def bufferLoan (p : Placement) (s : Machine) : Region := ⟨buffer p s, capacity p s⟩
def outputRegion (p : Placement) (s : Machine) : Region := ⟨output p s, size s⟩

def TextLoan (base : Address) (a : Address) : Prop :=
  (callerCode base).Contains a ∨ (calleeCode base).Contains a

def CanWrite (p : Placement) (s : Machine) (a : Address) : Prop :=
  (stack s).Contains a ∨ (bufferLoan p s).Contains a

def CanRead (p : Placement) (s : Machine) (a : Address) : Prop :=
  (scratchLoan s).Contains a ∨ CanWrite p s a

def volatile (r : Register) : Bool :=
  match r with
  | .x11 => true
  | other => Discv5.Bucket.RISCV64.volatile other

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

structure Boundary (p : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧ (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetch : ∀ s, Stable p initial s → ∀ a n, (n = 2 ∨ n = 4) →
    (Span (callerCode base) a n ∨ Span (calleeCode base) a n) →
    ReadAt (view p s) s a (p.physical a) n (.InstructionFetch ())
  readWord : ∀ s, Stable p initial s → ∀ a, (∀ j < 8, CanRead p initial (a + BitVec.ofNat 64 j)) →
    a.toNat % 8 = 0 → ReadAt (view p s) s a (p.physical a) 8 (.Load .Data)
  writeWord : ∀ s, Stable p initial s → ∀ a, (∀ j < 8, CanWrite p initial (a + BitVec.ofNat 64 j)) →
    a.toNat % 8 = 0 → OrdinaryWordWrite s a (p.physical a)
  writeByte : ∀ s, Stable p initial s → ∀ a, (bufferLoan p initial).Contains a →
    OrdinaryByteWrite s a (p.physical a)
  readAddress : ∀ s, Stable p initial s → ∀ a, CanRead p initial a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, Stable p initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  execGrant : ∀ a, TextLoan base a → p.executable a
  readGrant : ∀ a, CanRead p initial a → p.readable a
  writeGrant : ∀ a, CanWrite p initial a → p.writable a
  normal : ∀ a, CanWrite p initial a → p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ j < 8, CanWrite p initial (a + BitVec.ofNat 64 j)) → a.toNat % 8 = 0 → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  readBlind : ∀ a b, TextLoan base a ∨ (scratchLoan initial).Contains a →
    CanWrite p initial b → p.physical a ≠ p.physical b
  writeDistinct : ∀ a b, CanWrite p initial a → CanWrite p initial b →
    p.physical a = p.physical b → a = b

def Loaded (p : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i < image.length, (view p s).byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

structure Entry (p : Placement) (actual : Nat) (s : Machine) (base : Address) : Prop where
  platform : Boundary p s base
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  childValid : (calleeCode base).Valid
  childBelow : 5536 ≤ base.toNat
  codeApart : (calleeCode base).Disjoint (callerCode base)
  callerLoaded : Loaded p s base
  childLoaded : Discv5.Zero.RISCV64.CodeLoaded (zeroPlacement p) s (target base)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  stackApart : ∀ a, (stack s).Contains a → ¬ TextLoan base a ∧
    ¬ (scratchLoan s).Contains a ∧ ¬ (bufferLoan p s).Contains a
  bufferApart : ∀ a, (bufferLoan p s).Contains a → ¬ TextLoan base a ∧ ¬ (scratchLoan s).Contains a
  scratchReg : s.regs.get? .x10 = some (argScratch s)
  kindReg : s.regs.get? .x11 = some (argKind s)
  sizeReg : s.regs.get? .x12 = some (argSize s)
  contextValid : (argScratch s).toNat + 24 ≤ 2^64
  scratchAligned : (argScratch s).toNat % 8 = 0
  bufferValid : (Region.mk (buffer p s) actual).Valid
  bufferAligned : (buffer p s).toNat % 8 = 0
  capacityHeader : capacity p s = actual
  usedFits : bufferHeader + used p s ≤ actual
  usedAligned : used p s % 8 = 0
  requestHeader : actionHeader ≤ size s
  requestAligned : size s % 8 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬ TextLoan base (link s) ∧ ¬ CanWrite p s (link s)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value

end Discv5.Action.RISCV64
