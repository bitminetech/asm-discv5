import Models.Discv5CandidateInsertRISCV64
import Models.Discv5CloserRISCV64Replay
import Models.Discv5CopyRISCV64Replay
import Proofs.Discv5BucketRISCV64Boundary

noncomputable section

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite)


def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def lookup (s : Machine) : Address := (s.regs.get? .x11).getD 0
def node (s : Machine) : Address := (s.regs.get? .x12).getD 0
def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0

def context (s : Machine) : Address := scratch s + 8#64
def countAddress (s : Machine) : Address := lookup s + 48#64
def slot (s : Machine) (index : Nat) : Address := Discv5.Reference.CandidateFind.slotAddress (lookup s) index
def localId (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (context s) 8 + 72#64

def count (p : Placement) (initial current : Machine) : Nat :=
  (mappedBytes (view p current) (countAddress initial) 8).toNat

def identifier (mapping : LinuxMapping) (atAddress : Address) : Discv5.LogDistance.NodeId :=
  Discv5.Reference.Closer.pack (fun i => mapping.byteAt (atAddress + BitVec.ofNat 64 i)) 0 32

def readNode (mapping : LinuxMapping) (atAddress : Address) : Node :=
  ⟨identifier mapping atAddress, (List.range 72).map fun i =>
    mapping.byteAt (atAddress + 32#64 + BitVec.ofNat 64 i)⟩

def readSlot (p : Placement) (initial current : Machine) (i : Nat) : Candidate :=
  ⟨readNode (view p current) (slot initial i), mappedBytes (view p current) (slot initial i + 104#64) 8⟩

def active (p : Placement) (initial current : Machine) : List Candidate :=
  (List.range (count p initial current)).map (readSlot p initial current)

def result (p : Placement) (s : Machine) : Bool × List Candidate :=
  reference (identifier (view p s) (localId p s)) (identifier (view p s) (lookup s))
    (readNode (view p s) (node s)) (active p s s)

def code (base : Address) : Region := ⟨base, executableExtent⟩

def childPC (base : Address) (callee : Callee) : Address := base + callee.targetDelta

def childImage : Callee → List UInt8
  | .equal => Discv5.Model.ByteEqual.Image.riscv64Bytes
  | .find => Discv5.CandidateFind.Image.riscv64Bytes
  | .closer => Discv5.Model.Closer.Image.riscv64Bytes
  | .copy => Discv5.Copy.Image.riscv64

def childCode (base : Address) (callee : Callee) : Region :=
  ⟨childPC base callee, match callee with
    | .equal => 36 | .find => 112 | .closer => 60 | .copy => 20⟩

def text (base : Address) : List Region :=
  code base :: [.equal, .find, .closer, .copy].map (childCode base)

def InputCode (base : Address) (a : Address) : Prop := ∃ r ∈ text base, r.Contains a

def contextLoan (s : Machine) : Region := ⟨context s, 8⟩
def localLoan (p : Placement) (s : Machine) : Region := ⟨localId p s, 32⟩
def nodeLoan (s : Machine) : Region := ⟨node s, 104⟩
def lookupLoan (s : Machine) : Region := ⟨lookup s, Discv5.Reference.CandidateFind.lookupSize⟩
def tableLoan (s : Machine) : Region := ⟨countAddress s, Discv5.Reference.CandidateFind.lookupSize - 48⟩
def callerStack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def childStack (s : Machine) : Region := ⟨stackPointer s - 224#64, 112⟩

def Writable (s : Machine) (a : Address) : Prop :=
  (callerStack s).Contains a ∨ (childStack s).Contains a ∨ (tableLoan s).Contains a

def Readable (p : Placement) (s : Machine) (a : Address) : Prop :=
  (contextLoan s).Contains a ∨ (localLoan p s).Contains a ∨ (nodeLoan s).Contains a ∨
    (lookupLoan s).Contains a ∨ (callerStack s).Contains a ∨ (childStack s).Contains a

def writableRegister : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 |
    .x8 | .x9 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 |
    .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, writableRegister r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (initial current : Machine) : Prop :=
  Kept initial current ∧ RAMFrame p.ordinary initial current

def ImageLoaded (p : Placement) (s : Machine) (base : Address) (bytes : List UInt8) : Prop :=
  ∀ i < bytes.length, (view p s).byteAt (base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec

/-- The grant applies throughout the call and its nested direct calls. The
caller exclusively owns both stack frames and the table. These writable
addresses have unique, non-device backing that cannot alias other read or
executable bytes. The platform retains translation metadata. -/
structure Boundary (p : Placement) (s : Machine) (base : Address) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  profile : ∀ t, Kept s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    (∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t)
  fetchRam : ∀ t, Stable p s t → ∀ a width, (width = 2 ∨ width = 4) →
    (∃ r ∈ text base, Span r a width) →
    ReadAt (view p t) t a (p.physical a) width (.InstructionFetch ())
  bytesRam : ∀ t, Stable p s t → ∀ a, Readable p s a →
    ReadAt (view p t) t a (p.physical a) 1 (.Load .Data)
  wordsRam : ∀ t, Stable p s t → ∀ a, (∀ i < 8, Readable p s (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  wordWriteRam : ∀ t, Stable p s t → ∀ a, (∀ i < 8, Writable s (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → OrdinaryWordWrite t a (p.physical a)
  byteWriteRam : ∀ t, Stable p s t → ∀ a, Writable s a → OrdinaryByteWrite t a (p.physical a)
  addressUnmasked : ∀ t, Stable p s t → ∀ a, Readable p s a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  execGrant : ∀ a, InputCode base a → p.executable a ∧ p.ordinary (p.physical a)
  readGrant : ∀ a, Readable p s a → p.readable a ∧ p.ordinary (p.physical a)
  writeGrant : ∀ a, Writable s a → p.writable a ∧ p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ j < 8, Writable s (a + BitVec.ofNat 64 j)) → a.toNat % 8 = 0 →
    ∀ i < 8, p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  backingSeparate : ∀ a b, a ≠ b → Writable s a → (Readable p s b ∨ Writable s b) →
    p.physical a ≠ p.physical b
  codeSeparate : ∀ a b, Writable s a → InputCode base b → p.physical a ≠ p.physical b

structure Entry (p : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  textValid : ∀ r ∈ text base, r.Valid
  textDisjoint : (text base).Pairwise Region.Disjoint
  alignment : base.toNat % 4 = 0
  calleeBelow : 10272 ≤ base.toNat
  loaded : ImageLoaded p s base image
  calleeLoaded : ∀ callee, ImageLoaded p s (childPC base callee) (childImage callee)
  contextReg : s.regs.get? .x10 = some (scratch s)
  lookupReg : s.regs.get? .x11 = some (lookup s)
  nodeReg : s.regs.get? .x12 = some (node s)
  contextValid : (scratch s).toNat + 16 ≤ 2^64
  localValid : (mappedBytes (view p s) (context s) 8).toNat + 104 ≤ 2^64
  nodeValid : (nodeLoan s).Valid
  lookupValid : (lookupLoan s).Valid
  lookupAligned : (lookup s).toNat % 8 = 0
  contextAligned : (context s).toNat % 8 = 0
  countLimit : count p s s ≤ capacity
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackBelow : 224 ≤ (stackPointer s).toNat
  stackAligned : (stackPointer s).toNat % 16 = 0
  stableSeparate : ∀ a, Writable s a →
    ¬(contextLoan s).Contains a ∧ ¬(localLoan p s).Contains a ∧ ¬(nodeLoan s).Contains a
  stackSeparate : ∀ a, (callerStack s).Contains a ∨ (childStack s).Contains a → ¬(lookupLoan s).Contains a
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkOutside : ¬InputCode base (link s)
  platform : Boundary p s base

end Discv5.CandidateInsert.RISCV64
