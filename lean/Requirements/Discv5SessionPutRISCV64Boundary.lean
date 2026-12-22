import Models.Discv5SessionPutRISCV64Replay
import Reference.Discv5SessionPut

noncomputable section

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite)

abbrev scratch := Discv5.SessionFind.RISCV64.scratch
abbrev stackPointer := Discv5.SessionFind.RISCV64.stackPointer
abbrev needle := Discv5.SessionFind.RISCV64.needle
abbrev endpoint := Discv5.SessionFind.RISCV64.endpoint
abbrev table := Discv5.SessionFind.RISCV64.table
abbrev tableLoan := Discv5.SessionFind.RISCV64.tableLoan
abbrev contextLoan := Discv5.SessionFind.RISCV64.contextLoan
abbrev needleLoan := Discv5.SessionFind.RISCV64.needleLoan
abbrev endpointLoan := Discv5.SessionFind.RISCV64.endpointLoan

def readKey (s : Machine) : Address := (s.regs.get? .x14).getD 0
def writeKey (s : Machine) : Address := (s.regs.get? .x13).getD 0
def clock (s : Machine) : Address := scratch s + 24#64
def clockLoan (s : Machine) : Region := ⟨clock s, 8⟩
def writeKeyLoan (s : Machine) : Region := ⟨writeKey s, 16⟩
def readKeyLoan (s : Machine) : Region := ⟨readKey s, 16⟩

/-- The local and lookup frames are both allocated while the lookup scans. -/
def stack (s : Machine) : Region := ⟨stackPointer s - 224#64, 224⟩
def localStack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩

def findCode (base : Address) : Region :=
  Discv5.SessionFind.RISCV64.callerCode (findTarget base)

def equalCode (base : Address) : Region :=
  Discv5.SessionFind.RISCV64.calleeCode (findTarget base)

def copyCode (base : Address) : Region := ⟨copyTarget base, 20⟩

def InputCode (base addr : Address) : Prop :=
  (callerCode base).Contains addr ∨ (findCode base).Contains addr ∨
    (equalCode base).Contains addr ∨ (copyCode base).Contains addr

def SelectedAddress (p : Placement) (s : Machine) : Address :=
  let index := selected (Discv5.SessionFind.RISCV64.slotData p s)
    (Discv5.SessionFind.RISCV64.request p s) (Discv5.SessionFind.RISCV64.endpointBytes p s)
  Discv5.SessionFind.RISCV64.slotAddress (table p s) index

def outputSlot (p : Placement) (s : Machine) : Region :=
  ⟨SelectedAddress p s, Discv5.SessionFind.slotSize⟩

def ImmutableData (p : Placement) (s : Machine) (addr : Address) : Prop :=
  (contextLoan s).Contains addr ∨ (clockLoan s).Contains addr ∨
    (needleLoan s).Contains addr ∨ (endpointLoan s).Contains addr ∨
    (writeKeyLoan s).Contains addr ∨ (readKeyLoan s).Contains addr ∨
    ((tableLoan p s).Contains addr ∧ ¬ (outputSlot p s).Contains addr)

def Readable (p : Placement) (s : Machine) (addr : Address) : Prop :=
  ImmutableData p s addr ∨ (tableLoan p s).Contains addr ∨ (stack s).Contains addr

def Writable (p : Placement) (s : Machine) (addr : Address) : Prop :=
  (outputSlot p s).Contains addr ∨ (stack s).Contains addr

def OwnedPhysical (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ addr, Writable p s addr ∧ p.physical addr = physical

def CodeLoaded (p : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i < image.length, (view p s).byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

structure ObserveFrame (p : Placement) (s t : Machine) : Prop where
  stable : Discv5.SessionFind.RISCV64.Stable p s t
  outside : ∀ physical, ¬OwnedPhysical p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?
  present : ∀ r, (s.regs.get? r).isSome = true → (t.regs.get? r).isSome = true

def DataProfile (s : Machine) : Prop :=
  ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s

def SpanOf (allowed : Address → Prop) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, allowed (address + BitVec.ofNat 64 i)

structure Boundary (p : Placement) (s : Machine) (base : Address) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  profile : ∀ t, Discv5.SessionFind.RISCV64.Kept s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  dataProfile : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → DataProfile t
  fetchRAM : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr width, (width = 2 ∨ width = 4) →
    (Span (callerCode base) addr width ∨ Span (findCode base) addr width ∨
     Span (equalCode base) addr width ∨ Span (copyCode base) addr width) →
    ReadAt (view p t) t addr (p.physical addr) width (.InstructionFetch ())
  bytesRAM : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, Readable p s addr →
    ReadAt (view p t) t addr (p.physical addr) 1 (.Load .Data)
  wordRAM : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, SpanOf (Readable p s) addr 8 →
    addr.toNat % 8 = 0 → ReadAt (view p t) t addr (p.physical addr) 8 (.Load .Data)
  writeByte : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, (outputSlot p s).Contains addr →
    OrdinaryByteWrite t addr (p.physical addr)
  writeWord : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, SpanOf (Writable p s) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  address : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, Readable p s addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  execGrant : ∀ addr, InputCode base addr → p.executable addr
  readGrant : ∀ addr, Readable p s addr → p.readable addr
  writeGrant : ∀ addr, Writable p s addr → p.writable addr
  ordinary : ∀ addr, InputCode base addr ∨ Readable p s addr ∨ Writable p s addr →
    p.ordinary (p.physical addr)
  contiguous : ∀ addr, SpanOf (Writable p s) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  immutable : ∀ a b, InputCode base a ∨ ImmutableData p s a → Writable p s b →
    p.physical a ≠ p.physical b
  distinct : ∀ a b, Writable p s a → Writable p s b → p.physical a = p.physical b → a = b


structure Entry (p : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  below : 6080 ≤ base.toNat
  callerValid : (callerCode base).Valid
  callerLoaded : CodeLoaded p s base
  findLoaded : Discv5.SessionFind.RISCV64.Loaded p s (findTarget base)
  equalLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view p s)
    (Discv5.SessionFind.RISCV64.target (findTarget base))
  copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (copyPlacement p) (copyTarget base) s
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 224 ≤ (stackPointer s).toNat
  scratchReg : s.regs.get? .x10 = some (scratch s)
  needleReg : s.regs.get? .x11 = some (needle s)
  endpointReg : s.regs.get? .x12 = some (endpoint s)
  writeKeyReg : s.regs.get? .x13 = some (writeKey s)
  readKeyReg : s.regs.get? .x14 = some (readKey s)
  contextValid : (scratch s).toNat + 32 ≤ 2^64
  tableValid : (Discv5.SessionFind.RISCV64.statePointer p s).toNat +
    Discv5.SessionFind.sessionsOffset + Discv5.SessionFind.slotCount * Discv5.SessionFind.slotSize ≤ 2^64
  needleValid : (needleLoan s).Valid
  endpointValid : (endpointLoan s).Valid
  writeKeyValid : (writeKeyLoan s).Valid
  readKeyValid : (readKeyLoan s).Valid
  scratchAligned : (scratch s).toNat % 8 = 0
  tableAligned : (table p s).toNat % 8 = 0
  writeKeyAligned : (writeKey s).toNat % 8 = 0
  readKeyAligned : (readKey s).toNat % 8 = 0
  stackApart : ∀ addr, (stack s).Contains addr → ¬ InputCode base addr ∧
    ¬ Discv5.SessionFind.RISCV64.InputData p s addr ∧ ¬ (clockLoan s).Contains addr ∧
    ¬ (writeKeyLoan s).Contains addr ∧ ¬ (readKeyLoan s).Contains addr
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬ InputCode base (link s) ∧ ∀ i < 4, ¬ (stack s).Contains (link s + BitVec.ofNat 64 i)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  platform : Boundary p s base

open Discv5.SessionFind (slotCount)
open Discv5.SessionFind.RISCV64 (slotData request endpointBytes)

structure PublicEq (p q : Placement) (s u : Machine) : Prop where
  stack : stackPointer s = stackPointer u
  link : link s = link u
  scratch : scratch s = scratch u
  needle : needle s = needle u
  endpoint : endpoint s = endpoint u
  writeKey : writeKey s = writeKey u
  readKey : readKey s = readKey u
  table : table p s = table q u
  request : ∀ i < 32, request p s i = request q u i
  endpointBytes : ∀ i < 32, endpointBytes p s i = endpointBytes q u i
  markers : ∀ j < slotCount, (slotData p s j).marker = (slotData q u j).marker
  identifier : ∀ j < slotCount, (slotData p s j).marker ≠ 0#64 →
    ∀ i < 32, (slotData p s j).identifier i = (slotData q u j).identifier i
  recordEndpoint : ∀ j < slotCount, (slotData p s j).marker ≠ 0#64 →
    ∀ i < 32, (slotData p s j).endpoint i = (slotData q u j).endpoint i

structure Peer (p : Placement) (s : Machine) (base phys : Address) : Prop where
  ordinary : p.ordinary phys
  code : ∀ a, InputCode base a → p.physical a ≠ phys
  read : ∀ a, Readable p s a → p.physical a ≠ phys
  write : ∀ a, Writable p s a → p.physical a ≠ phys

def Granted (p : Placement) (s : Machine) (base : Address) (e : Access) : Prop :=
  (∀ f ∈ e.granules, (f.2 = 2 ∨ f.2 = 4) ∧
    ∀ i < f.2, InputCode base (f.1 + BitVec.ofNat 64 i) ∧
      p.executable (f.1 + BitVec.ofNat 64 i) ∧ p.ordinary (p.physical (f.1 + BitVec.ofNat 64 i))) ∧
  (∀ a w, e.read = some (a, w) → ∀ i < w,
    Readable p s (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i) ∧
      p.ordinary (p.physical (a + BitVec.ofNat 64 i))) ∧
  (∀ a w, e.write = some (a, w) → ∀ i < w,
    Writable p s (a + BitVec.ofNat 64 i) ∧ p.writable (a + BitVec.ofNat 64 i) ∧
      p.ordinary (p.physical (a + BitVec.ofNat 64 i)))

def GrantedTrace (p : Placement) (s : Machine) (base : Address) (trace : List Access) : Prop :=
  ∀ e ∈ trace, Granted p s base e

def clockValue (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (clock s) 8

def resultPayload (p : Placement) (s : Machine) : Payload :=
  inserted (request p s) (endpointBytes p s)
    (fun i => (view p s).byteAt (writeKey s + BitVec.ofNat 64 i))
    (fun i => (view p s).byteAt (readKey s + BitVec.ofNat 64 i))
    (clockValue p s)

end Discv5.SessionPut.RISCV64
