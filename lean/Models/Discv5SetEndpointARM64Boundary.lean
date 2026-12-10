import Models.Discv5SetEndpointARM64
import Reference.Discv5SetEndpointABI
import Requirements.Discv5EntrySetARM64
import Requirements.Discv5StoreBEARM64

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline


def literalBindings : List (Int × List UInt8) :=
  [(-3500, [0x69,0x70]),(-3496,[0x75,0x64,0x70]),
    (-3492,[0x69,0x70,0x36]),(-3488,[0x75,0x64,0x70,0x36])]

def expectedIP : Int × List UInt8 := literalBindings[0]!
def expectedUDP : Int × List UInt8 := literalBindings[1]!
def expectedIP6 : Int × List UInt8 := literalBindings[2]!
def expectedUDP6 : Int × List UInt8 := literalBindings[3]!

def literalRegion (base : Address) (datum : Int × List UInt8) : Region :=
  ⟨base + BitVec.ofInt 64 datum.1, datum.2.length⟩

def callerCode (s : State) : Region := ⟨s.pc,236⟩
def entryCode (s : State) : Region := ⟨entrySetPC s.pc,324⟩
def storeCode (s : State) : Region := ⟨storeBEPC s.pc,28⟩
def copyCode (s : State) : Region := ⟨Discv5.EntrySet.ARM64.copyPC (entrySetPC s.pc),48⟩
def textRegions (s : State) : List Region := [callerCode s,entryCode s,storeCode s,copyCode s]
def literals (s : State) : List Region := literalBindings.map (literalRegion s.pc)
def literalLoaded (s : State) : Prop :=
  ∀ datum ∈ literalBindings, ∀ i < datum.2.length,
    s.mem.read8 ((literalRegion s.pc datum).base + BitVec.ofNat 64 i) = datum.2[i]!.toBitVec
def endpointRegion (s : State) : Region := ⟨s.readReg64 .x1,32⟩
def family (s : State) : Address := s.mem.read64 ((endpointRegion s).base+8#64)
def port (s : State) : Address := s.mem.read64 (endpointRegion s).base
def stack (s : State) : Region := ⟨s.sp-208#64,208⟩
def localSP (s : State) : Address := s.sp-112#64
def continuation (s : State) : Address := s.readReg64 .lr
def table (s : State) := Discv5.EntrySet.ARM64.table s
def readRegions (s : State) : List Region := [stack s,table s,endpointRegion s] ++ literals s
def writeRegions (s : State) : List Region := [stack s,table s]

def ipBytes (s : State) (n : Nat) : Vector UInt8 n :=
  ⟨((List.range n).map fun i =>
    UInt8.ofBitVec (s.mem.read8 ((endpointRegion s).base+16#64+BitVec.ofNat 64 i))).toArray,
     by simp⟩

def requestedEntries (s : State) : List Discv5.EntrySet.Entry :=
  if family s = 4#64 then abiIPv4Entries (ipBytes s 4) (port s)
  else if family s = 6#64 then abiIPv6Entries (ipBytes s 16) (port s) else []

/-- Both instructions and ADR-backed literal bytes come from the same
linked image. The caller owns an initialized table and ordinary private
stack, including the deepest table-update frame. The endpoint is a typed
UDP endpoint in a u64 ABI carrier. Unknown families are no-ops. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  tableImage : Discv5.EntrySet.ARM64.ImageLoaded (entrySetPC s.pc) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (Discv5.EntrySet.ARM64.copyPC (entrySetPC s.pc)) s.mem
  storeImage : Discv5.StoreBE.ARM64.HasImage (storeBEPC s.pc) s.mem
  constants : literalLoaded s
  below : 5760 ≤ s.pc.toNat
  codeValid : ∀ r ∈ textRegions s, r.Valid
  stackAligned : s.sp.toNat % 16 = 0
  stackLower : 208 ≤ s.sp.toNat
  stateValid : (Discv5.EntrySet.ARM64.stateAddress s).toNat + Discv5.EntrySet.entriesOffset +
    Discv5.EntrySet.capacity * Discv5.EntrySet.slotSize ≤ 2^64
  stateAligned : (Discv5.EntrySet.ARM64.stateAddress s).toNat % 8 = 0
  countBound : Discv5.EntrySet.ARM64.count s ≤ Discv5.EntrySet.capacity
  slotsValid : ∀ entry ∈ Discv5.EntrySet.ARM64.oldEntries s, entry.Valid
  sorted : (Discv5.EntrySet.ARM64.oldEntries s).Pairwise
    (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1)
  readValid : ∀ r ∈ readRegions s, r.Valid
  readGrant : ∀ r ∈ readRegions s, s.mem.canRead r.base r.size = true
  writeGrant : ∀ r ∈ writeRegions s, s.mem.canWrite r.base r.size = true
  stackApart : ∀ r ∈ [table s,endpointRegion s] ++ textRegions s ++ literals s, (stack s).Disjoint r
  tableApart : ∀ r ∈ [endpointRegion s] ++ textRegions s ++ literals s, (table s).Disjoint r
  returnAligned : (continuation s).toNat % 4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ r ∈ textRegions s, ¬ r.Contains (continuation s)
  returnPreserved : ∀ r ∈ writeRegions s, ∀ i < 4, ¬ r.Contains (continuation s + BitVec.ofNat 64 i)

abbrev Access := Discv5.Bucket.ARM64.Access

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | _ => Discv5.Bucket.ARM64.observe s i

inductive Event where
  | caller (observed : Access)
  | entrySet (event : Discv5.EntrySet.ARM64.Event)
  | storeBE (event : Discv5.StoreBE.ARM64.Observation)

def EntryCall (i : Site) : Prop := i = 18 ∨ i = 30 ∨ i = 49

inductive Replay (base stop : Address) : State → List Event → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {events : List Event} (i : Site)
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (pc : s.pc = sitePC base i)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (tail : Replay base stop ((program base).evalInst instructions[i.val]! s) events t) :
      Replay base stop s (.caller (observe s instructions[i.val]!) :: events) t
  | entrySet {s u t : State} {events : List Event} {child : List Discv5.EntrySet.ARM64.Event}
      (i : Site) (call : EntryCall i) (pc : s.pc = entrySetPC base)
      (link : Discv5.EntrySet.ARM64.continuation s = sitePC base i + 4)
      (ready : Discv5.EntrySet.ARM64.Entry s)
      (native : Discv5.EntrySet.ARM64.Completed s u child)
      (tail : Replay base stop u events t) :
      Replay base stop s (child.map Event.entrySet ++ events) t
  | storeBE {s u t : State} {events : List Event} {child : List Discv5.StoreBE.ARM64.Observation}
      {steps : Nat} (pc : s.pc = storeBEPC base)
      (link : s.readReg64 .lr = sitePC base 44)
      (ready : Discv5.StoreBE.ARM64.Entry (storeBEPC base) s)
      (native : Discv5.StoreBE.ARM64.Call (storeBEPC base) s u steps child)
      (tail : Replay base stop u events t) :
      Replay base stop s (child.map Event.storeBE ++ events) t

def Completed (s t : State) (events : List Event) : Prop :=
  Replay s.pc (continuation s) s events t ∧ t.pc = continuation s ∧ t.status = .Running

structure Frame (s : State) (m : Memory) : Prop where
  outside : ∀ a, ¬ (stack s).Contains a → ¬ (table s).Contains a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

def resultCode (failed : Bool) : Address := if failed then 1#64 else 0#64

def Result (s t : State) : Prop :=
  let expected := update (Discv5.EntrySet.ARM64.oldEntries s) (requestedEntries s)
  t.readReg64 .x0 = resultCode expected.1 ∧
    t.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) = BitVec.ofNat 64 expected.2.length ∧
    Discv5.EntrySet.ARM64.entries s t.mem expected.2.length = expected.2 ∧ Frame s t.mem

structure IPPublic (s u : State) : Prop where
  pc : s.pc = u.pc
  sp : s.sp = u.sp
  statePointer : s.readReg64 .x0 = u.readReg64 .x0
  endpointPointer : s.readReg64 .x1 = u.readReg64 .x1
  keys : (Discv5.EntrySet.ARM64.oldEntries s).map Discv5.EntrySet.Entry.key =
    (Discv5.EntrySet.ARM64.oldEntries u).map Discv5.EntrySet.Entry.key

structure SamePublic (s u : State) : Prop where
  inputs : IPPublic s u
  family : family s = family u
  port : port s = port u
  continuation : continuation s = continuation u

def publicCost (charge : Event → Nat) (events : List Event) : Nat := (events.map charge).sum

def permitted (s : State) (code : Region) (pc : Address)
    (reads writes : Option (Address × Nat)) : Prop :=
  Discv5.EntrySet.ARM64.Span code pc 4 ∧ s.mem.canExec pc 4 = true ∧
    (∀ a w, reads = some (a, w) → (∃ r ∈ readRegions s, Discv5.EntrySet.ARM64.Span r a w) ∧ s.mem.canRead a w = true) ∧
    (∀ a w, writes = some (a, w) → (∃ r ∈ writeRegions s, Discv5.EntrySet.ARM64.Span r a w) ∧ s.mem.canWrite a w = true)

def directGranted (s : State) : Event → Prop
  | .caller access => permitted s (callerCode s) access.pc access.read access.write
  | _ => True

def AllDirect (s : State) (events : List Event) : Prop := ∀ e ∈ events, directGranted s e

def storeGranted (s : State) (event : Discv5.StoreBE.ARM64.Observation) : Prop :=
  Discv5.EntrySet.ARM64.Span (storeCode s) event.fetch 4 ∧ s.mem.canExec event.fetch 4 = true ∧
    event.leaf = true ∧ event.granted = true ∧
    ∀ a, event.write = some a → (stack s).Contains a ∧ s.mem.canWrite a 1 = true

def childGranted (s : State) : Discv5.EntrySet.ARM64.Event → Prop
  | .caller o => permitted s (entryCode s) o.pc o.read o.write
  | .copy o => permitted s (copyCode s) o.pc o.read o.write

def nestedGranted (s : State) : Event → Prop
  | .caller _ => True
  | .entrySet e => childGranted s e
  | .storeBE e => storeGranted s e

def AllNested (s : State) (events : List Event) : Prop := ∀ e ∈ events, nestedGranted s e

def AccessTouches (e : Access) (a : Address) : Prop :=
  (∃ i < 4, a = e.pc + BitVec.ofNat 64 i) ∨
  (∃ p w i, e.read = some (p,w) ∧ i < w ∧ a = p + BitVec.ofNat 64 i) ∨
  (∃ p w i, e.write = some (p,w) ∧ i < w ∧ a = p + BitVec.ofNat 64 i)

def AccessWrites (e : Access) (a : Address) : Prop :=
  ∃ p w i, e.write = some (p,w) ∧ i < w ∧ a = p + BitVec.ofNat 64 i

def Touches : Event → Address → Prop
  | .caller e, a => AccessTouches e a
  | .entrySet (.caller e), a => AccessTouches e a
  | .entrySet (.copy e), a => AccessTouches ⟨e.pc,e.read,e.write⟩ a
  | .storeBE e, a => (∃ i < 4, a = e.fetch + BitVec.ofNat 64 i) ∨ e.write = some a

def Writes : Event → Address → Prop
  | .caller e, a => AccessWrites e a
  | .entrySet (.caller e), a => AccessWrites e a
  | .entrySet (.copy e), a => AccessWrites ⟨e.pc,e.read,e.write⟩ a
  | .storeBE e, a => e.write = some a

def loans (s : State) := textRegions s ++ readRegions s

def Separate (s u : State) : Prop :=
  (∀ r ∈ writeRegions s, ∀ q ∈ loans u, r.Disjoint q) ∧
  (∀ r ∈ writeRegions u, ∀ q ∈ loans s, r.Disjoint q)

def supportedInstruction : Instr → Bool
  | .logicalShift .. | .addSubImm .. | .addSubShift .. | .moveWide .. |
    .dataProc3 .. | .bCond .. | .b .. | .bl .. | .adr .. | .cbz .. |
    .condSelect .. | .bitfield .. | .dataProc2 .. | .ret .. => true
  | .ldr _ .B8 _ _ _ | .ldr _ .X64 _ _ _ => true
  | .str .B8 _ _ | .str .X64 _ _ => true
  | .ldp .W64 false _ _ _ | .stp .W64 _ _ _ => true
  | _ => false

inductive AccessRetires (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : AccessRetires base stop s [] s
  | next {s t : State} {events : List Access} (away : s.pc ≠ stop)
      (i : Instr) (supported : supportedInstruction i = true) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some i)
      (tail : AccessRetires base stop ((program base).evalInst i s) events t) :
      AccessRetires base stop s (Discv5.EntrySet.ARM64.observe s i :: events) t

def entryAccess : Discv5.EntrySet.ARM64.Event → Access
  | .caller a => a
  | .copy e => ⟨e.pc,e.read,e.write⟩

def storeAccess (e : Discv5.StoreBE.ARM64.Observation) : Access :=
  ⟨e.fetch, none, e.write.map (fun a => (a, 1))⟩

def eventAccess : Event → Access
  | .caller a => a
  | .entrySet e => entryAccess e
  | .storeBE e => storeAccess e

inductive RetiresUntil (p : Program) (stop : State → Prop) : Nat → State → State → Prop where
  | done (s : State) : RetiresUntil p stop 0 s s
  | next {n : Nat} {s u t : State} (away : ¬stop s) (step : Step p s u)
      (tail : RetiresUntil p stop n u t) : RetiresUntil p stop (n+1) s t

def patch (s : State) (a : Address) (b : BitVec 8) : State := s.setMem (s.mem.write8 a b)

def PeerSeparate (peer : Address) (e : Discv5.Bucket.ARM64.Access) : Prop :=
  (∀ i < 4, e.pc + BitVec.ofNat 64 i ≠ peer) ∧
  (∀ p w, e.read = some (p,w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ peer) ∧
  (∀ p w, e.write = some (p,w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ peer)

end Discv5.SetEndpoint.ARM64
