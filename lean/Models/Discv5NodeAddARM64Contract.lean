import Models.Discv5NodeAddARM64Boundary
import Proofs.Discv5BucketARM64Prologue
import Proofs.Discv5NodeCountARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (savedBytes)
open Discv5.Model.NodeCount.ARM64 (writeAt)

def resultFor (s : State) : Decision → Address
  | .omit => 0
  | .retain i | .refresh i _ | .install i _ _ _ => slotAddress (view s) i

/-- A native slot carries the exact identity, compressed key and original
encoded record of the caller-established checked record. -/
def NativePayloadProvenance (s : State) (enr : EthLib.Networking.Enr.Enr) (m : Memory) (i : Nat) : Prop :=
  CheckedProvenance (decodedRecord s enr) ∧
  Discv5.Copy.ARM64.readBytes m (slotAddress (view s) i) 32 =
    Discv5.Copy.ARM64.readBytes s.mem (enrBase s) 32 ∧
  Discv5.Copy.ARM64.readBytes m (slotAddress (view s) i+32#64) 33 =
    Discv5.Copy.ARM64.readBytes s.mem (enrBase s+32#64) 33 ∧
  Discv5.Copy.ARM64.readBytes m (slotAddress (view s) i+144#64) (recordLength s) =
    Discv5.Copy.ARM64.readBytes s.mem (payloadBase s) (recordLength s)

def childEventPC : (kind : Child) → Observation kind → Address
  | .endpoint, e => e.pc
  | .equal, e => e.1
  | .find, e => e.pc
  | .fits, e => e.pc
  | .bucket, e => e.pc
  | .count, e => e.1
  | .zero, e => e.pc
  | .copy, e => e.pc

def eventPC : Event → Address
  | .caller e => e.pc
  | .child kind e => childEventPC kind e

/-- Native execution stopping before the caller continuation, indexed by the
exact number of retired ARM instructions. -/
inductive RetiresUntil (p : Program) (stop : State → Prop) : Nat → State → State → Prop where
  | done (s : State) : RetiresUntil p stop 0 s s
  | next {n : Nat} {s u t : State} (away : ¬stop s) (step : Step p s u)
      (tail : RetiresUntil p stop n u t) : RetiresUntil p stop (n+1) s t

/-- The flattened architectural data observation, preserving byte widths for
all linked child trace formats. -/
def eventRead : Event → Option (Address × Nat)
  | .caller e => e.read
  | .child .endpoint e => e.read
  | .child .equal e => e.2.map (fun a => (a,1))
  | .child .find e => e.read
  | .child .fits e => e.read
  | .child .bucket e => e.read
  | .child .count e => e.2
  | .child .zero _ => none
  | .child .copy e => e.read

def eventWrite : Event → Option (Address × Nat)
  | .caller e => e.write
  | .child .endpoint e => e.write
  | .child .equal _ => none
  | .child .find e => e.write
  | .child .fits e => e.write
  | .child .bucket e => e.write
  | .child .count _ => none
  | .child .zero e => e.write
  | .child .copy e => e.write

def DataLoaned (s : State) (event : Event) : Prop :=
  (∀ a width, eventRead event = some (a,width) → ∀ j<width,
    ∃ r ∈ readRegions s, r.Contains (a+BitVec.ofNat 64 j)) ∧
  (∀ a width, eventWrite event = some (a,width) → ∀ j<width,
    ∃ r ∈ writeRegions s, r.Contains (a+BitVec.ofNat 64 j))

def pushed (s : State) (n : Nat) : State :=
  let withStack := (s.setMem (s.mem.writeBytes (privateSP s) (savedBytes s n))).writeReg64 .sp (privateSP s)
  (withStack.writeReg64 (.gpr 29) (privateSP s)).setPC (s.pc + BitVec.ofNat 64 (4*(n+1)))

def linked (initial s : State) (i : Site) (target : Address) : State :=
  (s.writeReg64 .lr (sitePC initial.pc i+4#64)).setPC target

def endpointArgs (initial : State) : State :=
  let atSite := sitePC initial.pc
  let a := writeAt (pushed initial 6) 28 (scratchBase initial) (atSite 8)
  let b := writeAt a 19 (enrBase initial) (atSite 9)
  let c := writeAt b 20 (recordBase initial) (atSite 10)
  let d := writeAt c 0 (enrBase initial) (atSite 11)
  writeAt d 1 (endpointBase initial) (atSite 12)

def endpointLinked (initial : State) : State := linked initial (endpointArgs initial) 12 (childPC initial.pc .endpoint)

def expectedEndpoint (s : State) : Discv5.ENREndpoint.Endpoint :=
  (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2

/-- Free rows do not disclose their stale identifier bytes. -/
structure PublicSlotEq (a b : Slot) : Prop where
  marker : a.marker = b.marker
  bucket : a.bucket = b.bucket
  sequence : a.sequence = b.sequence
  added : a.added = b.added
  endpoint : a.endpoint = b.endpoint
  identifier : a.marker ≠ 0#8 → a.id = b.id

/-- The addresses and routing data disclosed by a node-add invocation.  The
raw ENR bytes, compressed key and unused slot contents are not compared. -/
structure PublicEq (a b : State) (left right : EthLib.Networking.Enr.Enr) : Prop where
  pc : a.pc = b.pc
  sp : a.sp = b.sp
  continuation : continuation a = continuation b
  scratch : scratchBase a = scratchBase b
  enrAddress : enrBase a = enrBase b
  recordAddress : recordBase a = recordBase b
  payloadAddress : payloadBase a = payloadBase b
  recordLength : recordLength a = recordLength b
  stateAddress : stateBase a = stateBase b
  tableAddress : (view a).address = (view b).address
  localId : (view a).localId = (view b).localId
  nodeId : (decodedRecord a left).id = (decodedRecord b right).id
  sequence : left.seq = right.seq
  endpoint : expectedEndpoint a = expectedEndpoint b
  endpointProjection : udpProjection left = udpProjection right
  endpointLayout4 : Discv5.ENREndpoint.ARM64.route4
      (Discv5.ENREndpoint.ARM64.fields (endpointLinked a).mem (enrBase a)) =
    Discv5.ENREndpoint.ARM64.route4
      (Discv5.ENREndpoint.ARM64.fields (endpointLinked b).mem (enrBase b))
  endpointLayout6 : Discv5.ENREndpoint.ARM64.route6
      (Discv5.ENREndpoint.ARM64.fields (endpointLinked a).mem (enrBase a)) =
    Discv5.ENREndpoint.ARM64.route6
      (Discv5.ENREndpoint.ARM64.fields (endpointLinked b).mem (enrBase b))
  endpointSpecific6 : (Discv5.ENREndpoint.ARM64.fields (endpointLinked a).mem (enrBase a)).presence.getLsbD 3 =
    (Discv5.ENREndpoint.ARM64.fields (endpointLinked b).mem (enrBase b)).presence.getLsbD 3
  endpointInherit4 : (Discv5.ENREndpoint.ARM64.fields (endpointLinked a).mem (enrBase a)).presence.getLsbD 1 =
    (Discv5.ENREndpoint.ARM64.fields (endpointLinked b).mem (enrBase b)).presence.getLsbD 1
  endpointPort4Zero : ((Discv5.ENREndpoint.ARM64.fields (endpointLinked a).mem (enrBase a)).port4 = 0#64) ↔
    ((Discv5.ENREndpoint.ARM64.fields (endpointLinked b).mem (enrBase b)).port4 = 0#64)
  endpointPort6Zero : ((Discv5.ENREndpoint.ARM64.fields (endpointLinked a).mem (enrBase a)).port6 = 0#64) ↔
    ((Discv5.ENREndpoint.ARM64.fields (endpointLinked b).mem (enrBase b)).port6 = 0#64)
  policy : (view a).policy = (view b).policy
  now : (view a).now = (view b).now
  refresh : (view a).nextRefresh = (view b).nextRefresh
  slots : ∀ i, i < Discv5.Reference.NodeCount.slots → PublicSlotEq ((view a).slots i) ((view b).slots i)

/-- Actual linked-machine retirements, indexed by the data observation of each instruction. -/
inductive AccessRetires (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : AccessRetires base stop s [] s
  | next {s t : State} {pcs : List Access} (away : s.pc ≠ stop)
      (i : Instr) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some i)
      (tail : AccessRetires base stop ((program base).evalInst i s) pcs t) :
      AccessRetires base stop s (observe s i :: pcs) t

def eventAccess (e : Event) : Access := ⟨eventPC e,eventRead e,eventWrite e⟩

def supportedKind : Instr → Bool
  | .logicalShift .. | .addSubImm .. | .addSubShift .. | .moveWide .. |
    .dataProc3 .. | .dataProc1 .. | .logicalImm .. | .tbz .. | .bCond .. | .b .. | .bl .. | .adr .. | .cbz .. |
    .condSelect .. | .bitfield .. | .dataProc2 .. | .ret .. => true
  | .ldr _ .B8 _ _ _ | .ldr _ .W32 _ _ _ | .ldr _ .X64 _ _ _ => true
  | .str .B8 _ _ | .str .W32 _ _ | .str .X64 _ _ => true
  | .ldp .W64 false _ _ _ | .stp .W64 _ _ _ => true
  | _ => false

def x18Safe : Instr → Bool
  | .logicalShift _ _ rd .. | .addSubImm _ _ rd .. | .addSubShift _ _ rd .. |
    .moveWide _ _ rd .. | .dataProc3 _ _ rd .. | .dataProc1 _ _ rd .. |
    .logicalImm _ _ rd .. | .condSelect _ _ rd .. | .bitfield _ _ rd .. |
    .dataProc2 _ _ rd .. | .adr _ rd .. => decide (rd ≠ .gpr 18)
  | .ldr _ _ _ rt mode => decide (rt ≠ .gpr 18) && decide (mode.baseReg ≠ .gpr 18)
  | .str _ _ mode => decide (mode.baseReg ≠ .gpr 18)
  | .ldp _ _ rt rt2 mode => decide (rt ≠ .gpr 18) && decide (rt2 ≠ .gpr 18) && decide (mode.baseReg ≠ .gpr 18)
  | .stp _ _ _ mode => decide (mode.baseReg ≠ .gpr 18)
  | _ => true

def supportedInstruction (i : Instr) : Bool := supportedKind i && x18Safe i

def patch (s : State) (a : Address) (b : BitVec 8) : State := s.setMem (s.mem.write8 a b)
def PeerSeparate (peer : Address) (e : Access) : Prop :=
  (∀ i < 4, e.pc + BitVec.ofNat 64 i ≠ peer) ∧
  (∀ p w, e.read = some (p,w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ peer) ∧
  (∀ p w, e.write = some (p,w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ peer)

/-- The additional certificate is attached to the fetched machine instruction,
not inferred from an observation that omits instruction identity. -/
inductive SupportedRetires (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : SupportedRetires base stop s [] s
  | next {s t : State} {events : List Access} (away : s.pc ≠ stop)
      (i : Instr) (supported : supportedInstruction i = true) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some i)
      (tail : SupportedRetires base stop ((program base).evalInst i s) events t) :
      SupportedRetires base stop s (observe s i :: events) t

end Discv5.NodeAdd.ARM64
