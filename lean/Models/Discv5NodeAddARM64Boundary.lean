import Models.Discv5NodeAddARM64
import Reference.Discv5NodeAddProvenance
import Requirements.Discv5BucketARM64
import Requirements.Discv5CopyARM64
import Requirements.Discv5ENREndpointARM64
import Requirements.Discv5ByteEqualARM64
import Requirements.Discv5IPFitsARM64
import Requirements.Discv5NodeCountARM64
import Requirements.Discv5NodeFindARM64
import Requirements.Discv5ZeroARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

def scratchBase (s : State) : Address := s.readReg64 .x0
def enrBase (s : State) : Address := s.readReg64 .x1
def recordBase (s : State) : Address := s.readReg64 .x2
def stateBase (s : State) : Address := s.mem.read64 (scratchBase s+8#64)
def now (s : State) : Address := s.mem.read64 (scratchBase s+24#64)
def recordOffset (s : State) : Address := s.mem.read64 (recordBase s+8#64)
def recordLength (s : State) : Nat := (s.mem.read64 (recordBase s+16#64)).toNat
def recordSize (s : State) : Nat := (s.mem.read64 (recordBase s)).toNat
def payloadBase (s : State) : Address := recordBase s+recordOffset s
def continuation (s : State) : Address := s.readReg64 .lr
def privateSP (s : State) : Address := s.sp-128#64
def endpointBase (s : State) : Address := privateSP s+96#64
def stack (s : State) : Region := ⟨s.sp-224#64,224⟩
def callerCode (s : State) : Region := ⟨s.pc,444⟩
def scratch (s : State) : Region := ⟨scratchBase s,32⟩
def enrInput (s : State) : Region := ⟨enrBase s,128⟩
def recordHeader (s : State) : Region := ⟨recordBase s,24⟩
def recordPayload (s : State) : Region := ⟨payloadBase s,recordLength s⟩
def stateHeader (s : State) : Region := ⟨stateBase s,2096⟩
def tableBase (s : State) : Address := stateBase s+2096#64
def tableLoan (s : State) : Region := ⟨tableBase s,442*448⟩
def refreshLoan (s : State) : Region := ⟨stateBase s+168#64,8⟩

def childExtent : Child → Nat
  | .endpoint => 124
  | .equal => 44
  | .find => 128
  | .fits => 292
  | .bucket => 72
  | .count => 116
  | .zero => 40
  | .copy => 48

def childCode (s : State) (which : Child) : Region := ⟨childPC s.pc which,childExtent which⟩
def logCode (s : State) : Region := ⟨Discv5.Bucket.ARM64.target (childPC s.pc .bucket),64⟩
def lanCode (s : State) : Region := ⟨Discv5.IPFits.ARM64.lanTarget (childPC s.pc .fits),
  212⟩
def prefixCode (s : State) : Region := ⟨Discv5.IPFits.ARM64.prefixTarget (childPC s.pc .fits),
  80⟩
def codeRegions (s : State) : List Region :=
  callerCode s :: logCode s :: lanCode s :: prefixCode s ::
    ([.endpoint,.equal,.find,.fits,.bucket,.count,.zero,.copy] : List Child).map (childCode s)
def readRegions (s : State) : List Region :=
  [stack s,scratch s,enrInput s,recordHeader s,recordPayload s,stateHeader s,tableLoan s]
def writeRegions (s : State) : List Region := [stack s,tableLoan s,refreshLoan s]

def recordData (s : State) : List UInt8 :=
  (s.mem.readBytes (payloadBase s) (recordLength s)).map UInt8.ofBitVec
def keyData (s : State) : Vector UInt8 33 :=
  ⟨((List.range 33).map fun i => UInt8.ofBitVec (s.mem.read8 (enrBase s+32#64+BitVec.ofNat 64 i))).toArray,
    by simp⟩
def decodedRecord (s : State) (enr : EthLib.Networking.Enr.Enr) : CheckedRecord :=
  ⟨enr,Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s),keyData s,recordData s⟩
def slotView (s : State) (i : Nat) : Slot :=
  let addr := Discv5.Reference.NodeCount.slotAddress (tableBase s) i
  ⟨Discv5.LogDistance.ARM64.readNodeId s.mem addr,
    s.mem.read8 (addr+104#64),s.mem.read8 (addr+105#64),s.mem.read64 (addr+112#64),
    s.mem.read64 (addr+120#64),Discv5.ENREndpoint.ARM64.readEndpoint s.mem (addr+72#64)⟩
def view (s : State) : Table :=
  ⟨Discv5.LogDistance.ARM64.readNodeId s.mem (stateBase s+72#64),tableBase s,now s,
    s.mem.read64 (stateBase s+168#64),Discv5.IPFits.ARM64.policy s,slotView s⟩

/-- The caller passes the output of the checked ENR decoder and the raw
record it decoded. Its exact source extent comes from the ByteList header
and the record's explicit 300-byte bound. The private stack covers the
128-byte wrapper plus the longest 96-byte child frame. -/
structure Entry (s : State) (enr : EthLib.Networking.Enr.Enr) : Prop where
  running : s.status = .Running
  ownImage : ImageLoaded s.pc s.mem
  enrImage : Discv5.ENREndpoint.ARM64.ImageLoaded (childPC s.pc .endpoint) s.mem
  equalImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (childPC s.pc .equal) s.mem
  findImage : Discv5.NodeFind.ARM64.ImageLoaded (childPC s.pc .find) s.mem
  fitsImage : Discv5.IPFits.ARM64.ImageLoaded (childPC s.pc .fits) s.mem
  bucketImage : Discv5.Bucket.ARM64.ImageLoaded (childPC s.pc .bucket) s.mem
  countImage : Discv5.Model.NodeCount.ARM64.ImageLoaded (childPC s.pc .count) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (childPC s.pc .zero) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (childPC s.pc .copy) s.mem
  logImage : Discv5.LogDistance.ARM64.ImageLoaded (logCode s).base s.mem
  lanImage : Discv5.IPLAN.ARM64.ImageLoaded (lanCode s).base s.mem
  prefixImage : Discv5.Model.PrefixEqual.ARM64.ImageLoaded (prefixCode s).base s.mem
  below : 8768 ≤ s.pc.toNat
  scratchAlign : (scratchBase s).toNat%8 = 0
  enrAlign : (enrBase s).toNat%8 = 0
  sourceAlign : (recordBase s).toNat%8 = 0
  tableAlign : (stateBase s).toNat%8 = 0
  tableExtent : (stateBase s).toNat+2096+442*448≤2^64
  stackLower : 224 ≤ s.sp.toNat
  stackAlign : s.sp.toNat%16 = 0
  bufferExtent : (recordBase s).toNat+recordSize s≤2^64
  payloadOffset : 24 ≤ (recordOffset s).toNat
  payloadFit : (recordOffset s).toNat+recordLength s≤recordSize s
  recordBound : 0 < recordLength s ∧ recordLength s≤300
  provenance : CheckedProvenance (decodedRecord s enr)
  decoded : EthLib.Networking.Enr.decode ⟨(recordData s).toArray⟩ = .ok enr
  sequence : s.mem.read64 (enrBase s+72#64) = BitVec.ofNat 64 enr.seq.toNat
  endpointFields : ∃ ip ip6 udp udp6, Discv5.ENREndpoint.DecodedLayout enr
    (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s)) ip ip6 udp udp6
  prefix4 : (view s).policy.ipv4Prefix.toNat≤32
  prefix6 : (view s).policy.ipv6Prefix.toNat≤128
  readValid : ∀ r ∈ readRegions s, r.Valid
  writeValid : ∀ r ∈ writeRegions s, r.Valid
  textValid : ∀ r ∈ codeRegions s, r.Valid
  readGrant : ∀ r ∈ readRegions s, s.mem.canRead r.base r.size = true
  writeGrant : ∀ r ∈ writeRegions s, s.mem.canWrite r.base r.size = true
  payloadSeparate : (stack s).Disjoint (recordPayload s)
  stackSeparate : ∀ r ∈ readRegions s ++ codeRegions s, r ≠ stack s → (stack s).Disjoint r
  portableSeparate : ∀ output ∈ [tableLoan s,refreshLoan s], ∀ input ∈
    [scratch s,enrInput s,recordHeader s,recordPayload s,stack s] ++ codeRegions s, output.Disjoint input
  returnAligned : (continuation s).toNat%4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains (continuation s)
  returnPreserved : ∀ r ∈ writeRegions s, ∀ i < 4, ¬r.Contains (continuation s + BitVec.ofNat 64 i)


def Observation : Child → Type
  | .endpoint => Discv5.ENREndpoint.ARM64.Observation
  | .equal => Discv5.Model.ByteEqual.ARM64.Observation
  | .find => Discv5.NodeFind.ARM64.Access
  | .fits => Discv5.IPFits.ARM64.Access
  | .bucket => Discv5.Bucket.ARM64.Access
  | .count => Discv5.Model.NodeCount.ARM64.Observation
  | .zero => Discv5.Zero.ARM64.Observation
  | .copy => Discv5.Copy.ARM64.Observation

def ChildEntry (s : State) : Child → Prop
  | .endpoint => Discv5.ENREndpoint.ARM64.Entry s
  | .equal => Discv5.Requirements.ByteEqual.ARM64.Entry s
  | .find => Discv5.NodeFind.ARM64.Entry s
  | .fits => Discv5.IPFits.ARM64.Entry s
  | .bucket => Discv5.Bucket.ARM64.Entry s
  | .count => Discv5.Requirements.NodeCount.ARM64.Entry s
  | .zero => Discv5.Zero.ARM64.Entry s
  | .copy => Discv5.Copy.ARM64.Entry s

def ChildCompleted (s t : State) : (which : Child) → List (Observation which) → Prop
  | .endpoint => Discv5.ENREndpoint.ARM64.Completed s t
  | .equal => Discv5.Requirements.ByteEqual.ARM64.Completed s t
  | .find => Discv5.NodeFind.ARM64.Completed s t
  | .fits => Discv5.IPFits.ARM64.Completed s t
  | .bucket => Discv5.Bucket.ARM64.Completed s t
  | .count => Discv5.Requirements.NodeCount.ARM64.Completed s t
  | .zero => Discv5.Zero.ARM64.Completed s t
  | .copy => Discv5.Copy.ARM64.Completed s t

abbrev Access := Discv5.Bucket.ARM64.Access

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc,some ((evalAddrMode s mode).1,width.bytes),none⟩
  | .str width _ mode => ⟨s.pc,none,some ((evalAddrMode s mode).1,width.bytes)⟩
  | _ => Discv5.Bucket.ARM64.observe s i

inductive Event
  | caller (access : Access)
  | child (kind : Child) (access : Observation kind)

inductive Replay (base stop : Address) : State → List Event → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {events : List Event} (i : Site)
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (pc : s.pc = sitePC base i)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (tail : Replay base stop ((program base).evalInst instructions[i.val]! s) events t) :
      Replay base stop s (.caller (observe s instructions[i.val]!) :: events) t
  | child {s u t : State} {events : List Event} {kind : Child} {observed : List (Observation kind)}
      (i : Site) (bound : childAt i = some kind) (pc : s.pc = childPC base kind)
      (link : s.readReg64 .lr = sitePC base i+4#64)
      (ready : ChildEntry s kind) (native : ChildCompleted s u kind observed)
      (tail : Replay base stop u events t) :
      Replay base stop s (observed.map (Event.child kind) ++ events) t

def Completed (s t : State) (events : List Event) : Prop :=
  Replay s.pc (continuation s) s events t ∧ t.pc = continuation s ∧ t.status = .Running

structure CheckedChildren : Prop where
  endpoint : Equal Discv5.ENREndpoint.ARM64.requirements
  equal : Equal Discv5.Requirements.ByteEqual.ARM64.requirements
  find : Equal Discv5.NodeFind.ARM64.requirements
  fits : Equal Discv5.IPFits.ARM64.requirements
  bucket : Equal Discv5.Bucket.ARM64.requirements
  count : Equal Discv5.Requirements.NodeCount.ARM64.requirements
  zero : Equal Discv5.Zero.ARM64.requirements
  copy : Equal Discv5.Copy.ARM64.requirements

end Discv5.NodeAdd.ARM64
