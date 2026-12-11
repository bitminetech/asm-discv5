import Models.Discv5NodeAddRISCV64
import Reference.Discv5NodeAddProvenance
import Models.Discv5ENREndpointRISCV64Replay
import Models.Discv5IPFitsRISCV64Boundary
import Models.Discv5IPFitsImage
import Models.Discv5NodeCountRISCV64Replay
import Requirements.Discv5CopyRISCV64
import Models.Discv5ZeroRISCV64

noncomputable section

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine readNodeId)
open Discv5.Bucket.RISCV64 (Placement view)

def scratchBase (s : Machine) : Address := (s.regs.get? .x10).getD 0
def enrBase (s : Machine) : Address := (s.regs.get? .x11).getD 0
def recordBase (s : Machine) : Address := (s.regs.get? .x12).getD 0
def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def continuation (s : Machine) : Address := (s.regs.get? .x1).getD 0
def stateBase (p : Placement) (s : Machine) : Address := Discv5.IPFits.RISCV64.stateBase p s
def now (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (scratchBase s + 24#64) 8
def tableBase (p : Placement) (s : Machine) : Address := Discv5.IPFits.RISCV64.tableBase p s
def nextRefresh (p : Placement) (s : Machine) : Address :=
  mappedBytes (view p s) (stateBase p s + 168#64) 8
def recordSize (p : Placement) (s : Machine) : Nat :=
  (mappedBytes (view p s) (recordBase s) 8).toNat
def recordLength (p : Placement) (s : Machine) : Nat :=
  (mappedBytes (view p s) (recordBase s + 16#64) 8).toNat
def payloadOffset (p : Placement) (s : Machine) : Address :=
  mappedBytes (view p s) (recordBase s + 8#64) 8
def payloadBase (p : Placement) (s : Machine) : Address := recordBase s + payloadOffset p s

def recordData (p : Placement) (s : Machine) : List UInt8 :=
  (List.range (recordLength p s)).map fun i =>
    UInt8.ofBitVec ((view p s).byteAt (payloadBase p s + BitVec.ofNat 64 i))

def keyData (p : Placement) (s : Machine) : Vector UInt8 33 :=
  Vector.ofFn fun i =>
    UInt8.ofBitVec ((view p s).byteAt (enrBase s + 32#64 + BitVec.ofNat 64 i.val))

def decodedRecord (p : Placement) (s : Machine) (enr : EthLib.Networking.Enr.Enr) : CheckedRecord :=
  ⟨enr, readNodeId (view p s) (enrBase s), keyData p s, recordData p s⟩

def readEndpoint (m : LinuxMapping) (p : Address) : Discv5.ENREndpoint.Endpoint :=
  ⟨mappedBytes m p 8, mappedBytes m (p + 8#64) 8, mappedBytes m (p + 16#64) 8,
    mappedBytes m (p + 24#64) 8⟩

def slotView (p : Placement) (s : Machine) (i : Nat) : Slot :=
  let m := view p s
  let a := Discv5.Reference.NodeCount.slotAddress (tableBase p s) i
  ⟨readNodeId m a, m.byteAt (a + 104#64), m.byteAt (a + 105#64),
    mappedBytes m (a + 112#64) 8, mappedBytes m (a + 120#64) 8, readEndpoint m (a + 72#64)⟩

def tableView (p : Placement) (s : Machine) : Table :=
  ⟨readNodeId (view p s) (stateBase p s + 72#64), tableBase p s, now p s,
    nextRefresh p s, Discv5.IPFits.RISCV64.policy p s, slotView p s⟩

inductive Child where
  | endpoint | equal | find | fits | bucket | count | zero | copy
  deriving DecidableEq

def childOffset : Child → Address
  | .endpoint => 1840
  | .equal => 7616
  | .find => 784
  | .fits => 320
  | .bucket => 880
  | .count => 656
  | .zero => 7632
  | .copy => 7664

def childPC (base : Address) (child : Child) : Address := base - childOffset child

def childAtOffset : Nat → Option Child
  | 38 => some .endpoint
  | 60 => some .equal
  | 76 => some .find
  | 108 | 142 => some .fits
  | 128 => some .bucket
  | 154 | 176 => some .count
  | 204 => some .zero
  | 256 | 272 | 286 | 318 => some .copy
  | _ => none

def stack (s : Machine) : Region := ⟨stackPointer s - 256#64, 256⟩
def localStack (s : Machine) : Region := ⟨stackPointer s - 144#64, 144⟩
def savedSlot (s : Machine) (i : Nat) : Address := (localStack s).base + BitVec.ofNat 64 (8 * i)
def endpointBuffer (s : Machine) : Region := ⟨(localStack s).base + 112#64, 32⟩

-- The compressed RET occupies the first half of the final four-byte fetch.
def callerCode (base : Address) : Region := ⟨base, 356⟩

def childCode (base : Address) (child : Child) : Region :=
  let pc := childPC base child
  match child with
  | .endpoint => Discv5.ENREndpoint.RISCV64.code pc
  | .equal => ⟨pc, Discv5.Model.ByteEqual.RISCV64.executableExtent⟩
  | .find => Discv5.NodeFind.RISCV64.callerCode pc
  | .fits => Discv5.IPFits.RISCV64.callerCode pc
  | .bucket => Discv5.Bucket.RISCV64.callerCode pc
  | .count => ⟨pc, Discv5.Model.NodeCount.RISCV64.executableExtent⟩
  | .zero => Discv5.Zero.RISCV64.code pc
  | .copy => Discv5.Copy.RISCV64.codeRegion pc

def childBytes : Child → List (BitVec 8)
  | .endpoint => Discv5.ENREndpoint.RISCV64.imageBytes
  | .equal => Discv5.Model.ByteEqual.RISCV64.linkedBytes
  | .find => Discv5.NodeFind.Image.riscv64.map UInt8.toBitVec
  | .fits => Discv5.IPFits.Image.riscv64.map UInt8.toBitVec
  | .bucket => Discv5.Bucket.RISCV64.image.map UInt8.toBitVec
  | .count => Discv5.Model.NodeCount.RISCV64.linkedBytes
  | .zero => Discv5.Zero.RISCV64.image
  | .copy => Discv5.Copy.RISCV64.imageBytes

def logCode (base : Address) : Region := Discv5.Bucket.RISCV64.calleeCode (childPC base .bucket)
def lanCode (base : Address) : Region := Discv5.IPFits.RISCV64.lanCode (childPC base .fits)
def prefixCode (base : Address) : Region := Discv5.IPFits.RISCV64.prefixCode (childPC base .fits)

def codeRegions (base : Address) : List Region :=
  callerCode base :: logCode base :: lanCode base :: prefixCode base ::
  ([.endpoint, .equal, .find, .fits, .bucket, .count, .zero, .copy] : List Child).map (childCode base)

def scratch (s : Machine) : Region := ⟨scratchBase s, 32⟩
def enrInput (s : Machine) : Region := ⟨enrBase s, 128⟩
def recordHeader (s : Machine) : Region := ⟨recordBase s, 24⟩
def recordPayload (p : Placement) (s : Machine) : Region := ⟨payloadBase p s, recordLength p s⟩
def stateHeader (p : Placement) (s : Machine) : Region := ⟨stateBase p s, 2096⟩
def tableLoan (p : Placement) (s : Machine) : Region := ⟨tableBase p s, 442 * 448⟩
def refreshLoan (p : Placement) (s : Machine) : Region := ⟨stateBase p s + 168#64, 8⟩

def readRegions (p : Placement) (s : Machine) : List Region :=
  [stack s, scratch s, enrInput s, recordHeader s, recordPayload p s, stateHeader p s, tableLoan p s]

def writeRegions (p : Placement) (s : Machine) : List Region := [stack s, tableLoan p s, refreshLoan p s]

def InRegions (regions : List Region) (address : Address) : Prop :=
  ∃ region ∈ regions, region.Contains address

def Loaded (p : Placement) (s : Machine) (base : Address) (bytes : List (BitVec 8)) : Prop :=
  ∀ i < bytes.length, (view p s).byteAt (base + BitVec.ofNat 64 i) = bytes[i]!

end Discv5.NodeAdd.RISCV64
