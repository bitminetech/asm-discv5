import ImportedProofs.Discv5PacketEncode.ARM64Preflight
import Proofs.Discv5PacketEncodeARM64Entry

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Bucket.ARM64 (pushed continuation slot stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : State} {targets : Children} {calls : CallWords}

def initialArgs (s : State) (i : Input) :=
  inputs (pushed s 6) i.flag.toBitVec

def checkedState (l : Layout) (s : State) (i : Input) :=
  preflightState s.pc (initialArgs s i) l.recordCount
    (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)

def checkTrace (targets : Children) (l : Layout) (s : State) (i : Input) :=
  entryTrace s targets i.flag.toBitVec ++
    preflightTrace s.pc (initialArgs s i) l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)

theorem entry_contract (valid : l.Valid i) (entry : SaveEntry targets calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)) :
    let t := checkedState l s i
    let result := l.statusChoice i
    Path s.pc calls s (checkTrace targets l s i) t ∧
    Cursor s.pc calls (result.select 148 148 43) t ∧
    result.guarantees (t.readReg64 .x0 = 6#64)
      (t.readReg64 .x0 = 1#64) (WriteReady t) ∧
    l.Correct i result := by
  obtain ⟨first,start,flag,inputsReady⟩ := entry_path entry data
  obtain ⟨path,post⟩ := preflight_contract valid entry.relocations start flag inputsReady
  exact ⟨first.append path,post⟩

end Discv5.PacketEncode.ARM64
