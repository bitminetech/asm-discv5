import ImportedProofs.Discv5PacketEncode.X86_64Preflight
import Proofs.Discv5PacketEncodeX86_64Entry

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Cpu} {targets : Children} {calls : CallWords}

def initialArgs (s : Cpu) (i : Input) :=
  inputs (frameState s) i.flag.toBitVec

def checkedState (l : Layout) (s : Cpu) (i : Input) :=
  preflightState s.rip (initialArgs s i) l.recordCount
    (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)

def checkTrace (l : Layout) (s : Cpu) (i : Input) :=
  entryTrace s i.flag.toBitVec ++
    preflightTrace s.rip (initialArgs s i) l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)

theorem entry_contract (valid : l.Valid i) (entry : SaveEntry targets calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)) :
    let t := checkedState l s i
    let result := l.statusChoice i
    Path s.rip s (checkTrace l s i) t ∧
    Cursor s.rip calls (result.select 146 147 41) t ∧
    result.guarantees (t.rip = sitePC s.rip 146)
      (t.regs.rax = 1#64) (WriteReady t) ∧
    l.Correct i result := by
  obtain ⟨first,start,flag,inputsReady⟩ := entry_path entry data
  obtain ⟨path,post⟩ := preflight_contract valid entry.relocations start flag inputsReady
  exact ⟨first.append path,post⟩

end Discv5.PacketEncode.X86_64
