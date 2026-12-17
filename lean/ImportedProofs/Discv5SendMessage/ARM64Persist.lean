import ImportedProofs.Discv5SendMessage.ARM64Enqueue

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

def updated (base : Address) (l : Layout) (i : Input) (j : Nat) (s : State) :=
  stampUpdate base (l.slot j).base i.now
    (sequenceUpdate base (l.slot j).base (i.sessions j).counter s)

theorem update_live (base : Address) (live : Live s l)
    (slot : s.readReg64 (.gpr 21) = (l.slot j).base) (i : Input) :
    let t := updated base l i j s
    Live t l ∧ t.readReg64 (.gpr 21) = (l.slot j).base := by
  exact ⟨⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩,slot⟩

theorem setup_probe {initial : State}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (live : Live s l)
    (entry : SaveEntry initial) (cur : Cursor initial 56 s)
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (grant : ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (l.probeData.base+BitVec.ofNat 64 off) 8 = true) :
    let t := probeHeader initial.pc l.scratch.base s
    Replay initial.pc (continuation initial) s (probeHeaderTrace initial.pc l.scratch.base) t ∧
    Cursor initial 64 t ∧ Live t l ∧
    t.readReg64 (.gpr 24) = l.probeData.base ∧
    ScratchOnly l s.mem t.mem 13096 24 ∧ ProbeWords t.mem l ∧
    Preserved l code s.mem t.mem := by
  have effect := probe_effect (s := s) initial.pc l.scratch.base
    (field_header (off := 13096) v (by decide) code)
  obtain ⟨scratch,kept⟩ := header_write (off := 13096) v sep (by decide) (by decide) effect
  have outside := header_outside (off := 13096) v sep (by decide)
  obtain ⟨path,dest⟩ := probe_header entry cur live.work grant
    (fun k hk z hz h => outside k hk z hz (image _ h))
  refine ⟨path,dest,?_,rfl,scratch,⟨effect.data.size,effect.data.offset,effect.data.length⟩,kept⟩
  exact ⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩

end Discv5.SendMessage.ARM64
