import ImportedProofs.Discv5SendMessage.X86_64Enqueue

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

def updated (base : Address) (l : Layout) (i : Input) (j : Nat) (s : Cpu) :=
  stampUpdate base (l.slot j).base i.now
    (sequenceUpdate base (l.slot j).base (i.sessions j).counter s)

theorem update_live (base : Address) (live : Live s l)
    (slot : s.regs.r12 = (l.slot j).base) (i : Input) :
    let t := updated base l i j s
    Live t l ∧ t.regs.r12 = (l.slot j).base := by
  exact ⟨⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩,slot⟩

theorem setup_probe {initial : Cpu}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (live : Live s l)
    (entry : SaveEntry initial) (cur : Cursor initial 54 s)
    (image : ∀ q, (callerCode initial).Contains q → code q) :
    let t := probeHeader initial.rip l.scratch.base s
    Replay initial.rip (continuation initial) s (probeHeaderTrace initial.rip l.scratch.base) t ∧
    Cursor initial 58 t ∧ Live t l ∧
    t.regs.r12 = l.probeData.base ∧
    ScratchOnly l (byteView s.mem) (byteView t.mem) 13096 24 ∧ ProbeWords (byteView t.mem) l ∧
    Preserved l code (byteView s.mem) (byteView t.mem) := by
  have effect := probe_effect (s := s) initial.rip l.scratch.base
    (field_header (off := 13096) v (by decide) code)
  obtain ⟨scratch,kept⟩ := header_write (off := 13096) v sep (by decide) (by decide) effect
  have outside := header_outside (off := 13096) v sep (by decide)
  obtain ⟨path,dest⟩ := probe_header entry cur live.work
    (fun k hk z hz h => outside k hk z hz (image _ h))
  refine ⟨path,dest,?_,rfl,scratch,⟨effect.data.size,effect.data.offset,effect.data.length⟩,kept⟩
  exact ⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩

end Discv5.SendMessage.X86_64
