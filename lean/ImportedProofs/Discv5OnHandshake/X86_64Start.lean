import ImportedProofs.Discv5OnHandshake.X86_64LocalWrite
import ImportedProofs.Discv5OnHandshake.X86_64Back

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP saveDepth saves_inside packet_stack PacketData)
open Crypto.X86_64 (byteView)

private theorem view_eq {m n : Mem} {q : Address} (h : m.read q = n.read q) :
    (byteView m).read8 q = (byteView n).read8 q := h

def beginTrace (s : Cpu) := prologueTrace s 6 ++ [observe (afterPush s 6) (instructionAt ⟨6,by decide⟩)]

theorem begin_handshake {s : Cpu} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .x86_64) (origin : s.regs.rsp = l.sp)
    (entry : SaveEntry s)
    (arg : s.regs.rdi = l.scratch.base) :
    let t := frameState s
    Replay s.rip (continuation s) s (beginTrace s) t ∧
    Cursor s (7) t ∧ t.regs.rsp = resumeSP l ∧
    t.regs.rdi = l.scratch.base ∧ Intact l (byteView s.mem) (byteView t.mem) := by
  have top : (stack s).base = resumeSP l := by
    rw [stack,origin,resumeSP,saveDepth,arch]
  have sub (q : Address) (h : (stack s).Contains q) : l.stack.Contains q := by
    apply (saves_inside v).2
    change (stack s).base.toNat ≤ q.toNat ∧ q.toNat < (stack s).base.toNat + 56 at h
    rw [top] at h
    change (resumeSP l).toNat ≤ q.toNat ∧ q.toNat < (resumeSP l).toNat + (saveDepth l + l.linkBytes)
    have size : saveDepth l = 56 := by rw [saveDepth,arch]
    omega
  obtain ⟨pc,ptr,mem,live,work,_⟩ := setup_cursor s
  refine ⟨setup entry,⟨pc,live.trans entry.running,?_⟩,ptr.trans top,work.trans arg,?_⟩
  · exact afterPush_image entry 6 (by decide)
  · intro q h
    rw [mem]
    exact view_eq (spills_outside entry 6 (by decide) (fun st => packet_stack v h (sub _ st)))

end Discv5.OnHandshake.X86_64
