import ImportedProofs.Discv5OnPing.X86_64Result

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

theorem Writing.sequence (o : Start l i r code initial) (w : Writing l r code initial 18 r.idBytes s)
    (m : ScalarMapping auth (sequenceCall initial.rip l.state r.sequence s) code) :
    Replay initial.rip (continuation initial) s (sequenceEvents initial.rip l.scratch.base l.state (stack initial).base) (sequenceCall initial.rip l.state r.sequence s) ∧
    Prepared l r code initial 22 r.idBytes (sequenceCall initial.rip l.state r.sequence s) ∧
    ScalarArgs l r.idBytes r.sequence (sequenceCall initial.rip l.state r.sequence s) ∧
    RLPUInt.X86_64.Entry (scalarAuthority auth) (sequenceCall initial.rip l.state r.sequence s) := by
  have d0 : s.mem.readSize .q (l.scratch.base+8#64) = l.state := by
    rw [byteView_read64]
    exact (w.input o).state
  have d1 : s.mem.readSize .q (l.state+104#64) = r.sequence := by
    rw [byteView_read64]
    exact (w.source o).sequence
  have path := sequence_call o.entry (w.cursor o) w.work d0 d1 (o.child .scalar)
  rw [w.sp] at path
  have same : CallFrame l code (byteView s.mem) (byteView (sequenceCall initial.rip l.state r.sequence s).mem) := by
    apply call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 22)
    rw [w.sp]; exact o.sp
  have frame := w.frame.trans same.partial
  have stored := same.stored o.space (Nat.le_trans (Nat.le_add_right _ _) (space_seq r)) w.stored
  have arg : ScalarArgs l r.idBytes r.sequence (sequenceCall initial.rip l.state r.sequence s) := by
    exact ⟨⟨o.arch,(congrArg (fun z => z-8#64) w.sp).trans o.sp,w.live,w.df⟩,w.ptr,rfl⟩
  exact ⟨path,⟨Bucket.X86_64.read_write_word _ _ _,w.work,w.endpoint,w.fixed,frame,stored⟩,arg,
    scalar_entry o.space arg (slice o.space (space_seq r)) m⟩

end Discv5.OnPing.X86_64
