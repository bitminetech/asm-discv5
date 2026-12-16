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

theorem Writing.port (o : Start l i r code initial) (w : Writing l r code initial 29 (tail r) s)
    (m : ScalarMapping auth (portCall initial.rip r.portWord s) code) :
    Replay initial.rip (continuation initial) s (portEvents initial.rip (sender l) (stack initial).base) (portCall initial.rip r.portWord s) ∧
    Prepared l r code initial 32 (tail r) (portCall initial.rip r.portWord s) ∧
    ScalarArgs l (tail r) r.portWord (portCall initial.rip r.portWord s) ∧
    RLPUInt.X86_64.Entry (scalarAuthority auth) (portCall initial.rip r.portWord s) := by
  have d0 : s.mem.readSize .q (sender l+0#64) = r.portWord := by
    rw [byteView_read64,BitVec.add_zero]
    exact (w.source o).port
  have path := port_call o.entry (w.cursor o) w.endpoint d0 (o.child .scalar)
  rw [w.sp] at path
  have same : CallFrame l code (byteView s.mem) (byteView (portCall initial.rip r.portWord s).mem) := by
    apply call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 32)
    rw [w.sp]; exact o.sp
  have frame := w.frame.trans same.partial
  have stored := same.stored o.space (Nat.le_trans (Nat.le_add_right _ _) (space_port r)) w.stored
  have arg : ScalarArgs l (tail r) r.portWord (portCall initial.rip r.portWord s) := by
    exact ⟨⟨o.arch,(congrArg (fun z => z-8#64) w.sp).trans o.sp,w.live,w.df⟩,w.ptr,rfl⟩
  exact ⟨path,⟨Bucket.X86_64.read_write_word _ _ _,w.work,w.endpoint,w.fixed,frame,stored⟩,arg,
    scalar_entry o.space arg (slice o.space (space_port r)) m⟩

end Discv5.OnPing.X86_64
