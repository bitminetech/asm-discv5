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

theorem Writing.bytes (o : Start l i r code initial) (w : Writing l r code initial 22 (mid r) s)
    (m : BytesMapping auth (bytesCall initial.rip r.family s) code) :
    Replay initial.rip (continuation initial) s (bytesEvents initial.rip (sender l) (stack initial).base) (bytesCall initial.rip r.family s) ∧
    Prepared l r code initial 29 (mid r) (bytesCall initial.rip r.family s) ∧
    BytesArgs l r (bytesCall initial.rip r.family s) ∧
    RLPBytes.X86_64.Entry (bytesAuthority auth) (bytesCall initial.rip r.family s) := by
  have d0 : s.mem.readSize .q (sender l+8#64) = r.family := by
    rw [byteView_read64]
    exact (w.source o).family
  have path := bytes_call o.entry (w.cursor o) w.endpoint d0 (o.child .bytes)
  rw [w.sp] at path
  have same : CallFrame l code (byteView s.mem) (byteView (bytesCall initial.rip r.family s).mem) := by
    apply call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 29)
    rw [w.sp]; exact o.sp
  have frame := w.frame.trans same.partial
  have stored := same.stored o.space (Nat.le_trans (Nat.le_add_right _ _) (space_ip r)) w.stored
  have arg : BytesArgs l r (bytesCall initial.rip r.family s) := by
    refine ⟨⟨o.arch,(congrArg (fun z => z-8#64) w.sp).trans o.sp,w.live,w.df⟩,w.ptr,?_,?_,?_⟩
    · exact congrArg (fun z => z+16#64) w.endpoint
    · change (addressSize r.family).toNat = _
      rw [address_length,addressSize]
      change (if r.family = 4#64 then (4#64) else (16#64)).toNat = _
      split <;> rfl
    · exact o.source.keep (stable o.space o.save frame)
  exact ⟨path,⟨Bucket.X86_64.read_write_word _ _ _,w.work,w.endpoint,w.fixed,frame,stored⟩,arg,
    bytes_entry o.space arg (slice o.space (space_ip r)) m⟩

end Discv5.OnPing.X86_64
