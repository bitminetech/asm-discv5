import ImportedProofs.Secp256k1Sign.WhoNonceKeepX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view)
open Discv5.RecordBuild.X86_64 (parent_append)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 52000
set_option maxHeartbeats 3600000

variable {l : LinkLayout} {a b : Authority} {s t u z : Cpu} {i k : Input}
    {xs : List RequestFind.X86_64.Access}

variable {j : Nat}
open private put_marker from ImportedProofs.Secp256k1Sign.WhoPacketX86_64

theorem resend_events (s : Cpu) (ok : s.ms = none) :
    parentTrace resendArgs s =
      [(s.rip,⟨.mov .b (.mem (fromReg .rbx 124)) (.imm 2),4⟩,[⟨true,s.regs.rbx + 0#64 + 124,1⟩]),
       (s.rip+4,⟨.mov .q (.reg .rax) (.mem (fromReg .r15 24)),4⟩,[⟨false,s.regs.r15 + 0#64 + 24,8⟩]),
       (s.rip+4+4,⟨.bin .add .q (.reg .rax) (.imm 1000),6⟩,[]),
       (s.rip+4+4+6,⟨.mov .q (.mem (fromReg .rbx 128)) (.reg .rax),7⟩,[⟨true,s.regs.rbx + 0#64 + 128,8⟩]),
       (s.rip+4+4+6+7,move .rdi .r15,[]),
       (s.rip+4+4+6+7+3,move .rsi .rbx,[])] := by
  rw [resendArgs,parentTrace,put_marker _ ok,
    parentTrace,step_mov_reg_mem .q .rax _ (by exact ok) rfl,
    parentTrace,step_add_reg_op .q .rax false (.imm 1000) (by exact ok) rfl,
    parentTrace,step_mov_mem_reg .q _ .rax (by exact ok) rfl,
    parentTrace,move_effect _ .rdi .r15 (by exact ok),
    parentTrace,move_effect _ .rsi .rbx (by exact ok)]
  rfl

theorem Sending.stamp_events (x : Sending s i j t) (y : Sending u k j z)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : SearchPublic i k)
    (pos : t.rip = s.rip + 561) (pos' : z.rip = u.rip + 561)
    (l : LinkLayout) :
    invokeEvents l .resend t = invokeEvents l .resend z := by
  have dst : request i j = request k j := by
    unfold request RequestDispatch.record SendMessage.Layout.atOffset SendMessage.Layout.stateArea
    rw [pub.state]
  obtain ⟨ip,_,_,_,stack,_⟩ := prepare_resend t x.live
  obtain ⟨jp,_,_,_,top,_⟩ := prepare_resend z y.live
  rw [invokeEvents,invokeEvents,resend_decoded,resend_events _ x.live,resend_events _ y.live,
    call_events,call_events,ip,jp,
    show (execute resendArgs t).regs.rsp = t.regs.rsp from stack,
    show (execute resendArgs z).regs.rsp = z.regs.rsp from top,
    pos,pos',x.stack,y.stack,x.work,y.work,x.slot,y.slot,dst,pub.context,pc,sp]

end Discv5.OnWhoareyou.X86_64
