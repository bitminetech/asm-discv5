import ImportedProofs.Secp256k1Sign.WhoSearchX86_64
import ImportedProofs.Secp256k1Sign.WhoBeginX86_64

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

theorem draw_events (l : LinkLayout) (s : Cpu) (live : s.ms = none) :
    parentTrace (block l (.args .drawKey)) s =
      [(s.rip,⟨.mov .q (.reg .rbp) (.mem (fromReg .r15 8)),4⟩,[⟨false,s.regs.r15 + 8,8⟩]),
       (s.rip + 4,⟨.lea .q .r14 (fromReg .r15 688),7⟩,[]),
       (s.rip + 4 + 7,move .rdi .rbp,[]),
       (s.rip + 4 + 7 + 3,⟨.lea .q .rsi (fromReg .r15 13096),7⟩,[]),
       (s.rip + 4 + 7 + 3 + 7,⟨.mov .d (.reg .rdx) (.imm 32),5⟩,[])] := by
  change parentTrace (drawArgs .key) s = _
  rw [drawArgs,parentTrace,step_mov_reg_mem .q .rbp _ live rfl,parentTrace,
    step_lea .q .r14 _ (by exact live) rfl,parentTrace,move_effect _ .rdi .rbp (by exact live),
    parentTrace,step_lea .q .rsi _ (by exact live) rfl,
    show s.regs.r15 + 8 = s.regs.r15 + 0#64 + 8 from by rw [BitVec.add_zero]]
  rfl

theorem point_events (l : LinkLayout) (s : Cpu) (live : s.ms = none) :
    parentTrace (block l (.args .publicKey)) s =
      [(s.rip,⟨.lea .q .rdi (fromReg .r15 13096),7⟩,[]),
       (s.rip + 7,⟨.lea .q .rsi (fromReg .r15 13128),7⟩,[])] := by
  rw [public_decoded,publicArgs,parentTrace,step_lea .q .rdi _ live rfl]
  rfl

theorem key_events (l : LinkLayout) (s : Cpu) (live : s.ms = none) :
    parentTrace (block l (.test .key)) s =
      [(s.rip,checkStatus,[]),(s.rip + 3,⟨.jcc .ne 483,6⟩,[])] := by
  change parentTrace [checkStatus,⟨.jcc .ne 483,6⟩] s = _
  rw [parentTrace,checkStatus,step_test_reg_reg .q .rax .rax live]
  rfl

def invokeEvents (l : LinkLayout) (e : Edge) (s : Cpu) :=
  [parentTrace (block l (.args e)) s,
    parentTrace (block l (.call e)) (execute (block l (.args e)) s)]

theorem draw_same (l : LinkLayout) (a : Gate s i t) (b : Gate u k z)
    (pub : SearchPublic i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) :
    invokeEvents l .drawKey t = invokeEvents l .drawKey z := by
  have x := draw_key t a.live
  have y := draw_key z b.live
  have stack (v : Cpu) (live : v.ms = none) :
      (execute (drawArgs .key) v).regs.rsp = v.regs.rsp := (draw_key v live).2.2.2.2.1
  rw [invokeEvents,invokeEvents,draw_events _ _ a.live,draw_events _ _ b.live,
    show block l (.args .drawKey) = drawArgs .key from rfl,call_events,call_events,
    x.1,y.1,stack t a.live,stack z b.live,a.pc,b.pc,a.sp,b.sp,a.work,b.work,pc,sp,pub.context,pub.waiting_eq]

end Discv5.OnWhoareyou.X86_64
