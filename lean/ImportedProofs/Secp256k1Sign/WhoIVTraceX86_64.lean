import ImportedProofs.Secp256k1Sign.WhoFlagKeepX86_64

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


variable {keys keys' : EthLibIdentity.Networking.Discv5.SessionKeys} {j : Nat}
open private store_imm from ImportedProofs.Secp256k1Sign.WhoDrawX86_64

theorem iv_arg_events (l : LinkLayout) (s : Cpu) (ok : s.ms = none) :
    parentTrace (block l (.args .drawIV)) s =
      [(s.rip,move .r13 .rax,[]),
       (s.rip + 3,⟨.mov .q (.mem (fromReg .r13 104)) (.imm 1),8⟩,[⟨true,s.regs.rax + 104,8⟩]),
       (s.rip + 3 + 8,⟨.mov .q (.mem (fromReg .r12 32)) (.imm 2),9⟩,[⟨true,s.regs.r12 + 32,8⟩]),
       (s.rip + 3 + 8 + 9,move .rdi .rbp,[]),
       (s.rip + 3 + 8 + 9 + 3,⟨.lea .q .rsi (fromReg .r12 0),4⟩,[]),
       (s.rip + 3 + 8 + 9 + 3 + 4,⟨.mov .d (.reg .rdx) (.imm 16),5⟩,[])] := by
  change parentTrace (drawArgs .iv) s = _
  rw [drawArgs,parentTrace,move_effect _ .r13 .rax ok,parentTrace,store_imm _ _ 1 _ (by exact ok) rfl,
    parentTrace,store_imm _ _ 2 _ (by exact ok) rfl,parentTrace,move_effect _ .rdi .rbp (by exact ok),
    parentTrace,step_lea .q .rsi _ (by exact ok) rfl,
    show s.regs.rax + 104 = s.regs.rax + 0#64 + 104 from by rw [BitVec.add_zero],
    show s.regs.r12 + 32 = s.regs.r12 + 0#64 + 32 from by rw [BitVec.add_zero]]
  rfl

theorem AfterPut.iv_events {v w : Cpu} (l : LinkLayout) (a : AfterPut s i j keys v t)
    (b : AfterPut u k j keys' w z) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (pub : CachePublic i k) : invokeEvents l .drawIV t = invokeEvents l .drawIV z := by
  have x := draw_iv t a.active.live
  have y := draw_iv z b.active.live
  have stack (v : Cpu) (live : v.ms = none) :
      (execute (drawArgs .iv) v).regs.rsp = v.regs.rsp := (draw_iv v live).2.2.2.1
  have header : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.work
  rw [invokeEvents,invokeEvents,iv_arg_events _ _ a.active.live,iv_arg_events _ _ b.active.live,
    show block l (.args .drawIV) = drawArgs .iv from rfl,call_events,call_events,
    x.1,y.1,stack t a.active.live,stack z b.active.live,a.pc,b.pc,a.active.stack,b.active.stack,
    a.selected,b.selected,a.active.header,b.active.header,header,pub.chosen,pc,sp]

end Discv5.OnWhoareyou.X86_64
