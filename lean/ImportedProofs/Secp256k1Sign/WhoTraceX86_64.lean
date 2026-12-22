import ImportedProofs.Secp256k1Sign.WhoArrivalX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeSpanX86_64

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

theorem call_events (l : LinkLayout) (e : Edge) (s : Cpu) :
    parentTrace (block l (.call e)) s =
      [(s.rip,callInstruction l e,[⟨true,s.regs.rsp - 8,8⟩])] := rfl

theorem argument_events (s : Cpu) (live : s.ms = none) :
    parentTrace arguments s =
      [(s.rip,move .r15 .rdi,[]),(s.rip + 3,⟨.lea .q .rsi (fromReg .r15 152),7⟩,[])] := by
  rw [arguments,parentTrace,move_effect _ .r15 .rdi live]
  rfl

theorem prepare_same (l : LinkLayout) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (ls : s.ms = none) (lu : u.ms = none) :
    parentTrace (block l (.args .findRequest)) s = parentTrace (block l (.args .findRequest)) u := by
  have shape : (callerEnter 8 4).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  have x := entered_caller_state s 8 4
  have y := entered_caller_state u 8 4
  rw [open_decoded,prepare,parent_append,parent_append,parent_events shape,parent_events shape,
    stack_view _ ls,stack_view _ lu,caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lu,
    argument_events _ (x.1.trans ls),argument_events _ (y.1.trans lu),x.2.1,y.2.1,pc,sp]

theorem found_events (l : LinkLayout) (s : Cpu) (live : s.ms = none) :
    parentTrace (block l (.test .found)) s =
      [(s.rip,checkStatus,[]),(s.rip + 3,⟨.jcc .e 555,6⟩,[])] := by
  change parentTrace [checkStatus,⟨.jcc .e 555,6⟩] s = _
  rw [parentTrace,checkStatus,step_test_reg_reg .q .rax .rax live]
  rfl

theorem pending_events (l : LinkLayout) (s : Cpu) (live : s.ms = none) :
    parentTrace (block l (.test .pending)) s =
      [(s.rip,move .rbx .rax,[]),(s.rip + 3,compareMarker,[⟨false,s.regs.rax + 124,1⟩]),
        (s.rip + 3 + 4,⟨.jcc .ne 542,6⟩,[])] := by
  rw [pending_decoded,pendingTest,parentTrace,move_effect _ .rbx .rax live,parentTrace,
    compare_effect _ (by exact live)]
  have same : s.regs.rax + 0#64 + 124 = s.regs.rax + 124 := by rw [BitVec.add_zero]
  rw [← same]
  rfl

theorem observed (l : LinkLayout) (b : Block) (s : Cpu) :
    (block l b).all (fun op => (Image.parent.observes s op).isSome) = true := by
  cases b with
  | args e => cases e <;> rfl
  | test e => cases e <;> rfl
  | call e => rfl
  | exit => rfl

end Discv5.OnWhoareyou.X86_64
