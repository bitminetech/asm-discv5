import ImportedProofs.Secp256k1Sign.RecordChangeBlocksX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxHeartbeats 4500000
set_option maxRecDepth 42000

variable {s t : Cpu}

theorem prepare_public (pc : s.rip = t.rip) (stack : s.regs.rsp = t.regs.rsp)
    (scratch : s.regs.rdi = t.regs.rdi) (live : s.ms = none) (other : t.ms = none) :
    parentTrace prepare s = parentTrace prepare t := by
  have shape : (callerEnter 8 4).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  have args (u : Cpu) : (enteredCaller u 8 4).regs.rdi = u.regs.rdi := by
    change (enteredCaller u 8 4).regs.get .rdi = _
    rw [(entered_caller_state u 8 4).2.2.1,Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi)];rfl
  have a := entered_caller_state s 8 4
  have b := entered_caller_state t 8 4
  have reserve : Crypto.X25519.Mul.X86_64.publicEvents (callerEnter 8 4) s =
      Crypto.X25519.Mul.X86_64.publicEvents (callerEnter 8 4) t := reserve_public pc stack live other
  rw [prepare,parent_append,parent_append,parent_events shape,parent_events shape,
    reserve,caller_enter_execution _ _ _ live,caller_enter_execution _ _ _ other,
    arg_events _ (a.1.trans live),arg_events _ (b.1.trans other),a.2.1,b.2.1,args,args,pc,scratch]

def SameInputs (s t : Cpu) : Block → Prop
  | .enter => s.regs.rdi = t.regs.rdi
  | .select | .entry => s.regs.rbx = t.regs.rbx
  | .increment | .decrement => s.regs.rbp = t.regs.rbp
  | _ => True

theorem block_public (b : Block) (live : s.ms = none) (other : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (same : SameInputs s t b) :
    parentTrace (block b) s = parentTrace (block b) t := by
  cases b with
  | enter => exact prepare_public pc sp same live other
  | exit => exact exit_public pc sp live other
  | call c => rw [block,call_events,call_events,pc,sp]
  | select => rw [block,dispatch_events s live,dispatch_events t other,pc,show s.regs.rbx = t.regs.rbx from same]
  | entry => rw [block,entry_events s live,entry_events t other,pc,show s.regs.rbx = t.regs.rbx from same]
  | endpoint => rw [block,endpoint_events s live,endpoint_events t other,pc]
  | restore => rw [block,restore_events s live,restore_events t other,pc]
  | check | status => rw [block,status_events s _ live,status_events t _ other,pc]
  | increment | decrement =>
    rw [block,adjust_events,adjust_events,pc,show s.regs.rbp = t.regs.rbp from same]
  | join | done | emit | build =>
    rw [block,parentTrace,parentTrace]
    simp only [parentTrace,pc]
    rfl

end Discv5.RecordChange.X86_64
