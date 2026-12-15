import Proofs.Discv5ShellReceiveMacOSX86TransferFrame

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellEndpoint.X86_64 (Entry Completed Frame outputRegion)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (call_effect)
open Discv5.Baseline (Region)

def senderChild (r : Cpu) := step (instruction LocalCall.endpoint.slot) (senderCallState r)

theorem sender_setup_df (s : Cpu) (live : s.ms = none) :
    (senderCallState s).flags.df = s.flags.df := by
  simp only [senderCallState, senderArguments, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand,
    wellFormed2, Operand.isMem, atStack, testRet, Flags.logic, Flags.fromResult]

theorem sender_link {base : Val} {r : Cpu} (pc : r.rip = pcAt base 154)
    (live : r.ms = none) (exec : canonical (LocalCall.target base .endpoint) = true) :
    let v := senderChild r
    v.rip = LocalCall.target base .endpoint ∧
      Discv5.ShellEndpoint.X86_64.continuation v = LocalCall.link base .endpoint ∧
      v.mem = r.mem.writeSize .q (r.regs.rsp - 8) (LocalCall.link base .endpoint) ∧
      v.regs.rsi = r.regs.r12 + 16 ∧ v.flags.df = r.flags.df := by
  obtain ⟨delta, memory, running, sp, _, arg, _, _⟩ := sender_call_state r live
  have callPC : (senderCallState r).rip = pcAt base LocalCall.endpoint.slot := by
    rw [delta, pc]
    change base + 788#64 + 18#64 = base + 806#64
    simp [BitVec.add_assoc]
  obtain ⟨start, _, ret, _, mem⟩ := local_call .endpoint base _ callPC running exec
  have raw := call_effect _ LocalCall.endpoint.displacement running (by
    rwa [callPC, local_call_target])
  refine ⟨start, ret, ?_, ?_, ?_⟩
  · rw [senderChild, mem, memory, sp]
  · rw [senderChild, (local_call_encoded .endpoint).1, raw]
    exact arg
  · rw [senderChild, (local_call_encoded .endpoint).1, raw]
    exact sender_setup_df _ live

def EndpointSeparate (s : Cpu) (event : Val) : Prop :=
  Excludes s (fun a => ¬ (Region.mk (event + 16) 32).Contains a)

theorem sender_frame {s r t : Cpu} {exports : String → Val} {g : Grants}
    {trace : List Access} (pc : r.rip = pcAt s.rip 154) (live : r.ms = none)
    (exec : canonical (LocalCall.target s.rip .endpoint) = true)
    (entry : Entry .macos g (senderChild r))
    (done : Completed .macos (LocalCall.target s.rip .endpoint) (LocalCall.link s.rip .endpoint)
      (senderChild r) trace t)
    (frame : Frame (senderChild r) t.mem)
    (stable : Stable s exports r.mem)
    (apart : EndpointSeparate s r.regs.r12)
    (link : Excludes s (WordApart (r.regs.rsp - 8))) :
    Stable s exports t.mem ∧ t.flags.df = r.flags.df := by
  obtain ⟨start, ret, memory, pointer, df⟩ := sender_link pc live exec
  have finished : Completed .macos (senderChild r).rip
      (Discv5.ShellEndpoint.X86_64.continuation (senderChild r)) (senderChild r) trace t := by
    rwa [start, ret]
  have eff := _root_.X86_64.MacOS.discv5_shell_endpoint.equal.effects g _ t trace entry finished
  have saved : Stable s exports (senderChild r).mem := by
    rw [memory]
    exact stable.preserved link (fun _ h => h.read _ _)
  refine ⟨saved.preserved apart ?_, eff.1.trans df⟩
  intro a ha
  apply frame
  unfold outputRegion Discv5.ShellEndpoint.X86_64.output
  rw [pointer]
  exact ha

end Discv5.ShellReceive.MacOS.X86_64
