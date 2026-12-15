import Proofs.Discv5ShellReceiveMacOSX86AmbientSegment
import Proofs.Discv5ShellReceiveMacOSX86SingleOutput
import Proofs.Discv5ShellNowX86_64MacOSPreserved

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

set_option linter.unusedSimpArgs false

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
  {base stop : Val} {tr : List Access}

theorem clock_instruction (s : Cpu) (live : s.ms = none) (instr : Instr) (bytes : List UInt8)
    (dec : Discv5.ShellNow.X86_64.MacOS.decode bytes = some instr) :
    Ambient s (step instr s) := by
  have ok : (localForm? instr.op).isSome = true := by
    unfold Discv5.ShellNow.X86_64.MacOS.decode at dec
    split at dec <;> cases dec <;> rfl
  obtain ⟨⟨form⟩,_⟩ := Option.isSome_iff_exists.mp ok
  exact ambient_local _ _ form live

theorem clock_ambient {api : Val} {c : ClockReply} {trace : Clock.Trace}
    (run : Clock.Run api stop c s trace u) : Ambient s u := by
  induction run with
  | done => exact .refl _
  | instruction i live _ _ fetched retired _ ih =>
    subst_vars
    exact (clock_instruction _ live i _ fetched).trans ih
  | clock _ _ _ _ _ ih =>
    exact Ambient.trans (Discv5.ShellNow.X86_64.MacOS.completion_untouched c _).2 ih

theorem endpoint_instruction (s : Cpu) (live : s.ms = none) (instr : Instr) (bytes : List UInt8)
    (dec : Discv5.ShellEndpoint.X86_64.decode bytes = some instr) :
    Ambient s (step instr s) := by
  unfold Discv5.ShellEndpoint.X86_64.decode at dec
  split at dec <;> cases dec
  all_goals
    try exact ambient_local _ _ (show LocalForm _ from by constructor) live
  all_goals
    simp [Ambient,step,live,Cpu.stopped,wellFormed2,Operand.isMem,Operand.locked,
      Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,
      Cpu.writeMem,Cpu.undefBit,Oracle.draw,Regs.set,Regs.get,Value.writeView,Value.trunc,Size.mask,
      Cpu.setRipChecked,Cpu.halt,Discv5.ShellSockaddr.X86_64.memory]
    <;> (repeat first | (split <;> simp_all [Cpu.halt,Cpu.setRipChecked]) | rfl)

theorem endpoint_ambient (run : Discv5.ShellEndpoint.X86_64.Completed .macos base stop s tr u) :
    Ambient s u := by
  induction run with
  | returned => exact .refl _
  | @next before final instr tail live away fetched suffix ih =>
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · exact (endpoint_instruction before live instr _ fetched).trans ih
    · cases fetched

end Discv5.ShellReceive.MacOS.X86_64
