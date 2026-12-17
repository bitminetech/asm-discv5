import ImportedProofs.Discv5RequestDispatch.Sent
import ImportedProofs.Discv5RequestDispatch.RISCV64Send

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

variable {image : Address → Prop} {c : SendMessage.RISCV64.Context p l i (Reply.loan l image)}

theorem send_total (en : SendMessage.RISCV64.Interface c s) :
    (∃ es t, SendMessage.RISCV64.Execution c s es t) ∧
    ∀ es t, SendMessage.RISCV64.Execution c s es t →
      (es.map SendMessage.RISCV64.Event.steps).sum ≤ SendMessage.RISCV64.instructionBound c s :=
  RISCV64.discv5_send_message.equal.termination p l i _ c s en

theorem send_effect {es} (g : Space l i image) (data : Payload l i (ramView p s))
    (en : SendMessage.RISCV64.Interface c s) (run : SendMessage.RISCV64.Execution c s es t) :
    SendMessage.RISCV64.Returned l s t ∧ Sent l i image (ramView p s) (ramView p t) ∧
    SendMessage.RISCV64.Protected c s es ∧ SendMessage.RISCV64.RaceFree c s t es := by
  obtain ⟨text,frame⟩ := SendMessage.RISCV64.private_frame en.call run
  have out := RISCV64.discv5_send_message.equal.reference p l i _ c s en es t run
  exact ⟨RISCV64.discv5_send_message.equal.abi p l i _ c s en es t run,sent g data out text frame,
    RISCV64.discv5_send_message.equal.memorySafety.2 p l i _ c s en es t run,
    RISCV64.discv5_send_message.equal.concurrency p l i _ c s en es t run⟩

end Discv5.RequestDispatch.RISCV64
