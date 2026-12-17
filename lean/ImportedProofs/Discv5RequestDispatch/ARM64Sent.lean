import ImportedProofs.Discv5RequestDispatch.Sent
import ImportedProofs.Discv5RequestDispatch.ARM64Send

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}

variable {image : Address → Prop} {c : SendMessage.ARM64.Context l i (Reply.loan l image)}

theorem send_total (en : SendMessage.ARM64.Interface c s) :
    (∃ es t, SendMessage.ARM64.Execution c s es t) ∧
    ∀ es t, SendMessage.ARM64.Execution c s es t →
      (es.map SendMessage.ARM64.Event.steps).sum ≤ SendMessage.ARM64.instructionBound c s :=
  ARM64.discv5_send_message.equal.termination l i _ c s en

theorem send_effect {es} (g : Space l i image) (data : Payload l i s.mem)
    (en : SendMessage.ARM64.Interface c s) (run : SendMessage.ARM64.Execution c s es t) :
    SendMessage.ARM64.Returned l s t ∧ Sent l i image s.mem t.mem ∧
    SendMessage.ARM64.Protected c s es ∧ SendMessage.ARM64.RaceFree c s t es := by
  obtain ⟨text,frame⟩ := SendMessage.ARM64.private_frame en.call run
  have out := ARM64.discv5_send_message.equal.reference l i _ c s en es t run
  exact ⟨ARM64.discv5_send_message.equal.abi l i _ c s en es t run,sent g data out text frame,
    ARM64.discv5_send_message.equal.memorySafety.2 l i _ c s en es t run,
    ARM64.discv5_send_message.equal.concurrency l i _ c s en es t run⟩

end Discv5.RequestDispatch.ARM64
