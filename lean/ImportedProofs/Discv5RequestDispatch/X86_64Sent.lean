import ImportedProofs.Discv5RequestDispatch.Sent
import ImportedProofs.Discv5RequestDispatch.X86_64Send

namespace Discv5.RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}

variable {image : Address → Prop} {c : SendMessage.X86_64.Context l i (Reply.loan l image)}

theorem send_total (en : SendMessage.X86_64.Interface c s) :
    (∃ es t, SendMessage.X86_64.Execution c s es t) ∧
    ∀ es t, SendMessage.X86_64.Execution c s es t →
      (es.map SendMessage.X86_64.Event.steps).sum ≤ SendMessage.X86_64.instructionBound c s :=
  X86_64.discv5_send_message.equal.termination l i _ c s en

theorem send_effect {es} (g : Space l i image) (data : Payload l i (byteView s.mem))
    (en : SendMessage.X86_64.Interface c s) (run : SendMessage.X86_64.Execution c s es t) :
    SendMessage.X86_64.Returned l s t ∧ Sent l i image (byteView s.mem) (byteView t.mem) ∧
    SendMessage.X86_64.Protected c s es ∧ SendMessage.X86_64.RaceFree c s t es := by
  obtain ⟨text,frame⟩ := SendMessage.X86_64.private_frame en.call run
  have out := X86_64.discv5_send_message.equal.reference l i _ c s en es t run
  exact ⟨X86_64.discv5_send_message.equal.abi l i _ c s en es t run,sent g data out text frame,
    X86_64.discv5_send_message.equal.memorySafety.2 l i _ c s en es t run,
    X86_64.discv5_send_message.equal.concurrency l i _ c s en es t run⟩

end Discv5.RequestDispatch.X86_64
