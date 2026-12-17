import ImportedProofs.Discv5RequestDispatch.Effect
import ImportedProofs.Discv5RequestDispatch.ARM64Entry

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}

variable {j : Fin 32} {image : Address → Prop}

theorem message_effect {xs} (h : MessageArgs l j s) (g : Space l i image)
    (en : RequestMessage.ARM64.Entry s) (run : RequestMessage.ARM64.completed s t xs) :
    Unchanged l image s.mem t.mem := by
  have safe := ARM64.discv5_request_message.equal.memorySafety s t xs en run
  intro q _ free
  have owned {b} (hit : RequestMessage.ARM64.owned s b) : Writes l b := by
    have allowed := g.writes (q := b) h.room
    rw [← h.output_shape] at allowed
    rcases hit with st|nest|tmp|out
    · exact allowed _ (by simp) st
    · exact allowed _ (by simp) nest
    · exact allowed _ (by simp) tmp
    · exact allowed _ (by simp) out
  apply Crypto.ARM64.Imported.read8_of_cell
  exact safe.2.1 q (fun e => free (owned e))

end Discv5.RequestDispatch.ARM64
