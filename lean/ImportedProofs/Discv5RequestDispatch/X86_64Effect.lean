import ImportedProofs.Discv5RequestDispatch.Effect
import ImportedProofs.Discv5RequestDispatch.X86_64Entry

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

variable {j : Fin 32} {image : Address → Prop}

theorem message_effect {xs} (h : MessageArgs l j s) (g : Space l i image)
    (en : RequestMessage.X86_64.Entry auth s) (run : RequestMessage.X86_64.completed s t xs) :
    Unchanged l image (byteView s.mem) (byteView t.mem) := by
  have safe := X86_64.discv5_request_message.equal.memorySafety auth s t xs en run
  intro q _ free
  have owned {b} (hit : RequestMessage.X86_64.owned s b) : Writes l b := by
    have allowed := g.writes (q := b) h.room
    rw [← h.output_shape] at allowed
    obtain ⟨r,mem,addr⟩ := hit
    exact allowed r mem addr
  exact safe.2 q (fun e => free (owned e))

end Discv5.RequestDispatch.X86_64
