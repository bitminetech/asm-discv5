import ImportedProofs.Discv5RequestDispatch.Effect
import ImportedProofs.Discv5RequestDispatch.RISCV64Entry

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

variable {j : Fin 32} {image : Address → Prop}

theorem message_effect {xs} (h : MessageArgs l j p base s) (g : Space l i image)
    (en : RequestMessage.RISCV64.Entry p s base) (run : RequestMessage.RISCV64.Completed base s t xs)
    (unique : ∀ a b, Reply.footprint l image a → Reply.footprint l image b → p.physical a = p.physical b → a = b) :
    Unchanged l image (ramView p s) (ramView p t) := by
  have safe := RISCV64.discv5_request_message.equal.memorySafety p s base t xs en run
  intro q area free
  have owned {b} (hit : RequestMessage.RISCV64.inRegion (RequestMessage.RISCV64.owned s) b) : Writes l b := by
    have allowed := g.writes (q := b) h.room
    rw [← h.output_shape] at allowed
    obtain ⟨r,mem,addr⟩ := hit
    exact allowed r mem addr
  have before := safe.2.outside (p.physical q) (by
    rintro ⟨b,hit,eq⟩
    have mem := owned hit
    have same := unique q b area (.inr (.inr (g.inside mem))) eq
    exact free (same.symm ▸ mem))
  exact congrArg (fun v => Option.getD v 0) before

end Discv5.RequestDispatch.RISCV64
