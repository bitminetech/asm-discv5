import ImportedProofs.Discv5RequestsResend.X86_64Clock
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem refresh_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.stored j) s) (guard : Guard initial s)
    (host : True) :
    Total (Step c) (Audit auth c) (.body (.refresh j)) s (Inv l i a code initial (.next j)) := by
  obtain ⟨h,r,u,selected,receipt⟩ := w
  obtain ⟨path,patch,pins⟩ := h.deadline (now := ((issue l (byteView initial.mem) a i j).input).now) o guard host receipt.next.now
  have edit := patch.change o.space (by decide) (by decide)
  have same := (edit.protected o.space (inside_table o.space.valid j.isLt)).queue
  have source := selected.source o
  have area : Space l ((issue l (byteView initial.mem) a i j).input) code := selected.round.scan.space.packet source.2.valid
  exact local_step path same ⟨pins,selected.round.emit selected.chosen (RequestsResend.update area receipt patch)⟩


end Discv5.RequestsResend.X86_64
