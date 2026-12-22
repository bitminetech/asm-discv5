import ImportedProofs.Discv5RequestsResend.ARM64Clock
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem refresh_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.stored j) s) (guard : Guard initial s)
    (host : (s.mem.canRead (l.scratch.base+24) 8 = true ∧ s.mem.canWrite ((record l j.val).base+128) 8 = true)) :
    Total (Step c) (Audit c) (.body (.refresh j)) s (Inv l i a code initial (.next j)) := by
  obtain ⟨h,r,u,selected,receipt⟩ := w
  obtain ⟨path,patch,pins⟩ := h.deadline (now := ((issue l initial.mem a i j).input).now) o guard host receipt.next.now
  have edit := patch.change o.space (by decide) (by decide)
  have same := (edit.protected o.space (inside_table o.space.valid j.isLt)).queue
  have source := selected.source o
  have area : Space l ((issue l initial.mem a i j).input) code := selected.round.scan.space.packet source.2.valid
  exact local_step path (fun q => SendMessage.ARM64.word_perm s.mem _ _ q) same ⟨pins,selected.round.emit selected.chosen (RequestsResend.update area receipt patch)⟩


end Discv5.RequestsResend.ARM64
