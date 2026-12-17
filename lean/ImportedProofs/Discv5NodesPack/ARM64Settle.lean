import ImportedProofs.Discv5NodesPack.ARM64Compare
import ImportedProofs.Discv5NodesPack.Order

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}

theorem settle {xs es} (run : Chain (Audit c initial) xs s es t) :
    Settlement l (xs.filterMap (emission I R)) s.mem t.mem := by
  induction run with
  | nil => exact .done (fun _ _ => rfl)
  | cons one rest ih =>
    cases one with
    | body same => exact ih.prepend same
    | inspect _ same => exact ih.prepend same
    | @send _ u _ n g ys same en _ _ body =>
      obtain ⟨out,enc⟩ := links.send.reference l (feed I R n) g (loan l code) (c n) u en _ _ body
      have acc := (links.send.effects l (feed I R n) g (loan l code) (c n) u en _ _ body).1
      exact .next same enc out acc ih

theorem Entry.settled (h : Entry c initial flag) {es} (run : Execution c initial flag es t) :
    Settlement l (orders flag R I) initial.mem t.mem := by
  rw [← script_order h.origin.data.data.ready]
  exact settle (h.complete.2 _ _ run).1

theorem Entry.countOnly (h : Entry c initial flag) {es} (run : Execution c initial flag es t) (off : flag = 0) :
    Unchanged l initial.mem t.mem := by
  have out := h.settled run
  rw [orders,if_pos off] at out
  cases out with
  | done same => exact same

end Discv5.NodesPack.ARM64
