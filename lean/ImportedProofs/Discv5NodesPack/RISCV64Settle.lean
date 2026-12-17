import ImportedProofs.Discv5NodesPack.RISCV64Compare
import ImportedProofs.Discv5NodesPack.Order

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {c : Driver p l code R I}

theorem settle {xs es} (run : Chain (Audit base c initial) xs s es t) :
    Settlement l (xs.filterMap (emission I R)) (ramView p s) (ramView p t) := by
  induction run with
  | nil => exact .done (fun _ _ => rfl)
  | cons one rest ih =>
    cases one with
    | body same => exact ih.prepend same
    | inspect _ same => exact ih.prepend same
    | @send _ u _ n g ys same en _ _ body =>
      obtain ⟨out,enc⟩ := links.send.reference p (childPC base .send) l (feed I R n) g (loan l code) (c n) u en _ _ body
      have acc := (links.send.effects p (childPC base .send) l (feed I R n) g (loan l code) (c n) u en _ _ body).1
      exact .next same enc out acc ih

theorem Entry.settled (h : Entry base c initial flag) {es} (run : Execution base c initial flag es t) :
    Settlement l (orders flag R I) (ramView p initial) (ramView p t) := by
  rw [← script_order h.origin.data.data.ready]
  exact settle (h.complete.2 _ _ run).1

theorem Entry.countOnly (h : Entry base c initial flag) {es} (run : Execution base c initial flag es t) (off : flag = 0) :
    Unchanged l (ramView p initial) (ramView p t) := by
  have out := h.settled run
  rw [orders,if_pos off] at out
  cases out with
  | done same => exact same

end Discv5.NodesPack.RISCV64
