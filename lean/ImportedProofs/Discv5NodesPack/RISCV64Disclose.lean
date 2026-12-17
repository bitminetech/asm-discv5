import ImportedProofs.Discv5NodesPack.RISCV64Contract
import ImportedProofs.Discv5NodesPack.Releases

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
variable {K : Input} {c' : Driver p l code R K} {other s' t' : Machine}

theorem release_steps {xs es fs}
    (a : Chain (Audit base c initial) xs s es t) (d : Chain (Audit base c' other) xs s' fs t')
    (pub : ∀ n g, (.emit n g) ∈ xs → SendMessage.PublicChoice (feed I R n) (feed K R n)) :
    Releases l (xs.filterMap (emission I R)) (xs.filterMap (emission K R))
      (ramView p s) (ramView p s') (ramView p t) (ramView p t') := by
  induction a generalizing fs s' t' with
  | nil =>
    cases d
    exact .done (fun _ _ => rfl) (fun _ _ => rfl)
  | cons one rest ih =>
    cases d with
    | cons first tail =>
      have later := ih tail (fun n g mem => pub n g (List.mem_cons_of_mem _ mem))
      cases one with
      | body same =>
        cases first with
        | body same' => exact later.prepend same same'
      | inspect _ same =>
        cases first with
        | inspect _ same' => exact later.prepend same same'
      | @send _ u _ n g _ same en _ _ body =>
        cases first with
        | @send _ u' _ _ _ _ same' en' _ _ body' =>
          have left := (links.send.reference p (childPC base .send) l (feed I R n) g (loan l code) (c n) u en _ _ body).1
          have right := (links.send.reference p (childPC base .send) l (feed K R n) g (loan l code) (c' n) u' en' _ _ body').1
          exact .send same same' left right
            (SendMessage.disclose (pub n g (by simp)) left right) later

theorem release_all (same : Comparable flag c c' initial other)
    (h : Entry base c initial flag) (h' : Entry base c' other flag)
    {es fs} (a : Execution base c initial flag es t) (d : Execution base c' other flag fs t') :
    Releases l (orders flag R I) (orders flag R K)
      (ramView p initial) (ramView p other) (ramView p t) (ramView p t') := by
  rw [← script_order h.origin.data.data.ready,← script_order h.origin.data.data.ready]
  exact release_steps (h.complete.2 _ _ a).1 (h'.complete.2 _ _ d).1
    (fun n g mem => (same.choices n g mem).1)

end Discv5.NodesPack.RISCV64
