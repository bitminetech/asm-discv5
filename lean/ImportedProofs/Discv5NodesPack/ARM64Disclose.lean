import ImportedProofs.Discv5NodesPack.ARM64Contract
import ImportedProofs.Discv5NodesPack.Releases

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
variable {K : Input} {c' : Driver l code R K} {other s' t' : State}

theorem release_steps {xs es fs}
    (a : Chain (Audit c initial) xs s es t) (d : Chain (Audit c' other) xs s' fs t')
    (pub : ∀ n g, (.emit n g) ∈ xs → SendMessage.PublicChoice (feed I R n) (feed K R n)) :
    Releases l (xs.filterMap (emission I R)) (xs.filterMap (emission K R))
      s.mem s'.mem t.mem t'.mem := by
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
          have left := (links.send.reference l (feed I R n) g (loan l code) (c n) u en _ _ body).1
          have right := (links.send.reference l (feed K R n) g (loan l code) (c' n) u' en' _ _ body').1
          exact .send same same' left right
            (SendMessage.disclose (pub n g (by simp)) left right) later

theorem release_all (same : Comparable flag c c' initial other)
    (h : Entry c initial flag) (h' : Entry c' other flag)
    {es fs} (a : Execution c initial flag es t) (d : Execution c' other flag fs t') :
    Releases l (orders flag R I) (orders flag R K)
      initial.mem other.mem t.mem t'.mem := by
  rw [← script_order h.origin.data.data.ready,← script_order h.origin.data.data.ready]
  exact release_steps (h.complete.2 _ _ a).1 (h'.complete.2 _ _ d).1
    (fun n g mem => (same.choices n g mem).1)

end Discv5.NodesPack.ARM64
