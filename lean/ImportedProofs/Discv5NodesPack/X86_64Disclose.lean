import ImportedProofs.Discv5NodesPack.X86_64Contract
import ImportedProofs.Discv5NodesPack.Releases

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}
variable {K : Input} {c' : Driver l code R K} {other s' t' : Cpu}
variable {auth' : MsgFinish.X86_64.Authority}

theorem release_steps {xs es fs}
    (a : Chain (Audit auth c initial) xs s es t) (d : Chain (Audit auth' c' other) xs s' fs t')
    (pub : ∀ n g, (.emit n g) ∈ xs → SendMessage.PublicChoice (feed I R n) (feed K R n)) :
    Releases l (xs.filterMap (emission I R)) (xs.filterMap (emission K R))
      (byteView s.mem) (byteView s'.mem) (byteView t.mem) (byteView t'.mem) := by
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
          have left := (links.send.reference auth l (feed I R n) g (loan l code) (c n) u en _ _ body).1
          have right := (links.send.reference auth' l (feed K R n) g (loan l code) (c' n) u' en' _ _ body').1
          exact .send same same' left right
            (SendMessage.disclose (pub n g (by simp)) left right) later

theorem release_all (same : Comparable flag c c' initial other)
    (h : Entry auth c initial flag) (h' : Entry auth' c' other flag)
    {es fs} (a : Execution c initial flag es t) (d : Execution c' other flag fs t') :
    Releases l (orders flag R I) (orders flag R K)
      (byteView initial.mem) (byteView other.mem) (byteView t.mem) (byteView t'.mem) := by
  rw [← script_order h.origin.data.data.ready,← script_order h.origin.data.data.ready]
  exact release_steps (h.complete.2 _ _ a).1 (h'.complete.2 _ _ d).1
    (fun n g mem => (same.choices n g mem).1)

end Discv5.NodesPack.X86_64
