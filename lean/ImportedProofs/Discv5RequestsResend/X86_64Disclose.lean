import ImportedProofs.Discv5RequestsResend.Releases
import ImportedProofs.Discv5RequestsResend.X86_64Trace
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

variable {i' : Input} {other s' t' : Cpu} {auth' : MsgFinish.X86_64.Authority}
variable {d : Driver l i' a code other}

theorem release_steps {xs es fs}
    (left : Chain (Audit auth c) xs s es t) (right : Chain (Audit auth' d) xs s' fs t')
    (pub : ∀ j, (.send j) ∈ xs → SendMessage.PublicChoice ((issue l (byteView initial.mem) a i j).input) ((issue l (byteView other.mem) a i' j).input)) :
    Releases l code (xs.filterMap (emission l (byteView initial.mem) a i)) (xs.filterMap (emission l (byteView other.mem) a i'))
      (byteView s.mem) (byteView s'.mem) (byteView t.mem) (byteView t'.mem) := by
  induction left generalizing fs s' t' with
  | nil => cases right; exact .done
  | cons one _ ih =>
    cases right with
    | cons first tail =>
      have later := ih tail (fun j mem => pub j (List.mem_cons_of_mem _ mem))
      cases one with
      | body keep =>
        cases first with
        | body keep' => exact .keep keep keep' later
      | node _ _ _ _ keep =>
        cases first with
        | node _ _ _ _ keep' => exact .keep keep keep' later
      | endpoint _ _ _ _ keep =>
        cases first with
        | endpoint _ _ _ _ keep' => exact .keep keep keep' later
      | message _ _ _ _ _ keep =>
        cases first with
        | message _ _ _ _ _ keep' => exact .keep keep keep' later
      | nonce _ _ _ _ _ keep =>
        cases first with
        | nonce _ _ _ _ _ keep' => exact .keep keep keep' later
      | @send _ _ _ j _ _ _ _ _ _ _ out _ _ =>
        cases first with
        | send _ _ _ _ _ _ out' _ _ =>
          exact .send j out out' (SendMessage.disclose (pub j (by simp)) out.result out'.result) later

theorem release_all (same : Comparable c d)
    (h : Entry auth c) (h' : Entry auth' d)
    {es fs} (left : Execution c es t) (right : Execution d fs t') :
    Releases l code (reference (byteView initial.mem) l i (record l a.val).base)
      (reference (byteView other.mem) l i' (record l a.val).base) (byteView initial.mem) (byteView other.mem) (byteView t.mem) (byteView t'.mem) := by
  have one := (h.complete.2 _ _ left).1
  have two := (h'.complete.2 _ _ right).1
  rw [← same.order] at two
  rw [← script_order l (byteView initial.mem) a i,← script_order l (byteView other.mem) a i',← same.order]
  exact release_steps one two (fun j mem => (same.choices j mem).1)


end Discv5.RequestsResend.X86_64
