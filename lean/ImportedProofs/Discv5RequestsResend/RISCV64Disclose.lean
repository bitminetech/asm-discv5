import ImportedProofs.Discv5RequestsResend.Releases
import ImportedProofs.Discv5RequestsResend.RISCV64Trace
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

variable {i' : Input} {other s' t' : Machine}
variable {d : Driver p base l i' a code other}

theorem release_steps {xs es fs}
    (left : Chain (Audit c) xs s es t) (right : Chain (Audit d) xs s' fs t')
    (pub : ∀ j, (.send j) ∈ xs → SendMessage.PublicChoice ((issue l (ramView p initial) a i j).input) ((issue l (ramView p other) a i' j).input)) :
    Releases l code (xs.filterMap (emission l (ramView p initial) a i)) (xs.filterMap (emission l (ramView p other) a i'))
      (ramView p s) (ramView p s') (ramView p t) (ramView p t') := by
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
    (h : Entry c) (h' : Entry d)
    {es fs} (left : Execution c es t) (right : Execution d fs t') :
    Releases l code (reference (ramView p initial) l i (record l a.val).base)
      (reference (ramView p other) l i' (record l a.val).base) (ramView p initial) (ramView p other) (ramView p t) (ramView p t') := by
  have one := (h.complete.2 _ _ left).1
  have two := (h'.complete.2 _ _ right).1
  rw [← same.order] at two
  rw [← script_order l (ramView p initial) a i,← script_order l (ramView p other) a i',← same.order]
  exact release_steps one two (fun j mem => (same.choices j mem).1)


end Discv5.RequestsResend.RISCV64
