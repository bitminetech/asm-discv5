import ImportedProofs.Discv5LookupAdvance.Releases
import ImportedProofs.Discv5LookupAdvance.RISCV64Contract
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver p base l i peers d code initial}

variable {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i peers' d' code other}

theorem release_steps (same : Comparable c c')
    (o : Start p base l i peers d code initial) (o' : Start p base l i peers' d' code other) {xs es fs}
    (left : Chain (Audit c) xs s es t) (right : Chain (Audit c') xs s' fs t')
    (inside : ∀ op ∈ xs, op ∈ route i) :
    Releases l i code peers peers' (ramView p initial) (ramView p other) d d'
      xs (ramView p s) (ramView p s') (ramView p t) (ramView p t') := by
  induction left generalizing fs s' t' with
  | nil => cases right; exact .nil
  | cons one _ ih =>
    cases right with
    | cons first tail =>
      have later := ih tail (fun op mem => inside op (List.mem_cons_of_mem _ mem))
      cases one with
      | body keep =>
        cases first with
        | body keep' => exact .keep (.inl ⟨_,rfl⟩) keep keep' later
      | distances call _ _ _ _ entry run =>
        cases first with
        | distances call' _ _ _ _ entry' run' =>
          have a := call.setup.trans (distance_frame o call entry run)
          have b := call'.setup.trans (distance_frame o' call' entry' run')
          exact .keep (.inr ⟨_,rfl⟩) ((a.same o.space).queue o.space.valid) ((b.same o'.space).queue o'.space.valid) later
      | @request _ u _ pos trial prior _ h vacant current en run =>
        cases first with
        | @request _ u' _ _ _ _ _ h' vacant' current' en' run' =>
          have pub := request_public same (inside (.request pos trial prior) (List.mem_cons_self ..)) h vacant current h' vacant' current'
          have out := RISCV64.discv5_request_start.equal.disclosure
            p (childPC base .request_start) l _ _ _ (loan l code) u u' (c.request pos trial prior u) (c'.request pos trial prior u') en en' pub _ _ _ _ run run'
          rw [call_order vacant current,call_order vacant' current'] at out
          exact .request ((h.setup.same o.space).queue o.space.valid)
            ((h'.setup.same o'.space).queue o'.space.valid) out later
      | done call _ _ _ publish =>
        cases first with
        | done call' _ _ _ publish' =>
          exact .done ((call.setup.same o.space).queue o.space.valid)
            ((call'.setup.same o'.space).queue o'.space.valid) publish publish' later

theorem release_all (same : Comparable c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Releases l i code peers peers' (ramView p initial) (ramView p other) d d'
      (route i) (ramView p initial) (ramView p other) (ramView p t) (ramView p t') :=
  release_steps same g.origin g'.origin (g.complete.2 _ _ left).1 (g'.complete.2 _ _ right).1
    (fun _ h => h)

end Discv5.LookupAdvance.RISCV64
