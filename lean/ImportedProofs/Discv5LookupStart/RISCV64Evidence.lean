import ImportedProofs.Discv5LookupStart.RISCV64Disclose
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

structure Links : Prop where
  done : Equal EmitDone.RISCV64.requirements
  clear : Equal Zero.RISCV64.requirements
  copy : Equal Copy.RISCV64.requirements
  insert : Equal CandidateInsert.RISCV64.requirements
  advance : Equal LookupAdvance.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_emit_done.equal,RISCV64.discv5_zero.equal,RISCV64.discv5_copy.equal,
    RISCV64.discv5_candidate_insert.equal,RISCV64.discv5_lookup_advance.equal,fun _ h => every_call_site_exact h⟩

structure Settlement (c : Driver p base l i book d code initial) (es : List Event) (v : Machine) : Prop where
  trace : Chain (ChildSafety c) (route i) initial es v
  order : (route i).filterMap inserted =
    if (vacant i).isSome then (List.range NodeFind.slotCount).filter (fun n => (i.nodes n).marker == 1)
    else []
  first : ∀ k, vacant i = some k → i.active k = 0 ∧ ∀ j : Fin 4, j.val < k.val → i.active j ≠ 0
  capacity : (seededPrefix i NodeFind.slotCount).length ≤ 16
  initialScan : ∀ k, (lookup i k).pending = 0 ∧
    (lookup i k).fresh = seededPrefix i NodeFind.slotCount
  finalState : Outcome l i book d code (ramView p initial) (ramView p v) (reference i)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t :=
  ⟨(protection g run).calls,visit_order i,fun _ pick => vacant_first pick,
    (seededPrefix_seeded i NodeFind.slotCount).1,first_pass i,(g.env.complete.2 _ _ run).2.2.1⟩
end Discv5.LookupStart.RISCV64
