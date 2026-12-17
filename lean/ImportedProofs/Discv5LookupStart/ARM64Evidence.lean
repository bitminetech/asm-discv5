import ImportedProofs.Discv5LookupStart.ARM64Disclose
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

structure Links : Prop where
  done : Equal EmitDone.ARM64.requirements
  clear : Equal Zero.ARM64.requirements
  copy : Equal Copy.ARM64.requirements
  insert : Equal CandidateInsert.ARM64.requirements
  advance : Equal LookupAdvance.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_emit_done.equal,ARM64.discv5_zero.equal,ARM64.discv5_copy.equal,
    ARM64.discv5_candidate_insert.equal,ARM64.discv5_lookup_advance.equal,every_call_linked⟩

structure Settlement (c : Driver l i book d code initial) (es : List Event) (v : State) : Prop where
  trace : Chain (ChildSafety c) (route i) initial es v
  order : (route i).filterMap inserted =
    if (vacant i).isSome then (List.range NodeFind.slotCount).filter (fun n => (i.nodes n).marker == 1)
    else []
  first : ∀ k, vacant i = some k → i.active k = 0 ∧ ∀ j : Fin 4, j.val < k.val → i.active j ≠ 0
  capacity : (seededPrefix i NodeFind.slotCount).length ≤ 16
  initialScan : ∀ k, (lookup i k).pending = 0 ∧
    (lookup i k).fresh = seededPrefix i NodeFind.slotCount
  finalState : Outcome l i book d code initial.mem v.mem (reference i)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t :=
  ⟨(protection g run).calls,visit_order i,fun _ pick => vacant_first pick,
    (seededPrefix_seeded i NodeFind.slotCount).1,first_pass i,(g.env.complete.2 _ _ run).2.2.1⟩
end Discv5.LookupStart.ARM64
