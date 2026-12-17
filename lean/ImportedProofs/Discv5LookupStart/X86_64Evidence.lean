import ImportedProofs.Discv5LookupStart.X86_64Disclose
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

structure Links : Prop where
  done : Equal EmitDone.X86_64.requirements
  clear : Equal Zero.X86_64.requirements
  copy : Equal Copy.X86_64.requirements
  insert : Equal CandidateInsert.X86_64.requirements
  advance : Equal LookupAdvance.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_emit_done.equal,X86_64.discv5_zero.equal,X86_64.discv5_copy.equal,
    X86_64.discv5_candidate_insert.equal,X86_64.discv5_lookup_advance.equal,every_call_site_exact⟩

structure Settlement (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) (es : List Event) (v : Cpu) : Prop where
  trace : Chain (ChildSafety auth c) (route i) initial es v
  order : (route i).filterMap inserted =
    if (vacant i).isSome then (List.range NodeFind.slotCount).filter (fun n => (i.nodes n).marker == 1)
    else []
  first : ∀ k, vacant i = some k → i.active k = 0 ∧ ∀ j : Fin 4, j.val < k.val → i.active j ≠ 0
  capacity : (seededPrefix i NodeFind.slotCount).length ≤ 16
  initialScan : ∀ k, (lookup i k).pending = 0 ∧
    (lookup i k).fresh = seededPrefix i NodeFind.slotCount
  finalState : Outcome l i book d code (byteView initial.mem) (byteView v.mem) (reference i)

theorem settled (g : Boundary auth c) {es} (run : Execution c es t) :
    Settlement auth c es t :=
  ⟨(protection g run).calls,visit_order i,fun _ pick => vacant_first pick,
    (seededPrefix_seeded i NodeFind.slotCount).1,first_pass i,(g.env.complete.2 _ _ run).2.2.1⟩
end Discv5.LookupStart.X86_64
