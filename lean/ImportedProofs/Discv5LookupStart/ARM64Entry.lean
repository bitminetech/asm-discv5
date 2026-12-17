import ImportedProofs.Discv5LookupStart.ARM64Mapping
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

theorem insert_entry {u : State} (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .candidate_insert) (sitePC initial.pc 45))
    (loans : Loans l k n u) (small : n < NodeFind.slotCount)
    (map : InsertMapping u code) : CandidateInsert.ARM64.Entry u := by
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have v := o.space.valid
  obtain ⟨work,localId,node,area⟩ := loans.valid v small
  have outside (q : Address) (hit : (CandidateInsert.ARM64.stack u).Contains q) :
      ¬ (borrow l code q ∨ Reply.Data l q) :=
    (call.insert_stack o hit).separate o.envelope o.space
  have lookup (q : Address) (b : (CandidateInsert.ARM64.lookupLoan u).Contains q) :
      Reply.Data l q := by
    rw [loans.area] at b
    exact .inl ((lookup_inside v k).2 q b)
  have patch (q : Address) (b : (CandidateInsert.ARM64.tableLoan u).Contains q) : Reply.Data l q := by
    rw [loans.patch] at b
    exact .inl ((lookup_inside v k).2 q ((updates_inside v k).2 q b))
  have safe (q : Address) (text : code q) : ¬ (CandidateInsert.ARM64.stack u).Contains q ∧ ¬ (CandidateInsert.ARM64.tableLoan u).Contains q :=
    ⟨fun hit => outside q hit (.inl (.inl text)),
      fun hit => (o.space.text q (.inl (.inl text))).2 (.inr (patch q hit))⟩
  have writable : ∀ r ∈ CandidateInsert.ARM64.code u.pc ++
      [CandidateInsert.ARM64.scratchLoan u,CandidateInsert.ARM64.localLoan u,CandidateInsert.ARM64.nodeLoan u],
      r.Disjoint (CandidateInsert.ARM64.stack u) ∧ r.Disjoint (CandidateInsert.ARM64.tableLoan u) := by
    intro r hr
    have ok (q : Address) (b : r.Contains q) :
        ¬ (CandidateInsert.ARM64.stack u).Contains q ∧ ¬ (CandidateInsert.ARM64.tableLoan u).Contains q := by
      rcases List.mem_append.mp hr with text | data
      · exact safe q (map.bodyText r text q b)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at data
      have hit : (CandidateInsert.ARM64.scratchLoan u).Contains q ∨ (CandidateInsert.ARM64.localLoan u).Contains q ∨ (CandidateInsert.ARM64.nodeLoan u).Contains q := by
        rcases data with rfl|rfl|rfl
        · exact .inl b
        · exact .inr (.inl b)
        · exact .inr (.inr b)
      have keep := loans.unchanged o.space small hit
      exact ⟨fun bad => outside q bad (.inr keep.1),keep.2⟩
    exact ⟨fun q b => (ok q b).1,fun q b => (ok q b).2⟩
  exact {
    callerImage := map.callerImage
    equalImage := map.equalImage
    findImage := map.findImage
    closerImage := map.closerImage
    copyImage := map.copyImage
    codeBelow := map.codeBelow
    codeValid := map.codeValid
    stackRead := map.stackRead
    stackWrite := map.stackWrite
    scratchRead := map.scratchRead
    localRead := map.localRead
    nodeRead := map.nodeRead
    lookupRead := map.lookupRead
    tableWrite := map.tableWrite
    returnAligned := map.returnAligned
    returnExecutable := map.returnExecutable
    scratchValid := work
    localValid := localId
    nodeValid := node
    lookupValid := area
    countLimit := loans.bound
    stackAligned := aligned
    stackLower := by omega
    writableSeparate := writable
    stackLookup := fun q b hit => outside q hit (.inr (lookup q b))
    live := call.live
    returnOutside := fun j hj => ⟨map.separate j hj,safe _ (map.backText j hj)⟩ }

end Discv5.LookupStart.ARM64
