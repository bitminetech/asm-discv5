import ImportedProofs.Discv5LookupStart.X86_64Mapping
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

theorem insert_entry {u : Cpu} {a : CandidateInsert.X86_64.Authority} (o : Start l i book d code initial)
    (parent : Scan l code initial k n (sitePC initial.rip 35) s)
    (call : Handoff l code s u (childPC initial.rip .candidate_insert) (sitePC initial.rip 39))
    (loans : Loans l k n u) (small : n < NodeFind.slotCount)
    (map : InsertMapping a u code) : CandidateInsert.X86_64.Entry a u := by
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have v := o.space.valid
  obtain ⟨work,localId,node,area⟩ := loans.valid v small
  have outside (q : Address) (hit : (CandidateInsert.X86_64.stack u).Contains q) :
      ¬ (borrow l code q ∨ Reply.Data l q) :=
    (call.insert_stack o hit).1.separate o.envelope o.space
  have lookup (q : Address) (b : (CandidateInsert.X86_64.lookupLoan u).Contains q) :
      Reply.Data l q := by
    rw [loans.area] at b
    exact .inl ((lookup_inside v k).2 q b)
  have patch (q : Address) (b : (CandidateInsert.X86_64.tableLoan u).Contains q) : Reply.Data l q := by
    rw [loans.patch] at b
    exact .inl ((lookup_inside v k).2 q ((updates_inside v k).2 q b))
  have safe (q : Address) (text : code q) : ¬ (CandidateInsert.X86_64.stack u).Contains q ∧ ¬ (CandidateInsert.X86_64.tableLoan u).Contains q :=
    ⟨fun hit => outside q hit (.inl (.inl text)),
      fun hit => (o.space.text q (.inl (.inl text))).2 (.inr (patch q hit))⟩
  have writable : ∀ r ∈ CandidateInsert.X86_64.code u.rip ++
      [CandidateInsert.X86_64.contextLoan u,CandidateInsert.X86_64.localLoan u,CandidateInsert.X86_64.nodeLoan u,CandidateInsert.X86_64.returnSlot u],
      r.Disjoint (CandidateInsert.X86_64.stack u) ∧ r.Disjoint (CandidateInsert.X86_64.tableLoan u) := by
    intro r hr
    have ok (q : Address) (b : r.Contains q) :
        ¬ (CandidateInsert.X86_64.stack u).Contains q ∧ ¬ (CandidateInsert.X86_64.tableLoan u).Contains q := by
      rcases List.mem_append.mp hr with text | data
      · exact safe q (map.bodyText r text q b)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at data
      rcases data with chunk | chunk | chunk | slot
      · subst r
        have keep := loans.unchanged o.space small (.inl b)
        exact ⟨fun bad => outside q bad (.inr keep.1),keep.2⟩
      · subst r
        have keep := loans.unchanged o.space small (.inr (.inl b))
        exact ⟨fun bad => outside q bad (.inr keep.1),keep.2⟩
      · subst r
        have keep := loans.unchanged o.space small (.inr (.inr b))
        exact ⟨fun bad => outside q bad (.inr keep.1),keep.2⟩
      · subst r
        exact ⟨fun bad => Nat.not_lt_of_ge b.1 (call.insert_stack o bad).2,
          fun bad => (LookupAdvance.data_region o.space (patch q bad)).2.1 ((call.link o).2 q b)⟩
    exact ⟨fun q b => (ok q b).1,fun q b => (ok q b).2⟩
  exact {
    callerImage := map.callerImage
    equalImage := map.equalImage
    findImage := map.findImage
    closerImage := map.closerImage
    copyImage := map.copyImage
    codeBelow := map.codeBelow
    codeValid := map.codeValid
    executable := map.executable
    readable := map.readable
    writable := map.writable
    returnCanonical := map.returnCanonical
    returnExecutable := map.returnExecutable
    contextValid := work
    localValid := localId
    nodeValid := node
    lookupValid := area
    countLimit := loans.bound
    stackAligned := aligned
    stackLower := by omega
    writableSeparate := writable
    stackLookup := fun q b hit => outside q hit (.inr (lookup q b))
    running := call.live
    directionClear := call.direction o parent.toPinned
    returnValid := (call.link o).1
    returnOutside := by
      intro r hr
      rcases List.mem_append.mp hr with text | rest
      · exact map.separate r text
      simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
      rcases rest with rfl|rfl
      · exact (safe _ map.backText).1
      · exact (safe _ map.backText).2 }

end Discv5.LookupStart.X86_64
