import ImportedProofs.Discv5RequestDispatch.ARM64Loan

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}

open RequestMessage.ARM64

variable {j : Fin 32} {image : Address → Prop}

theorem message_entry (h : MessageArgs l j s) (g : Space l i image)
    (m : DispatchMapping s image) : RequestMessage.ARM64.Entry s := by
  have bound := g.end_work
  rw [← h.work] at bound
  have good := g.input_valid j.isLt
  have distinct := g.outputs_separate h.room
  rw [← h.input_shape] at good
  rw [← h.output_shape] at distinct
  have loans : ∀ r ∈ code s ++ [requestLoan s,stateLoan s,sequenceLoan s], ∀ w ∈ [stack s,nested s,temporary s,RequestMessage.ARM64.output s], r.Disjoint w := by
    rw [h.input_shape,h.output_shape]
    intro r hr
    rcases List.mem_append.mp hr with t|d
    · exact g.code_gap h.room (m.text r t)
    · exact g.source_gap h.room j.isLt r d
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at distinct
  obtain ⟨⟨sn,st,so⟩,⟨nt,no⟩,tmpOut⟩ := distinct
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at loans good
  refine {
    running := h.running
    callerImage := m.callerImage
    storeImage := m.storeImage
    uintImage := m.uintImage
    finishImage := m.finishImage
    headerImage := m.headerImage
    copyImage := m.copyImage
    callerValid := m.callerValid
    calleesBelow := m.calleesBelow
    stackLower := h.low g
    stackAligned := h.aligned g
    stackRead := m.stackRead
    stackWrite := m.stackWrite
    nestedRead := m.nestedRead
    nestedWrite := m.nestedWrite
    scratchValid := bound
    requestValid := good _ (by simp)
    stateValid := good _ (by simp)
    sequenceValid := good _ (by simp)
    requestRead := m.requestRead
    stateRead := m.stateRead
    sequenceRead := m.sequenceRead
    outputWrite := m.outputWrite
    temporaryWrite := m.temporaryWrite
    temporaryRead := m.temporaryRead
    distanceFits := h.count
    separateStack := ?_
    separateNested := ?_
    outputSeparate := ?_
    temporarySeparate := ?_
    returnOutside := m.returnOutside
    returnAligned := m.returnAligned
    returnExecutable := m.returnExecutable }
  · intro r mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with codeMem|a|b|c|rfl|rfl|rfl
    · exact loans r (.inl codeMem) _ (.inl rfl)
    · exact loans r (.inr (.inl a)) _ (.inl rfl)
    · exact loans r (.inr (.inr (.inl b))) _ (.inl rfl)
    · exact loans r (.inr (.inr (.inr c))) _ (.inl rfl)
    · exact fun q a b => so q b a
    · exact fun q a b => st q b a
    · exact fun q a b => sn q b a
  · intro r mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with codeMem|a|b|c|rfl|rfl
    · exact loans r (.inl codeMem) _ (.inr (.inl rfl))
    · exact loans r (.inr (.inl a)) _ (.inr (.inl rfl))
    · exact loans r (.inr (.inr (.inl b))) _ (.inr (.inl rfl))
    · exact loans r (.inr (.inr (.inr c))) _ (.inr (.inl rfl))
    · exact fun q a b => no q b a
    · exact fun q a b => nt q b a
  · intro r mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with codeMem|a|b|c|rfl
    · exact loans r (.inl codeMem) _ (.inr (.inr (.inr rfl)))
    · exact loans r (.inr (.inl a)) _ (.inr (.inr (.inr rfl)))
    · exact loans r (.inr (.inr (.inl b))) _ (.inr (.inr (.inr rfl)))
    · exact loans r (.inr (.inr (.inr c))) _ (.inr (.inr (.inr rfl)))
    · exact tmpOut
  · intro r mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with codeMem|a|b|c
    · exact loans r (.inl codeMem) _ (.inr (.inr (.inl rfl)))
    · exact loans r (.inr (.inl a)) _ (.inr (.inr (.inl rfl)))
    · exact loans r (.inr (.inr (.inl b))) _ (.inr (.inr (.inl rfl)))
    · exact loans r (.inr (.inr (.inr c))) _ (.inr (.inr (.inl rfl)))

end Discv5.RequestDispatch.ARM64
