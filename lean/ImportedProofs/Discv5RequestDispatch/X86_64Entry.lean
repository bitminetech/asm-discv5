import ImportedProofs.Discv5RequestDispatch.X86_64Loan

namespace Discv5.RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}

open RequestMessage.X86_64

variable {j : Fin 32} {image : Address → Prop}

theorem message_entry (h : MessageArgs l j s) (g : Space l i image)
    (m : DispatchMapping auth s image) : RequestMessage.X86_64.Entry auth s := by
  have bound := g.end_work
  rw [← h.work] at bound
  have good := g.input_valid j.isLt
  have distinct := g.outputs_separate h.room
  rw [← h.input_shape] at good
  rw [← h.output_shape] at distinct
  have loans : ∀ r ∈ code s ++ [requestLoan s,stateLoan s,sequenceLoan s], ∀ w ∈ [stack s,nested s,temporary s,RequestMessage.X86_64.output s], r.Disjoint w := by
    rw [h.input_shape,h.output_shape]
    intro r hr
    rcases List.mem_append.mp hr with t|d
    · exact g.code_gap h.room (m.text r t)
    · exact g.source_gap h.room j.isLt r d
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at distinct
  obtain ⟨⟨sn,st,so⟩,⟨nt,no⟩,tmpOut⟩ := distinct
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at loans good
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
  have ret : returnSlot s = native (stackAt l 0 l.linkBytes) := by
    simp only [returnSlot,h.sp,stackAt,native,BitVec.sub_zero,link]
  have retOK : (returnSlot s).Valid := by
    rw [ret]
    exact (g.stackAt_in (off := 0) (n := l.linkBytes) (by omega) (by omega)).1
  have retGap := g.return_gap h.room
  rw [← h.output_shape,← ret] at retGap
  refine {
    running := h.running
    callerImage := m.callerImage
    storeImage := m.storeImage
    uintImage := m.uintImage
    finishImage := m.finishImage
    headerImage := m.headerImage
    copyImage := m.copyImage
    callerCodeValid := m.callerCodeValid
    calleesBelow := m.calleesBelow
    stackLower := h.low g
    stackAligned := h.aligned g
    directionClear := h.clear
    scratchValid := bound
    inputsValid := ?_
    codeExecutable := m.codeExecutable
    codeCanonical := m.codeCanonical
    inputReadable := m.inputReadable
    stackReadable := m.stackReadable
    temporaryReadable := m.temporaryReadable
    writable := m.writable
    stableLoans := ?_
    outputSeparate := ?_
    temporarySeparate := ?_
    stackSeparate := sn
    stackCanonical := m.stackCanonical
    poppedStackCanonical := m.poppedStackCanonical
    distanceFits := h.count
    returnCanonical := m.returnCanonical
    returnExecutable := m.returnExecutable
    returnOutside := m.returnOutside }
  · intro r mem
    simp only [readRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with a|b|c|rfl
    · exact good _ (.inl a)
    · exact good _ (.inr (.inl b))
    · exact good _ (.inr (.inr c))
    · exact retOK
  · intro r mem w hw
    simp only [readRegions,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases mem with u|a|b|c|rfl
    · exact loans r (.inl u) w hw
    · exact loans r (.inr (.inl a)) w hw
    · exact loans r (.inr (.inr (.inl b))) w hw
    · exact loans r (.inr (.inr (.inr c))) w hw
    · exact retGap w (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hw)
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact so
    · exact no
    · exact tmpOut
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact st
    · exact nt

end Discv5.RequestDispatch.X86_64
