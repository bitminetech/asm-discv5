import ImportedProofs.Discv5RequestDispatch.RISCV64Loan

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

open RequestMessage.RISCV64

variable {j : Fin 32} {image : Address → Prop}

theorem message_entry (h : MessageArgs l j p base s) (g : Space l i image)
    (m : DispatchMapping p s base image) : RequestMessage.RISCV64.Entry p s base := by
  have bound := g.end_work
  rw [← h.work] at bound
  have good := g.input_valid j.isLt
  have distinct := g.outputs_separate h.room
  rw [← h.input_shape] at good
  rw [← h.output_shape] at distinct
  have loans : ∀ r ∈ code base ++ [requestLoan s,stateLoan s,sequenceLoan p s], ∀ w ∈ [stack s,nested s,temporary s,RequestMessage.RISCV64.output s], r.Disjoint w := by
    rw [h.input_shape,h.output_shape]
    intro r hr
    rcases List.mem_append.mp hr with t|d
    · exact g.code_gap h.room (m.text r t)
    · exact g.source_gap h.room j.isLt r d
  have recordAlign : (request s).toNat % 8 = 0 := by
    rw [h.slot]
    have loc : (record l j.val).base.toNat = l.state.toNat + (233136 + 152*j.val) :=
      SendMessage.offset_nat (n := 152) g.valid.state.1
        (by change 233136 + 152*j.val+152 ≤ 245392; omega) (by decide)
    rw [loc]
    have := h.stateAligned
    omega
  refine {
    pc := h.pc
    alignment := m.alignment
    codeValid := m.codeValid
    calleesBelow := m.calleesBelow
    callerLoaded := m.callerLoaded
    storeLoaded := m.storeLoaded
    uintLoaded := m.uintLoaded
    finishLoaded := m.finishLoaded
    headerLoaded := m.headerLoaded
    copyLoaded := m.copyLoaded
    codeApart := m.codeApart
    stableApart := loans
    ownedApart := distinct
    stackReg := h.stackReg
    stackAligned := h.aligned g
    stackLower := h.low g
    scratchReg := h.scratchReg
    requestReg := h.requestReg
    scratchAligned := by rw [h.work]; exact h.scratchAligned
    requestAligned := recordAlign
    contextAligned := by rw [h.state]; exact h.stateAligned
    scratchBound := bound
    inputValid := good
    distanceFits := h.count
    linkReg := h.linkReg
    linkAligned := m.linkAligned
    linkExecutable := m.linkExecutable
    linkApart := m.linkApart
    saved := h.saved
    platform := m.platform }

end Discv5.RequestDispatch.RISCV64
