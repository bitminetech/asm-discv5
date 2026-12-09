import Proofs.Discv5WakeupRISCV64CallBoundary
import Proofs.Discv5WakeupRISCV64CallSaved

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- Input memory, code and ABI facts for the nested action, all stated at
wakeup entry. The platform grants are independent of the action theorem. -/
structure CallEntryData (p : Placement) (actual : Nat) (s : Machine) (base : Address) : Prop where
  platform : CallBoundary p s base
  actionAligned : (target base).toNat % 4 = 0
  linkOutsideAction : ¬ Discv5.Action.RISCV64.TextLoan (target base) (link s)
  targetOutside : ¬ (callerCode base).Contains (target base)
  actionValid : (Discv5.Action.RISCV64.callerCode (target base)).Valid
  zeroValid : (Discv5.Action.RISCV64.calleeCode (target base)).Valid
  childBelow : 5536 ≤ (target base).toNat
  codeApart : (Discv5.Action.RISCV64.calleeCode (target base)).Disjoint
    (Discv5.Action.RISCV64.callerCode (target base))
  actionLoaded : Discv5.Action.RISCV64.Loaded p s (target base)
  zeroLoaded : Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) s
    (Discv5.Action.RISCV64.target (target base))
  textBlind : ∀ a, Discv5.Action.RISCV64.TextLoan (target base) a → ¬ OwnsPhysical p s (p.physical a)
  nestedAligned : (stack s).base.toNat % 16 = 0
  nestedLower : 112 ≤ (stack s).base.toNat
  stackApart : ∀ a, (nestedStack s).Contains a → ¬ Discv5.Action.RISCV64.TextLoan (target base) a ∧
    ¬ (Discv5.Action.RISCV64.scratchLoan s).Contains a ∧ ¬ (outputLoan p s).Contains a
  bufferApart : ∀ a, (outputLoan p s).Contains a → ¬ Discv5.Action.RISCV64.TextLoan (target base) a ∧
    ¬ (Discv5.Action.RISCV64.scratchLoan s).Contains a
  contextValid : (scratch s).toNat + 24 ≤ 2^64
  scratchAligned : (scratch s).toNat % 8 = 0
  bufferValid : (Region.mk (Discv5.Action.RISCV64.buffer p s) actual).Valid
  bufferAligned : (Discv5.Action.RISCV64.buffer p s).toNat % 8 = 0
  capacityHeader : Discv5.Action.RISCV64.capacity p s = actual
  usedFits : Discv5.Action.bufferHeader + Discv5.Action.RISCV64.used p s ≤ actual
  usedAligned : Discv5.Action.RISCV64.used p s % 8 = 0
  header : Span (outputLoan p s) (Discv5.Action.RISCV64.buffer p s) 8
  count : Span (outputLoan p s) (Discv5.Action.RISCV64.countField p s) 8
  resumeAligned : (resume base).toNat % 2 = 0
  resumeExecutable : p.executable (resume base)
  resumeApart : ¬ Discv5.Action.RISCV64.TextLoan (target base) (resume base) ∧
    ¬ CallWrite p s (resume base)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value

-- Derive Action.Entry from the reached registers, unchanged input words and
-- entry-state platform grants.
theorem callee_entry {p : Placement} {actual : Nat} {initial before : Machine} {base : Address}
    (entry : FrameEntry p initial base) (data : CallEntryData p actual initial base)
    (values : SavedValues initial) (frame : Frame p initial before)
    (pc : before.regs.get? .PC = some (target base))
    (sp : Gpr.read before .sp = some (stack initial).base)
    (arg : Gpr.read before .a0 = some (scratch initial))
    (kind : Gpr.read before .a1 = some 6#64)
    (size : Gpr.read before .a2 = some 24#64)
    (minimum : Gpr.read before .s0 = some (nextDeadline p initial (statePointer p initial)))
    (state : Gpr.read before .s1 = some (statePointer p initial))
    (scratchReg : Gpr.read before .s10 = some (scratch initial))
    (ra : before.regs.get? .x1 = some (resume base))
    (memory : before.mem = (preparedState p base initial values).mem) :
    Discv5.Action.RISCV64.Entry p actual before (target base) := by
  have loan := action_buffer_unchanged entry values memory data.contextValid arg data.header
  have buffer : Discv5.Action.RISCV64.buffer p before = Discv5.Action.RISCV64.buffer p initial := by
    have h := congrArg Region.base loan
    exact h
  have capacity : Discv5.Action.RISCV64.capacity p before = Discv5.Action.RISCV64.capacity p initial := by
    have h := congrArg Region.size loan
    exact h
  have scratch : Discv5.Action.RISCV64.argScratch before = scratch initial := by
    unfold Discv5.Action.RISCV64.argScratch
    change before.regs.get? .x10 = _ at arg
    rw [arg]; rfl
  have scratchLoan : Discv5.Action.RISCV64.scratchLoan before = Discv5.Action.RISCV64.scratchLoan initial := by
    unfold Discv5.Action.RISCV64.scratchLoan Discv5.Action.RISCV64.scratchField
    rw [scratch]
    rfl
  have stackEq : stack before = nestedStack initial := by
    unfold stack nestedStack stackPointer
    change before.regs.get? .x2 = _ at sp
    rw [sp]; rfl
  have pointer : stackPointer before = (stack initial).base := by
    unfold stackPointer
    change before.regs.get? .x2 = _ at sp
    rw [sp]; rfl
  have linkEq : link before = resume base := by unfold link; rw [ra]; rfl
  have countWord := ready_protected_word entry values memory (address := Discv5.Action.RISCV64.countField p initial)
    (fun i hi => .inr (.inr (.inr (data.count i hi))))
  have used : Discv5.Action.RISCV64.used p before = Discv5.Action.RISCV64.used p initial := by
    unfold Discv5.Action.RISCV64.used Discv5.Action.RISCV64.countField
    rw [buffer]
    exact congrArg BitVec.toNat countWord
  have actionBytes {a : Address} (owned : Discv5.Action.RISCV64.TextLoan (target base) a) :
      (view p before).byteAt a = (view p initial).byteAt a := by
    exact congrArg (fun b : Option (BitVec 8) => b.getD 0) (frame.outside _ (data.textBlind a owned))
  refine { platform := call_boundary entry data.platform frame sp arg loan
           pc := pc
           alignment := data.actionAligned
           callerValid := data.actionValid
           childValid := data.zeroValid
           childBelow := data.childBelow
           codeApart := data.codeApart
           callerLoaded := ?_
           childLoaded := ?_
           stackReg := ?_
           stackAligned := by rw [pointer]; exact data.nestedAligned
           stackLower := by rw [pointer]; exact data.nestedLower
           stackApart := ?_
           bufferApart := ?_
           scratchReg := ?_
           kindReg := ?_
           sizeReg := ?_
           contextValid := by rw [scratch]; exact data.contextValid
           scratchAligned := by rw [scratch]; exact data.scratchAligned
           bufferValid := by rw [buffer]; exact data.bufferValid
           bufferAligned := by rw [buffer]; exact data.bufferAligned
           capacityHeader := capacity.trans data.capacityHeader
           usedFits := by rw [used]; exact data.usedFits
           usedAligned := by rw [used]; exact data.usedAligned
           requestHeader := ?_
           requestAligned := ?_
           linkReg := by rw [linkEq]; exact ra
           linkAligned := by rw [linkEq]; exact data.resumeAligned
           linkExecutable := by rw [linkEq]; exact data.resumeExecutable
           linkApart := ?_
           saved := call_saved_registers frame data.saved ra minimum state scratchReg }
  · intro i hi
    have owned := Discv5.Action.RISCV64.body_span data.actionValid (off := i) (width := 1) (by
      have small : i < 118 := by simpa [Discv5.Action.RISCV64.exact_extent] using hi
      change i + 1 ≤ 120
      omega) 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at owned
    exact (actionBytes (.inl owned)).trans (data.actionLoaded i hi)
  · intro i hi
    have owned := Discv5.Action.RISCV64.region_span data.zeroValid (off := i) (n := 1) (by
      have small : i < 14 := by simpa [Discv5.Zero.RISCV64.image] using hi
      change i + 1 ≤ 16
      omega) 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at owned
    exact (actionBytes (.inr owned)).trans (data.zeroLoaded i hi)
  · change before.regs.get? .x2 = _ at sp ⊢
    rw [pointer]
    exact sp
  · intro a h
    rw [stackEq] at h
    obtain ⟨text, inp, out⟩ := data.stackApart a h
    exact ⟨text, scratchLoan.symm ▸ inp, loan.symm ▸ out⟩
  · intro a h
    rw [loan] at h
    obtain ⟨text, inp⟩ := data.bufferApart a h
    exact ⟨text, scratchLoan.symm ▸ inp⟩
  · change before.regs.get? .x10 = _ at arg ⊢
    rw [scratch]; exact arg
  · unfold Discv5.Action.RISCV64.argKind
    change before.regs.get? .x11 = _ at kind
    rw [kind]; rfl
  · unfold Discv5.Action.RISCV64.argSize
    change before.regs.get? .x12 = _ at size
    rw [size]; rfl
  · unfold Discv5.Action.RISCV64.size Discv5.Action.RISCV64.argSize
    change before.regs.get? .x12 = _ at size
    rw [size]; decide
  · unfold Discv5.Action.RISCV64.size Discv5.Action.RISCV64.argSize
    change before.regs.get? .x12 = _ at size
    rw [size]; decide
  · rw [linkEq]
    refine ⟨data.resumeApart.1, ?_⟩
    intro h
    rcases h with h | h
    · exact data.resumeApart.2 (.inl (stackEq ▸ h))
    · exact data.resumeApart.2 (.inr (loan ▸ h))

end Discv5.Wakeup.RISCV64
