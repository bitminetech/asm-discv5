import ImportedProofs.Discv5SendWhoareyouARM64.MaskSetup
import ImportedProofs.Discv5ReseedARM64.ChildPermission

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded codeLoaded_iff loaded_fetch_of_fetch fetchMem_some_canExec)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrLiteralsLoaded CtrCodeLoaded literalProgram)
open Crypto.Poly1305.ARM64 (Replay)
open Discv5.Copy.ARM64 (Within)
open Discv5.Reseed.ARM64 (codeLoaded_through_cells)

set_option maxRecDepth 8192

structure CodeLoan (s : State) (image : Program) : Prop where
  loaded : image.CodeLoaded s.mem
  stackApart : ∀ p, Within image.base image.code.length p → ¬ (stack s).Contains p
  scratchApart : ∀ p, Within image.base image.code.length p → ¬ (scratch s).Contains p

structure PrefixEntry (s : State) (copy ctr send : Address) (calls : CallWords) (challenge : Challenge) : Prop where
  running : s.status = .Running
  stackLoan : StackLoan s
  scratchLoan : ScratchLoan s
  challengeLoan : ChallengeLoan s challenge
  scratchStack : (scratch s).Disjoint (stack s)
  slotStack : (slot s).Disjoint (stack s)
  slotScratch : (slot s).Disjoint (scratch s)
  own : CodeLoan s (program calls s.pc)
  copyLoan : CopyImageLoan copy s
  ctrLoan : ∀ routine : CtrRoutine, CodeLoan s (routine.program ctr)
  literals : CodeLoan s (literalProgram ctr)
  relocated : Relocations s.pc copy (CtrRoutine.wrapper.address ctr) send calls
  copyResumeOutside : ¬ Within copy 48 (s.pc + 108#64)
  maskResumeOutside : ∀ routine : CtrRoutine, (routine.program ctr).fetch (s.pc + 128#64) = none

theorem outside_prepared (s : State) (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s)
    (p : Address) (offStack : ¬ (stack s).Contains p) (offScratch : ¬ (scratch s).Contains p) :
    (headerPrepared s).mem.cells p = s.mem.cells p := by
  apply headerPrepared_cells
  · exact fun h => offStack (frame_inside s stackLoan p h)
  · exact fun h => offScratch (scratch_span s scratchLoan (offset := 11016) (by decide) p h)
  · intro h
    apply offScratch
    apply scratch_span s scratchLoan (offset := 11096) (width := 24) (by decide) p
    unfold maskOutput maskInput at h
    rwa [BitVec.add_assoc] at h

theorem in_header_copy (s : State) (scratchLoan : ScratchLoan s) (p : Address)
    (inside : Within (maskInput (s.readReg64 .x0) + 24#64) 47 p) : (scratch s).Contains p := by
  apply scratch_span s scratchLoan (offset := 11040) (width := 47) (by decide) p
  unfold maskInput at inside
  rwa [BitVec.add_assoc] at inside

theorem CodeLoan.header_prepared {s : State} {image : Program} (loan : CodeLoan s image)
    (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s) : image.CodeLoaded (headerPrepared s).mem := by
  apply codeLoaded_through_cells loan.loaded
  intro i hi
  exact outside_prepared s stackLoan scratchLoan _ (loan.stackApart _ ⟨i, hi, rfl⟩)
    (loan.scratchApart _ ⟨i, hi, rfl⟩)

theorem CodeLoan.header_copied {s after : State} {image : Program} (loan : CodeLoan s image)
    (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s) (args : HeaderArguments s after) :
    image.CodeLoaded after.mem := by
  apply codeLoaded_through_cells (loan.header_prepared stackLoan scratchLoan)
  intro i hi
  exact args.untouched _ (fun overlap => loan.scratchApart _ ⟨i, hi, rfl⟩ (in_header_copy _ scratchLoan _ overlap))

theorem prefix_execution {s : State} {copy ctr send : Address} {calls : CallWords} {challenge : Challenge}
    (entry : PrefixEntry s copy ctr send calls challenge) :
    ∃ (after : State) (ownEvents blHeader : List InstructionObservation)
      (copyEvents : List Discv5.Copy.ARM64.Observation) (maskEvents blMask : List InstructionObservation)
      (mask : MaskEntry ctr),
      Replay (program calls s.pc) s Fragment.prepareHeader.operations ownEvents (headerPrepared s) ∧
      Replay (program calls s.pc) (headerPrepared s) [.bl (Callee.copyHeader.displacement s.pc copy
        (CtrRoutine.wrapper.address ctr) send)] blHeader (called (headerPrepared s) copy) ∧
      Discv5.Copy.ARM64.Completed (called (headerPrepared s) copy) after copyEvents ∧
      Replay (program calls s.pc) after Fragment.prepareMask.operations maskEvents (maskPrepared after) ∧
      Replay (program calls s.pc) (maskPrepared after) [.bl (Callee.maskHeader.displacement s.pc copy
        (CtrRoutine.wrapper.address ctr) send)] blMask mask.cpu ∧
      mask.cpu = called (maskPrepared after) (CtrRoutine.wrapper.address ctr) ∧
      HeaderArguments s after ∧ MaskPrepared mask challenge ∧
      Discv5.Copy.ARM64.Entry (called (headerPrepared s) copy) := by
  have headerLive : (headerPrepared s).status = .Running := (header_args s copy).2.1.trans entry.running
  have prepared := prepare_header_of_loans s entry.stackLoan entry.scratchLoan
  obtain ⟨ownEvents, headerRan, headerPC⟩ := fragment_execution (calls := calls) Fragment.prepareHeader
    (by simp [Fragment.start]) entry.own.loaded (prepared.symm ▸ headerLive)
  rw [prepared] at headerRan headerPC
  have loaded := entry.own.header_prepared entry.stackLoan entry.scratchLoan
  have blHeader := call_execution Callee.copyHeader entry.relocated headerPC loaded headerLive
  have stableSlot := preparedSlot_stable s entry.stackLoan entry.scratchLoan entry.slotStack entry.slotScratch
  have resumedWord : (program calls s.pc).fetch (s.pc + 108#64) = some Fragment.prepareMask.operations[0]! := by
    have h := fetch_at s.pc calls ⟨27, by decide⟩
    change (program calls s.pc).fetch (s.pc + 108#64) = decode 0xaa1303e0#32 at h
    rw [h]
    decide +kernel
  have fetched := loaded_fetch_of_fetch entry.own.loaded resumedWord
  have resumedExec := fetchMem_some_canExec _ _ _ _ fetched
  have resumeAligned : (s.pc + 108#64).toNat % 4 = 0 := by
    unfold Program.fetchMem at fetched
    split at fetched
    · contradiction
    split at fetched
    · contradiction
    · rename_i h; exact Classical.not_not.mp h
  have resumeStable (i) (hi : i < 4) : let p := s.pc + 108#64 + BitVec.ofNat 64 i
      (headerPrepared s).mem.cells p = s.mem.cells p := by
    let p := s.pc + 108#64 + BitVec.ofNat 64 i
    have here : Within (program calls s.pc).base (program calls s.pc).code.length p := by
      refine ⟨108 + i, ?_, ?_⟩
      · change 108 + i < 228; omega
      · change s.pc + 108#64 + BitVec.ofNat 64 i = s.pc + BitVec.ofNat 64 (108 + i)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact outside_prepared s entry.stackLoan entry.scratchLoan p (entry.own.stackApart p here)
      (entry.own.scratchApart p here)
  have copyEntry := header_copy_entry s copy challenge entry.stackLoan entry.scratchLoan entry.challengeLoan
    stableSlot entry.copyLoan entry.scratchStack entry.slotScratch entry.running resumeAligned resumedExec
    resumeStable entry.copyResumeOutside
  obtain ⟨after, copyEvents, copyRan, args⟩ := header_arguments copyEntry entry.challengeLoan stableSlot
  have loadedAfter := entry.own.header_copied entry.stackLoan entry.scratchLoan args
  have maskSetupLive : (maskPrepared after).status = .Running := (mask_args after copy).2.1.trans args.running
  obtain ⟨maskEvents, maskRan, maskPC⟩ := fragment_execution (calls := calls) Fragment.prepareMask
    args.pc loadedAfter ((prepare_mask after).symm ▸ maskSetupLive)
  rw [prepare_mask after] at maskRan maskPC
  have blMask := call_execution Callee.maskHeader entry.relocated maskPC loadedAfter maskSetupLive
  have code : CtrCodeLoaded ctr after.mem := fun routine =>
    (entry.ctrLoan routine).header_copied entry.stackLoan entry.scratchLoan args
  have lits : CtrLiteralsLoaded ctr after.mem := entry.literals.header_copied entry.stackLoan entry.scratchLoan args
  obtain ⟨mask, same, ready⟩ := mask_entry args entry.stackLoan entry.scratchLoan entry.challengeLoan
    entry.scratchStack entry.slotStack entry.slotScratch stableSlot code lits entry.maskResumeOutside
  exact ⟨after, ownEvents, _, copyEvents, maskEvents, _, mask, headerRan, blHeader, copyRan, maskRan,
    same.symm ▸ blMask, same, args, ready, copyEntry⟩

end Discv5.SendWhoareyou.ARM64
