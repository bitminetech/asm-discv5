import ImportedProofs.Discv5RandomARM64.TailTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word linkState)
open Discv5.ARM64.SHA256 (LinkedCall)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem iteration_trace {base sha copy : Word} {calls : BranchWords} {s out : State}
    {fpcr : BitVec 32} {digestTrace : List InstructionObservation}
    {cpyTrace : List Discv5.Copy.ARM64.Observation}
    (reloc : Relocations base sha copy calls) (body : BodyAuthority base sha copy calls s)
    (pc : s.pc = base + 44#64) (positive : s.readReg64 .x21 ≠ 0#64)
    (iteration : Iteration base sha copy calls s out (message s) fpcr digestTrace cpyTrace) :
    ∃ events, Trace (program base calls) s events out := by
  let stage := afterGuard s
  have body' := body_after_guard body
  let key := body_key_access body'
  let counter := body_counter_access body'
  obtain ⟨⟨h,k,c⟩,loadedSHA⟩ := body_preparation_images body' key counter
  have startPC : stage.pc = base + 48#64 := by
    change s.pc + (if s.readReg64 .x21 = 0#64 then 108#64 else 4#64) = _
    rw [if_neg positive,pc,BitVec.add_assoc]
    rfl
  have guard := guard_trace pc body.live body.ownLoaded
  obtain ⟨_,prepare,atSHA⟩ := prepare_trace startPC body'.live key counter body'.ownLoaded h k c
  have callSHA : Trace (program base calls) (prepared stage)
      [instructionObservation (.bl (sha - (base + 112#64))) (prepared stage)] (shaInput s sha) :=
    call_trace (i := ⟨28,by decide⟩) atSHA ((prepared_registers stage key).status.trans body'.live) c
      reloc.shaRelocation
  obtain ⟨dig,cpy,called,ready,copied,rfl⟩ := iteration.child
  have digest := Trace.of_fetched (child_trace (base := base) (calls := calls) key counter body'.child
    body'.live loadedSHA called)
  have digestExit : dig.pc = base + 116#64 := by
    rw [called.returnAddress]
    change (prepared stage).pc + 4#64 = _
    rw [atSHA,BitVec.add_assoc]
    rfl
  have loadedAfterSHA := own_after_sha body' key counter called
  obtain ⟨_,args,atCopy⟩ := copy_args_trace digestExit called.running loadedAfterSHA
  have callCopy : Trace (program base calls) (copyArgs (selected dig))
      [instructionObservation (.bl (copy - (base + 140#64))) (copyArgs (selected dig))] (copyInput dig copy) :=
    call_trace (i := ⟨35,by decide⟩) atCopy called.running loadedAfterSHA reloc.copyRelocation
  obtain ⟨_,copyPath⟩ := copy_trace (base := base) (calls := calls) copied.1
    (fun e h => (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ ready copied).1 e h |>.1) copied.2.2
  have copyExit : cpy.pc = base + 144#64 := copied.2.1.trans (copy_continuation digestExit)
  have auth := copy_after_sha body' key counter loadedSHA called
  have regs := sha_registers key called
  have same : output dig = output s := by simp only [output,remaining,regs.destination,regs.remaining]; rfl
  have loadedAfterCopy := own_after_copy body.ownValid auth (same.symm ▸ body.outputWrapper)
    loadedAfterSHA ready copied
  obtain ⟨_,resume⟩ := after_copy_trace copyExit loadedAfterCopy copied.2.2
  exact ⟨_,guard.append (prepare.append (callSHA.append (digest.append (args.append
    (callCopy.append (copyPath.append resume))))))⟩

end Discv5.Random.ARM64
