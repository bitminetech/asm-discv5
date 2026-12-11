import ImportedProofs.Discv5RandomARM64.BodyAuthority

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Reseed.ARM64 (Word linkState codeLoaded_through_cells)
open Discv5.ARM64.SHA256 (LinkedCall)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem body_after_guard {base sha copy : Word} {calls : BranchWords} {s : State}
    (body : BodyAuthority base sha copy calls s) : BodyAuthority base sha copy calls (afterGuard s) := by
  have child : ChildAuthority (afterGuard s) sha := by
    cases body.child
    constructor <;> assumption
  cases body
  constructor <;> assumption

theorem copy_outside_chunk {s t : State} {target : Word} {events : List Discv5.Copy.ARM64.Observation}
    (ready : Discv5.Copy.ARM64.Entry (copyInput s target))
    (called : Discv5.Copy.ARM64.Completed (copyInput s target) t events)
    (p : Word) (outside : ¬ Within (s.readReg64 .x20) (min (remaining s) 32) p) :
    t.mem.cells p = s.mem.cells p := by
  have regs := copy_input_registers s target
  exact (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ ready called).2.1 p (by
    unfold Discv5.Copy.ARM64.destination
    rw [regs.destination,regs.length]
    exact outside)

theorem copy_outside_output {s t : State} {target : Word} {events : List Discv5.Copy.ARM64.Observation}
    (fit : (output s).Valid)
    (ready : Discv5.Copy.ARM64.Entry (copyInput s target))
    (called : Discv5.Copy.ARM64.Completed (copyInput s target) t events)
    (p : Word) (outside : ¬ (output s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply copy_outside_chunk ready called
  intro touch
  obtain ⟨i,hi,rfl⟩ := touch
  exact outside (caller_region_contains_offset (output s) fit i
    (Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)))

theorem own_after_copy {base target : Word} {calls : BranchWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (fit : (wrapperImage base).Valid) (copyAuth : CopyAuthority base target s)
    (separate : (output s).Disjoint (wrapperImage base)) (loaded : (program base calls).CodeLoaded s.mem)
    (ready : Discv5.Copy.ARM64.Entry (copyInput s target))
    (called : Discv5.Copy.ARM64.Completed (copyInput s target) out events) :
    (program base calls).CodeLoaded out.mem := by
  apply codeLoaded_through_cells loaded
  intro i hi
  change i < 184 at hi
  have hit := caller_region_contains_offset (wrapperImage base) fit i hi
  exact copy_outside_output copyAuth.outputValid ready called _ (fun h => separate _ ⟨h,hit⟩)

theorem linked_block {base sha copy : Word} {calls : BranchWords} {s : State} {fpcr : BitVec 32}
    (reloc : Relocations base sha copy calls) (body : BodyAuthority base sha copy calls s)
    (pc : s.pc = base + 44#64) (positive : s.readReg64 .x21 ≠ 0#64) :
    ∃ out digestTrace copyTrace, Iteration base sha copy calls s out (message s) fpcr digestTrace copyTrace := by
  let next := afterGuard s
  have body' := body_after_guard body
  let key := body_key_access body'
  let counter := body_counter_access body'
  obtain ⟨⟨h,k,c⟩,shaLoaded⟩ := body_preparation_images body' key counter
  have admit := child_permissions next sha body'.child key counter body'.live shaLoaded
  have resume (after : State) (trace : List InstructionObservation)
      (called : LinkedCall sha (shaInput s sha) (message s) 64 fpcr after trace) :
      (program base calls).CodeLoaded after.mem := own_after_sha body' key counter called
  have auth (after : State) (trace : List InstructionObservation)
      (called : LinkedCall sha (shaInput s sha) (message s) 64 fpcr after trace) :
      CopyAuthority base copy after := copy_after_sha body' key counter shaLoaded called
  have nextPC : next.pc = base + 48#64 := by
    change s.pc + (if s.readReg64 .x21 = 0#64 then 108#64 else 4#64) = _
    rw [if_neg positive,pc,BitVec.add_assoc]
    rfl
  have preparedPC := (prepare_steps nextPC body.live key counter body'.ownLoaded h k c).2
  have copyReady (after : State) (trace : List InstructionObservation)
      (called : LinkedCall sha (shaInput s sha) (message s) 64 fpcr after trace) :
      Discv5.Copy.ARM64.Entry (copyInput after copy) := by
    have afterPC : after.pc = base + 116#64 := by
      rw [called.returnAddress]
      change (prepared next).pc + 4#64 = _
      rw [preparedPC, BitVec.add_assoc]
      rfl
    exact copy_entry afterPC called.running (resume after trace called) (auth after trace called)
  have afterCopy (after : State) (trace : List InstructionObservation) (out : State)
      (events : List Discv5.Copy.ARM64.Observation)
      (called : LinkedCall sha (shaInput s sha) (message s) 64 fpcr after trace)
      (copied : Discv5.Copy.ARM64.Completed (copyInput after copy) out events) :
      (program base calls).CodeLoaded out.mem := by
    have carried := sha_registers key called
    have same : output after = output s := by
      simp only [output,remaining,carried.destination,carried.remaining]
      rfl
    exact own_after_copy body.ownValid (auth after trace called) (same.symm ▸ body.outputWrapper)
      (resume after trace called) (copyReady after trace called) copied
  exact run_iteration reloc pc body.live positive body.ownLoaded key counter h k c
    admit shaLoaded resume copyReady afterCopy

end Discv5.Random.ARM64
