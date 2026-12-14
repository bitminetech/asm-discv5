import ImportedProofs.Discv5ChallengeNew.RISCV64.SlotWrite

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

def clockNext (linked : LinkedImage) (t : CPU) := enteredState linked 2 (execBlock clockBlock t)

theorem clock_permitted (entry : Entry layout ordinary p linked s initial)
    (aligned : (s.reg 10).toNat % 8 = 0) (dst : (s.reg 11).toNat % 8 = 0)
    (resources : StageResources linked s current) (locals : Locals s current) :
    ∀ a ∈ dataTrace
      (clockBlock.filterMap Discv5.Random.RISCV64.projectedInstruction) current,
      a.permitted current.mem = true := by
  rw [clock_accesses, locals.ctx, locals.dst]
  intro a h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · apply original_access entry resources
    · change (s.reg 10 + 24#64).toNat % 8 = 0
      rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl]
      omega
    · intro i hi
      exact loanAt (r := clockLoan s) (by simp [readLoans, dataLoans])
        (entry.inputFits _ (by simp [dataLoans])) hi
  · apply updated_access entry resources
    · change (s.reg 11 + 64#64).toNat % 8 = 0
      rw [BitVec.toNat_add, show (64#64).toNat = 64 from rfl]
      omega
    · intro i hi
      change i < 8 at hi
      change InLoans _ (cell s 64 + BitVec.ofNat 64 i)
      rw [cell_at]
      exact cell_granted entry (by omega)

theorem clock_memory (entry : Entry layout ordinary p linked s initial)
    (resources : StageResources linked s current) (locals : Locals s current) :
    (execBlock clockBlock current).mem = current.mem.write64 (cell s 64) ((cpuInput s).clock + 1#64) := by
  rw [execBlock, clock_instructions, (clock_effect current).2.2.2, locals.dst, locals.ctx]
  have value : current.mem.read64 (s.reg 10 + 24#64) = (cpuInput s).clock := by
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    intro i
    apply resources.readOnly
    exact loanAt (r := clockLoan s) (by simp [readLoans, dataLoans])
      (entry.inputFits _ (by simp [dataLoans])) i.isLt
  rw [show current.mem.read64 (s.reg 10 + 24) = _ from value]
  rfl

theorem clock_write (entry : Entry layout ordinary p linked s initial)
    (resources : StageResources linked s current) (locals : Locals s current) :
    SlotWrite s current (execBlock clockBlock current) 64 8 := by
  refine ⟨by decide, ?_⟩
  intro a outside
  rw [clock_memory entry resources locals]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro i hit
  apply outside
  rw [hit, cell_at, part_contains entry.slotFits (by decide) (by omega)]
  omega

theorem clock_setup (entry : Entry layout ordinary p linked s initial)
    (aligned : (s.reg 10).toNat % 8 = 0) (dst : (s.reg 11).toNat % 8 = 0)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = wrappedAddress linked + 70#64) (locals : Locals s current)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ child, ExecutionAt plan (s.reg 1) start m (setupCode clockBlock 2) child ∧
      CallerState layout ordinary linked s initial child (clockNext linked current) ∧
      Locals s (clockNext linked current) ∧ DrawArgs linked s (clockNext linked current) .iv ∧
      SlotWrite s current (clockNext linked current) 64 8 ∧
      (clockNext linked current).mem.read64 (cell s 64) = (cpuInput s).clock + 1#64 ∧ NativeEffects m child := by
  obtain ⟨fit, align⟩ := code_geometry linked
  obtain ⟨path, next, _, _⟩ := linear_replay block_spans.2.2.1 (fun _ h => member_slice h) fit align pc
    (before.resources.loaded entry) (before.resources.exec entry)
    (clock_permitted entry aligned dst before.resources locals)
  have write := clock_write entry before.resources locals
  obtain ⟨child, run, after, effects⟩ := before.setupAt entry clockBlock 2 path
    (before.resources.linear _ (write.readOnly entry)) next plan start
  have saved : Locals s (execBlock clockBlock current) := by
    rw [execBlock, clock_instructions]
    apply locals_after locals <;> simp (config := {decide := true}) only [clockOps, Crypto.RISCV64.run,
      List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_write, if_false]
  obtain ⟨target, back, keep, memory⟩ := entered_arguments linked 2 (execBlock clockBlock current)
  obtain ⟨root, pointer, size, _⟩ := clock_effect current
  have live := saved.enter linked 2
  refine ⟨_, run, after, live, ⟨target, back, live.sp, ?_, ?_, ?_⟩, write.enter linked 2, ?_, effects⟩
  · unfold clockNext
    rw [keep _ (by decide) (by decide), execBlock, clock_instructions, root, locals.root]
  · unfold clockNext
    rw [keep _ (by decide) (by decide), execBlock, clock_instructions, pointer, locals.dst]
    rfl
  · unfold clockNext
    rw [keep _ (by decide) (by decide), execBlock, clock_instructions, size]
    rfl
  · rw [clockNext, memory, clock_memory entry before.resources locals, Discv5.Reseed.RISCV64.read64_write64]

end Discv5.ChallengeNew.RISCV64
