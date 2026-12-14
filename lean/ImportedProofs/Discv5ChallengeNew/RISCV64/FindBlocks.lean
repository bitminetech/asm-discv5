import ImportedProofs.Discv5ChallengeNew.RISCV64.CallerState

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

def beforeSearch (linked : LinkedImage) (t : CPU) := enteredState linked 6 (execBlock findBlock t)
def beforeStore (linked : LinkedImage) (t : CPU) :=
  enteredState linked 7 (execBlock sequenceBlock (lookupOut t))

theorem prepare_search (entry : Entry layout ordinary p linked s initial)
    (resources : StageResources linked s current)
    (pc : current.pc = wrappedAddress linked + 162#64) (sp : current.reg 2 = frame s)
    (ctx : current.reg 26 = s.reg 10) (temp : current.reg 20 = s.reg 10 + 136#64) :
    LocalPath (wrappedAddress linked) current (findBlock.map (·.instr)) (fetchData findBlock current)
      (execBlock findBlock current) ∧
    (execBlock findBlock current).pc = callPC linked 6 ∧
    (execBlock findBlock current).mem = current.mem ∧
    FindArgs linked s (beforeSearch linked current) ∧ (beforeSearch linked current).reg 18 = current.reg 18 := by
  obtain ⟨fit, alignment⟩ := code_geometry linked
  obtain ⟨path, next, _, _⟩ := linear_replay block_spans.2.2.2.2.2.2.2.1
    (fun _ h => member_slice h) fit alignment pc (resources.loaded entry) (resources.exec entry)
    (by rw [find_accesses]; simp)
  obtain ⟨ip, back, keep, _⟩ := entered_arguments linked 6 (execBlock findBlock current)
  obtain ⟨ptr, sender, mem⟩ := find_effect current
  have unchanged (r : Reg) (a : r ≠ 10#5) (b : r ≠ 11#5) (live : r ≠ 0#5) :
      (run findOps current).reg r = current.reg r := by
    simp [findOps, run, Instruction.step, reg_put, reg_advance, a, b, live]
  unfold beforeSearch
  refine ⟨path, next, ?_, ⟨ip, back, ?_, ?_, ?_⟩, ?_⟩
  · rw [execBlock, find_instructions, mem]
  · rw [keep _ (by decide) (by decide), execBlock, find_instructions,
      unchanged _ (by decide) (by decide) (by decide), sp]
  · rw [keep _ (by decide) (by decide), execBlock, find_instructions, ptr, ctx]
  · rw [keep _ (by decide) (by decide), execBlock, find_instructions, sender, temp, BitVec.add_assoc]
    rfl
  · rw [keep _ (by decide) (by decide), execBlock, find_instructions,
      unchanged _ (by decide) (by decide) (by decide)]

theorem lookup_saves (t : CPU) (r : Reg) (different : r ≠ 10#5) (live : r ≠ 0#5) :
    (lookupOut t).reg r = t.reg r := by
  unfold lookupOut
  split <;> simp [branchInstruction, loadInstruction, Instruction.step, CPU.advance, reg_put,
    different, live] <;> split <;> rfl

structure SequenceArgs (linked : LinkedImage) (s t : CPU) (out : Addr) : Prop where
  pc : t.pc = storeBase (wrappedAddress linked)
  link : t.reg 1 = resumePC linked 7
  sp : t.reg 2 = frame s
  dst : t.reg 10 = out
  value : t.reg 11 = knownSequence (cpuInput s)
  width : t.reg 12 = 8#64

theorem prepare_store (entry : Entry layout ordinary p linked s initial)
    (resources : StageResources linked s current) (pc : current.pc = wrappedAddress linked + 176#64)
    (sp : current.reg 2 = frame s) (result : current.reg 10 = knownSequence (cpuInput s)) :
    LocalPath (wrappedAddress linked) current (sequenceBlock.map (·.instr)) (fetchData sequenceBlock current)
      (execBlock sequenceBlock current) ∧
    (execBlock sequenceBlock current).pc = callPC linked 7 ∧
    (execBlock sequenceBlock current).mem = current.mem ∧
    SequenceArgs linked s (enteredState linked 7 (execBlock sequenceBlock current)) (current.reg 18 + 16#64) := by
  obtain ⟨fit, alignment⟩ := code_geometry linked
  obtain ⟨path, next, _, _⟩ := linear_replay block_spans.2.2.2.2.2.2.2.2.1
    (fun _ h => member_slice h) fit alignment pc (resources.loaded entry) (resources.exec entry)
    (by rw [sequence_accesses]; simp)
  obtain ⟨ip, back, keep, _⟩ := entered_arguments linked 7 (execBlock sequenceBlock current)
  obtain ⟨dst, value, width, mem⟩ := sequence_effect current
  refine ⟨path, next, ?_, ⟨ip, back, ?_, ?_, ?_, ?_⟩⟩
  · rw [execBlock, sequence_instructions, mem]
  · rw [keep _ (by decide) (by decide), execBlock, sequence_instructions]
    simp (config := {decide := true}) [sequenceOps, run, Instruction.step, reg_put, reg_advance, show current.reg 2#5 = frame s from sp]
  · rw [keep _ (by decide) (by decide), execBlock, sequence_instructions, dst]
    rfl
  · rw [keep _ (by decide) (by decide), execBlock, sequence_instructions, value, result]
  · rw [keep _ (by decide) (by decide), execBlock, sequence_instructions, width]
    rfl

end Discv5.ChallengeNew.RISCV64
