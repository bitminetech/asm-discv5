import ImportedProofs.Discv5ChallengeNew.RISCV64.SenderSetup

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

def enterEndpoint (linked : LinkedImage) (t : CPU) :=
  enteredState linked 1 (execBlock endpointBlock t)

theorem endpoint_locals (locals : Locals s current) :
    Locals s (execBlock endpointBlock current) := by
  rw [execBlock, endpoint_instructions]
  rcases locals with ⟨sp, dst, root, temp, ctx⟩
  constructor <;> simp (config := {decide := true}) only [endpointOps, run, List.foldl_cons,
    List.foldl_nil, Instruction.step, reg_advance, reg_put, if_false] <;> assumption

theorem endpoint_setup (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = resumePC linked Field.sender.index)
    (locals : Locals s current) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ child, ExecutionAt plan (s.reg 1) start m (setupCode endpointBlock 1) child ∧
      CallerState layout ordinary linked s initial child (enterEndpoint linked current) ∧
      Locals s (enterEndpoint linked current) ∧ CopyArgs linked s (enterEndpoint linked current) .endpoint ∧
      (enterEndpoint linked current).mem = current.mem ∧ NativeEffects m child := by
  have ip : current.pc = wrappedAddress linked + 54#64 := pc.trans (by cases linked <;> rfl)
  obtain ⟨fit, align⟩ := code_geometry linked
  obtain ⟨path, next, _, _⟩ := linear_replay block_spans.2.1 (fun _ h => member_slice h) fit align ip
    (before.resources.loaded entry) (before.resources.exec entry) (by rw [endpoint_accesses]; simp)
  obtain ⟨dst, src, size, mem⟩ := endpoint_effect current
  have unchanged : (execBlock endpointBlock current).mem = current.mem := by
    rw [execBlock, endpoint_instructions, mem]
  obtain ⟨child, run, after, effects⟩ := before.setupAt entry endpointBlock 1 path
    (before.resources.unchanged unchanged) next plan start
  obtain ⟨target, back, keep, memory⟩ := entered_arguments linked 1 (execBlock endpointBlock current)
  have live := (endpoint_locals locals).enter linked 1
  refine ⟨_, run, after, live, ⟨target, back, live.sp, ?_, ?_, ?_⟩, memory.trans unchanged, effects⟩
  · unfold enterEndpoint
    rw [keep _ (by decide) (by decide), execBlock, endpoint_instructions, dst, locals.dst]
    rfl
  · unfold enterEndpoint
    rw [keep _ (by decide) (by decide), execBlock, endpoint_instructions, src, locals.ctx]
    rfl
  · unfold enterEndpoint
    rw [keep _ (by decide) (by decide), execBlock, endpoint_instructions, size]
    rfl

end Discv5.ChallengeNew.RISCV64
