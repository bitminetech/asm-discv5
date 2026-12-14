import ImportedProofs.Discv5ChallengeNew.RISCV64.ClockSetup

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

def relativeSource (t : CPU) := protocolUpper (execBlock protocolDestinationBlock t)
def protocolReady (t : CPU) := execBlock protocolSourceBlock (relativeSource t)
def protocolNext (linked : LinkedImage) (t : CPU) := enteredState linked 3 (protocolReady t)
def protocolCode := protocolDestinationBlock.map (·.instr) ++
  ([protocolSite.instr] ++ protocolSourceBlock.map (·.instr))

theorem protocol_local (entry : Entry layout ordinary p linked s initial)
    (resources : StageResources linked s current)
    (pc : current.pc = wrappedAddress linked + 92#64) :
    ∃ obs, LocalPath (wrappedAddress linked) current protocolCode obs (protocolReady current) ∧
      (protocolReady current).pc = callPC linked 3 ∧
      (execBlock protocolDestinationBlock current).pc = wrappedAddress linked + 96#64 := by
  obtain ⟨fit, align⟩ := code_geometry linked
  obtain ⟨first, pos, loaded, exec⟩ := linear_replay block_spans.2.2.2.1 (fun _ h => member_slice h)
    fit align pc (resources.loaded entry) (resources.exec entry) (by rw [protocolDestination_accesses]; simp)
  have middle := protocol_path fit align pos loaded exec
  have after : (relativeSource current).pc = wrappedAddress linked + 100#64 := by
    change (execBlock protocolDestinationBlock current).pc + 4#64 = _
    rw [pos, BitVec.add_assoc]
    rfl
  obtain ⟨last, ip, _, _⟩ := linear_replay block_spans.2.2.2.2.1 (fun _ h => member_slice h)
    fit align after loaded exec (by rw [protocolSource_accesses]; simp)
  exact ⟨_, first.append (middle.append last), ip, pos⟩

theorem protocol_regs (locals : Locals s current) :
    Locals s (protocolReady current) ∧
    (protocolReady current).reg 10 = s.reg 11 + 88#64 ∧
    (protocolReady current).reg 12 = 6#64 ∧ (protocolReady current).mem = current.mem := by
  have fixed : ∀ r : Reg, r ≠ 0#5 → r ≠ 11#5 → r ≠ 12#5 →
      (protocolReady current).reg r = (execBlock protocolDestinationBlock current).reg r := by
    intro r live a b
    rw [protocolReady, execBlock, protocolSource_instructions]
    simp [protocolSourceOps, relativeSource, protocolUpper, run, Instruction.step, reg_put, reg_advance,
      live, a, b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply locals_after locals <;> rw [fixed _ (by decide) (by decide) (by decide), execBlock,
      protocolDestination_instructions] <;> simp (config := {decide := true})
        [protocolDestinationOps, run, Instruction.step, reg_put, reg_advance]
  · rw [fixed _ (by decide) (by decide) (by decide), execBlock, protocolDestination_instructions,
      (protocolDestination_effect _).1, locals.dst]
    rfl
  · rw [protocolReady, execBlock, protocolSource_instructions, (protocolSource_effect _).2.1]
    rfl
  · rw [protocolReady, execBlock, protocolSource_instructions, (protocolSource_effect _).2.2]
    change (execBlock protocolDestinationBlock current).mem = _
    rw [execBlock, protocolDestination_instructions, (protocolDestination_effect _).2]

theorem protocol_setup (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = resumePC linked Draw.iv.index) (locals : Locals s current)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ child, ExecutionAt plan (s.reg 1) start m (protocolCode ++ [(edge 3).instr]) child ∧
      CallerState layout ordinary linked s initial child (protocolNext linked current) ∧
      Locals s (protocolNext linked current) ∧ CopyArgs linked s (protocolNext linked current) .protocol ∧
      (protocolNext linked current).mem = current.mem ∧ NativeEffects m child := by
  obtain ⟨_, path, site, upper⟩ := protocol_local entry before.resources (pc.trans (by cases linked <;> rfl))
  obtain ⟨live, dst, size, mem⟩ := protocol_regs locals
  obtain ⟨mid, head, ready, effects⟩ := before.blockAt entry path (before.resources.unchanged mem) plan start
  obtain ⟨child, last, state, eff⟩ := ready.callAt entry 3 site plan (start + protocolCode.length)
  obtain ⟨target, back, keep, memory⟩ := entered_arguments linked 3 (protocolReady current)
  have saved := live.enter linked 3
  refine ⟨_, head.append last, state, saved, ⟨target, back, saved.sp, ?_, ?_, ?_⟩, memory.trans mem,
    effects.trans eff⟩
  · rw [protocolNext, keep _ (by decide) (by decide), dst]
    rfl
  · rw [protocolNext, keep _ (by decide) (by decide), protocolReady, execBlock, protocolSource_instructions]
    exact protocol_address _ upper
  · rw [protocolNext, keep _ (by decide) (by decide), size]
    rfl

end Discv5.ChallengeNew.RISCV64
