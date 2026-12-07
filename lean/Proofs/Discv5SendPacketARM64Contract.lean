import Proofs.Discv5SendPacketARM64Public
import Proofs.Discv5SendPacketARM64Grants

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 850000

theorem complete_contract (action : CheckedAction) (copy : CheckedCopy) {actual : Nat} {s t : State}
    {trace : Transcript} (entry : Entry actual s) (executed : Completed s t trace) :
    (∀ destination padding packet, Inputs s destination padding packet → Result s t destination padding packet) ∧ t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧ Nonvolatile s t ∧
      t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab ∧
      (∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a → t.mem.cells a = s.mem.cells a) := by
  obtain ⟨v, canonical, completed, _, result, pc, live, sp, saved, _, ctrl, symbols, outside⟩ := run action copy entry
  obtain ⟨rfl, _⟩ := completed_unique action copy entry executed completed
  exact ⟨result, pc, live, sp, saved, ctrl, symbols, outside⟩

private theorem outside_peer {s u : State} (pub : SamePublic s u) (a : Address)
    (frame : ¬ LocalWrite s a) (bytes : ¬(actionBytes s).Contains a) (count : ¬(usedWord s).Contains a) :
    ¬ LocalWrite u a ∧ ¬(actionBytes u).Contains a ∧ ¬(usedWord u).Contains a := by
  have output := output_public pub
  obtain ⟨_, sp, _, _, len, _, _, buffer, _, _⟩ := pub
  constructor
  · simpa only [LocalWrite, stack, actionStack, sp] using frame
  constructor
  · show ¬ (Region.mk (actionBytes u).base (length (packetLength u))).Contains a
    rw [← output, ← len]
    exact bytes
  · simpa only [usedWord, Discv5.Action.ARM64.countField, buffer] using count

theorem prove (action : CheckedAction) (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ _ destination padding packet entry inputs executed =>
    (complete_contract action copy entry executed).1 destination padding packet inputs
  abi := by
    intro actual s t trace entry executed
    obtain ⟨_, returned, live, sp, saved, _⟩ := complete_contract action copy entry executed
    exact ⟨live, returned, sp, saved⟩
  memorySafety := memory_grants action copy
  termination := by
    intro actual s entry
    obtain ⟨t, trace, completed, bound, _⟩ := run action copy entry
    exact ⟨t, trace, completed, bound, fun _ _ other => completed_unique action copy entry other completed⟩
  concurrency := by
    intro actual s u t trace destination padding packet left right pub _ inputs executed
    obtain ⟨v, other, ran, _, result, _⟩ := run action copy right
    have same := public_trace action copy actual s u t v trace other left right pub executed ran
    exact ⟨v, same.symm ▸ ran, result destination padding packet inputs⟩
  publicTrace := public_trace action copy
  disclosure := by
    intro actual s u t v trace other left right pub executed ran
    have eq := public_trace action copy actual s u t v trace other left right pub executed ran
    obtain ⟨_, _, _, _, _, _, _, outside⟩ := complete_contract action copy left executed
    obtain ⟨_, _, _, _, _, _, _, outside'⟩ := complete_contract action copy right ran
    refine ⟨eq, ?_⟩
    intro a frame bytes count
    obtain ⟨frame', bytes', count'⟩ := outside_peer pub a frame bytes count
    exact ⟨outside a frame bytes count, outside' a frame' bytes' count'⟩
  timing := by
    intro body actionCost copyCost actual s u t v trace other left right pub executed ran
    exact congrArg (publicCost body actionCost copyCost)
      (public_trace action copy actual s u t v trace other left right pub executed ran)
  effects := by
    intro actual s t trace entry executed
    obtain ⟨_, _, _, _, _, ctrl, symbols, _⟩ := complete_contract action copy entry executed
    exact ⟨ctrl, symbols⟩

end Discv5.SendPacket.ARM64
