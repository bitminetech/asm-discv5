import Proofs.Discv5SendPacketRISCV64Public

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

theorem Completed.returned {base : Address} {s t : Machine} {trace : Transcript} (done : Completed base s t trace) :
    t.regs.get? .PC = some (link s) := by
  cases done with
  | dropped _ _ _ _ _ _ _ _ _ pc => exact pc
  | emitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ pc => exact pc

theorem check_public (action : CheckedAction) (copy : CheckedCopy) : requirements.publicTrace := by
  intro p q e f s u base t v trace other left right pub ran peer
  exact traces_agree action left right pub
    (execution_facts action copy left ran).2 (execution_facts action copy right peer).2

theorem equal_core (action : CheckedAction) (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ _ _ _ destination padding packet entry inputs done =>
    (execution_facts action copy entry done).1.result destination padding packet inputs
  abi := by
    intro p actual s base t trace entry done
    have facts := (execution_facts action copy entry done).1
    exact ⟨done.returned, facts.stack, facts.registers⟩
  memorySafety := by
    intro p actual s base t trace entry done
    obtain ⟨facts, shape⟩ := execution_facts action copy entry done
    exact ⟨granted_trace action copy entry shape, facts.frame.stable.2, facts.unwritten⟩
  termination := by
    intro p size s base entry
    obtain ⟨t, trace, done, bound, _, shape⟩ := run action copy entry
    obtain ⟨body, invocation, zero, copied⟩ := no_early_return action entry done shape
    exact ⟨t, trace, done, bound, body, invocation, zero, copied, fun _ _ other => other.unique action entry done⟩
  concurrency := by
    constructor
    · intro p size s base t trace entry done phys ⟨a, owned, eq⟩
      have facts := (execution_facts action copy entry done).2
      exact ⟨a, footprint_protected (granted_trace action copy entry facts) owned, eq⟩
    · intro p q e f s u base t trace destination padding packet left right pub _ inputs ran
      obtain ⟨v, other, peer, _, facts, _⟩ := run action copy right
      have same := check_public action copy p q e f s u base t v trace other left right pub ran peer
      exact ⟨v, same.symm ▸ peer, facts.result destination padding packet inputs⟩
  publicTrace := check_public action copy
  disclosure := by
    intro p q e f s u base t v trace other left right pub ran peer
    have result := (execution_facts action copy left ran).1.unwritten
    have peerResult := (execution_facts action copy right peer).1.unwritten
    exact ⟨check_public action copy p q e f s u base t v trace other left right pub ran peer,
      result, peerResult⟩
  timing := by
    intro a b c d p q e f s u base t v trace other left right pub ran peer
    exact congrArg (comparableCost a b c d)
      (check_public action copy p q e f s u base t v trace other left right pub ran peer)
  effects := fun _ _ _ _ _ _ entry done => (execution_facts action copy entry done).1.frame.stable.1

end Discv5.SendPacket.RISCV64
