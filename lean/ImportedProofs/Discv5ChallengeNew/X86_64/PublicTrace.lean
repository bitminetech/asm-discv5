import ImportedProofs.Discv5ChallengeNew.X86_64.PublicInputs
import ImportedProofs.Discv5ChallengeNew.X86_64.Flatten

namespace Discv5.ChallengeNew.X86_64

open X86

theorem PublicInputs.prologue {s t : Cpu} (same : PublicInputs s t) :
    prologueEvents s = prologueEvents t := by
  simp only [prologueEvents, atOffset, rootAddress, same.base, same.stack, same.scratchBase]

theorem PublicInputs.child {s t : Cpu} (same : PublicInputs s t) (kind : Child) :
    kind.events s = kind.events t := by
  simp only [Child.events, same.base, same.callSlot]

theorem PublicInputs.clock {s t : Cpu} (same : PublicInputs s t) :
    clockEvents s = clockEvents t := by
  simp only [clockEvents, atOffset, clockAddress, timestampBytes, part, writtenSlot,
    same.base, same.scratchBase, same.slot]

theorem PublicInputs.nonce {s t : Cpu} (same : PublicInputs s t) :
    nonceEvents s = nonceEvents t := by
  simp only [nonceEvents, headerEvent, atOffset, same.base, same.slot]

theorem PublicInputs.idNonce {s t : Cpu} (same : PublicInputs s t) :
    idNonceEvents s = idNonceEvents t := by
  simp only [idNonceEvents, headerEvent, atOffset, same.base, same.slot]

theorem PublicInputs.sequence {s t : Cpu} (same : PublicInputs s t) :
    lookupEvents s = lookupEvents t := by
  simp only [lookupEvents, atOffset, nodeAddress, tableAddress, same.base, same.matchIndex, same.stateBase]

theorem PublicInputs.finish {s t : Cpu} (same : PublicInputs s t) :
    returnEvents s = returnEvents t := by
  simp only [returnEvents, atOffset, same.base, same.stack]

theorem Execution.public_chunks {s t u v : Cpu} {sha d a b}
    (same : PublicInputs s t) (le : Entry s sha d a) (re : Entry t sha d b)
    (left : Execution s sha d a u) (right : Execution t sha d b v) :
    left.chunks = right.chunks := by
  obtain ⟨sender, endpoint, iv, protocol, nonce, idNonce, find, store⟩ := left.public_calls same le re right
  simp only [Execution.chunks, same.prologue, same.child, same.clock, same.nonce, same.idNonce, same.sequence,
    same.finish, same.base, sender, endpoint, iv, protocol, nonce, idNonce, find, store]

end Discv5.ChallengeNew.X86_64
