import Proofs.Discv5DeriveKeysARM64Arguments
import Proofs.Discv5DeriveKeysMetadata

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.HMACSHA256.ARM64 (frameMem)

def work (s : State) : Address := s.sp

def Setup.stage : Setup → Stage
  | .salt => .salt
  | .extract => .extract
  | .label => .label
  | .ids => .ids
  | .expand => .expand

theorem Entered.metadata {s t : State} (h : Entered s t) :
    Updated .secret (frameMem s 96) t.mem (work t) := by
  have updated := Stage.updated .secret (frameMem s 96) (frameSP s)
  simpa only [work, h.stack, h.memory, preparedMemory, Stage.update, putHeader,
    BitVec.add_assoc, BitVec.reduceAdd] using updated

theorem Prepared.metadata {b : Setup} {s t : State} (h : Prepared b s t) :
    Updated b.stage s.mem t.mem (work t) := by
  have updated := Stage.updated b.stage s.mem (work s)
  cases b <;>
    simpa only [work, h.stack, h.memory, Setup.stage, Setup.memory, Stage.update, putHeader,
      BitVec.add_assoc, BitVec.reduceAdd] using updated

end Discv5.DeriveKeys.ARM64
