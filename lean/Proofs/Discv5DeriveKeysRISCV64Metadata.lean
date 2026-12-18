import Proofs.Discv5DeriveKeysRISCV64Arguments
import Proofs.Discv5DeriveKeysMetadata

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64

def work (s : CPU) : Address := s.reg 2 + 112#64

def Setup.stage : Setup → Stage
  | .salt => .salt
  | .extract => .extract
  | .label => .label
  | .ids => .ids
  | .expand => .expand

theorem Entered.metadata {s t : CPU} (h : Entered s t) :
    Updated .secret (saveFrame s) t.mem (work t) := by
  have updated := Stage.updated .secret (saveFrame s) (frameSP s + 112#64)
  simpa only [work, h.stack, h.memory, preparedMemory, Stage.update, putHeader, Width.store,
    BitVec.add_assoc, BitVec.reduceAdd] using updated

theorem Prepared.metadata {b : Setup} {s t : CPU} (h : Prepared b s t) :
    Updated b.stage s.mem t.mem (work t) := by
  have updated := Stage.updated b.stage s.mem (work s)
  cases b <;>
    simpa only [work, h.stack, h.memory, Setup.stage, Setup.memory, Stage.update, putHeader, Width.store,
      BitVec.add_assoc, BitVec.reduceAdd] using updated

end Discv5.DeriveKeys.RISCV64
