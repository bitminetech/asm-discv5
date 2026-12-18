import Proofs.Discv5DeriveKeysX86_64Arguments
import Proofs.Discv5DeriveKeysMetadata

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def work (s : Cpu) : Address := s.regs.get .rsp

def Setup.stage : Setup → Stage
  | .salt => .salt
  | .extract => .extract
  | .label => .label
  | .ids => .ids
  | .expand => .expand

theorem Entered.metadata {s t : Cpu} (h : Entered s t) :
    Updated .secret (byteView (pushedMemory s 6)) (byteView t.mem) (work t) := by
  have updated := Stage.updated .secret (byteView (pushedMemory s 6)) (frameSP s)
  simpa only [work, h.stack, h.memory, preparedMemory, Stage.update, putHeader, byteView_write64,
    BitVec.add_assoc, BitVec.reduceAdd] using updated

theorem Prepared.metadata {b : Setup} {s t : Cpu} (h : Prepared b s t) :
    Updated b.stage (byteView s.mem) (byteView t.mem) (work t) := by
  have updated := Stage.updated b.stage (byteView s.mem) (work s)
  cases b <;>
    simpa only [work, h.stack, h.memory, Setup.stage, Setup.memory, Stage.update, putHeader, byteView_write64,
      BitVec.add_assoc, BitVec.reduceAdd] using updated

end Discv5.DeriveKeys.X86_64
