import ImportedProofs.Discv5LookupAdvance.Octets
import Proofs.Discv5CandidateInsertX86_64CloserReference
import ImportedProofs.Discv5LookupAdvance.X86_64Return
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

open LogDistance.X86_64 (readNodeId idWord)

theorem identity_word {q : Address} {id : LogDistance.NodeId}
    (h : Identified (byteView s.mem) q id) (k : Nat) (hk : k < 4) :
    idWord s.mem q k = id.extractLsb' ((3-k)*64) 64 := by
  rw [idWord,CandidateInsert.X86_64.swap_octets,byteView_read64]
  exact h.word k hk

theorem identity_value {q : Address} {id : LogDistance.NodeId}
    (h : Identified (byteView s.mem) q id) : readNodeId s.mem q = id := by
  rw [readNodeId,identity_word h 0 (by decide),identity_word h 1 (by decide),
    identity_word h 2 (by decide),identity_word h 3 (by decide)]
  exact four_words id

end Discv5.LookupAdvance.X86_64
