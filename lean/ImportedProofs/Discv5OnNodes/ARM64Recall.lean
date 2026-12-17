import ImportedProofs.Discv5OnNodes.ARM64Args

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

theorem loadId_count (ret : Returned (load_beCall initial.pc s) t) :
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) := by
  · exact ret.saved 25 (by decide) (by decide)

theorem loadId_root (ret : Returned (load_beCall initial.pc s) t) :
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  · exact ret.saved 24 (by decide) (by decide)

theorem identify_count (ret : Returned (request_matchCall initial.pc s) t) :
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) := by
  · exact ret.saved 25 (by decide) (by decide)

theorem identify_root (ret : Returned (request_matchCall initial.pc s) t) :
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  · exact ret.saved 24 (by decide) (by decide)

theorem recordsField_count (ret : Returned (msg_field_2Call initial.pc s) t) :
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) := by
  · exact ret.saved 25 (by decide) (by decide)

end Discv5.OnNodes.ARM64
