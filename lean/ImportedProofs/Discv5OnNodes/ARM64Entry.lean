import ImportedProofs.Discv5OnNodes.ARM64Header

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

variable {parsed : Parsed (visitLayout l i j x)}

def record_list (v : (visitLayout l i j x).Valid)
    (header : NodesRecord.ARM64.HeaderEntry (visitLayout l i j x) s)
    (fields : Fields parsed s.mem) (host : NodesRecord.ARM64.VisitHost (visitLayout l i j x) s image parsed)
    (desc : NodesRecord.Descriptor (visitLayout l i j x)) (eq : parsed.item = some desc) :
    NodesRecord.ARM64.ListGrant desc s image := by
  have len := fields.length desc eq
  refine ⟨host.readLength desc eq,by exact len,?_⟩
  intro small
  let service := host.load desc eq small
  have loc := fields.offset desc eq small
  exact ⟨⟨v,header,fields.wire desc eq small,host.readLength desc eq,by exact len,
    service.readOffset,by exact loc,
    service.text,service.textStack,service.textState,service.copy,service.decoder,service.returnSite⟩,
    service.filter,service.writes⟩

def record_entry (space : Space l d (reserve l code))
    (arch : l.isa = .arm64) (v : (visitLayout l i j x).Valid)
    (ready : AtChild l s) (args : RecordArgs l i j s)
    (core : Core s.mem l d) (src : Sources l i s.mem)
    (fields : Fields parsed s.mem) (host : NodesRecord.ARM64.VisitHost (visitLayout l i j x) s image parsed) :
    NodesRecord.ARM64.Entry (visitLayout l i j x) s image := by
  have header := record_header arch v ready args fields host.access
  exact ⟨v,header,sought (reader s) s.mem l i,
    src.init (record_views s) space.valid core j x,parsed.item,parsed.bytes,
    record_list v header fields host⟩

end Discv5.OnNodes.ARM64
