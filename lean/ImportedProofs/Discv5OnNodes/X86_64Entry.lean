import ImportedProofs.Discv5OnNodes.X86_64Header

namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {parsed : Parsed (visitLayout l i j x)}

def record_list (v : (visitLayout l i j x).Valid)
    (header : NodesRecord.X86_64.HeaderEntry (visitLayout l i j x) s)
    (fields : Fields parsed (byteView s.mem)) (host : NodesRecord.X86_64.VisitHost (visitLayout l i j x) s image parsed)
    (desc : NodesRecord.Descriptor (visitLayout l i j x)) (eq : parsed.item = some desc) :
    NodesRecord.X86_64.ListGrant desc s image := by
  have len := fields.length desc eq
  refine ⟨host.short desc eq,by rw [byteView_read64]; exact len,?_⟩
  intro small
  let service := host.load desc eq small
  have loc := fields.offset desc eq small
  exact ⟨⟨v,header,fields.wire desc eq small,host.short desc eq,by rw [byteView_read64]; exact len,
    by rw [byteView_read64]; exact loc,
    service.text,service.textStack,service.textState,service.copyValid,service.decodeValid,service.copyGrants,service.copy,service.decoder,service.returnSite⟩,
    service.filter,service.writes⟩

def record_entry (g : Bounds l code) (space : Space l d (reserve l code))
    (arch : l.isa = .x86_64) (v : (visitLayout l i j x).Valid)
    (ready : AtChild l s) (args : RecordArgs l i j s)
    (core : Core (byteView s.mem) l d) (src : Sources l i (byteView s.mem))
    (fields : Fields parsed (byteView s.mem)) (host : NodesRecord.X86_64.VisitHost (visitLayout l i j x) s image parsed) :
    NodesRecord.X86_64.Entry (visitLayout l i j x) s image := by
  have header := record_header g arch v ready args fields host.access
  exact ⟨v,header,sought (reader s) (byteView s.mem) l i,
    src.init (record_views s) space.valid core j x,parsed.item,parsed.bytes,
    record_list v header fields host⟩

end Discv5.OnNodes.X86_64
