import ImportedProofs.Discv5OnNodes.Bridge
import ImportedProofs.Discv5OnNodes.X86_64PairVisit

noncomputable section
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

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem Entry.at_record (g : Entry auth c)
    (prior : Context l i d code initial (.visit j x) s)
    (call : Handoff l code initial s u (childPC initial.rip .nodes_record) (sitePC initial.rip 70))
    (e : NodesRecord.X86_64.Entry (visitLayout l i j x) u c.image) :
    RecordAgreement (NodesRecord.inputAt (visitLayout l i j x) (reader u) e.request)
      (accumulated (seed l i (reader initial) (byteView initial.mem)) i.query j) := by
  obtain ⟨hit,amount,loop,_,source⟩ := prior
  have kept := source.keep loop (record_views u) call.setup.same
  have now := loop.keep (record_views u) call.setup.same
  exact kept.compare now hit (record_views initial) (g.rows loop.selected).1 (request_at e)

variable {image' : ENRDecode.X86_64.LinkLayout}

open Reference.MsgField (subtreeRecords)

theorem visit_registers (pre : Inv l i d code initial (.visit j x) s) :
    (nodes_recordCall initial.rip s).regs =
      ⟨0,lookupAddr l i,(record l (indexOf i)).base,(record l (indexOf i)).base,
       top l - 8,num (j + subtreeRecords x),OnPong.location l i.query j,l.scratch.base,
       0,0,0,0,num (stop i.query),OnPong.origin l i.query,lookupAddr l i,l.scratch.base⟩ := by
  obtain ⟨pin,_,row⟩ := pre
  change X86.Regs.mk 0 s.regs.r14 s.regs.rbx s.regs.rbx (s.regs.rsp-8) s.regs.rbp
    s.regs.rsi s.regs.r15 0 0 0 0 s.regs.r12 s.regs.r13 s.regs.r14 s.regs.r15 = _
  rw [row.request,row.index,row.limit,row.origin,row.lookup,row.item,pin.sp,pin.work]

structure DecoderGrants (e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image) (f : NodesRecord.X86_64.Entry (visitLayout l i j x) t image') : Prop where
  authorities : ∀ d (ka : e.item = some d) (kb : f.item = some d) (small : d.wire.size ≤ 300),
    let a := ((e.list d ka).load small).e.decoder
    let b := ((f.list d kb).load small).e.decoder
    a.caller = b.caller ∧ a.point = b.point ∧ a.verify = b.verify

theorem DecoderGrants.complete
    {e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image}
    {f : NodesRecord.X86_64.Entry (visitLayout l i j x) t image'}
    (ctx : DecoderGrants e f) (regs : s.regs = t.regs) (table : OnAddNode.X86_64.PublicTable ((reader s).table l.scratch.base) ((reader t).table l.scratch.base))
    (h : RecordAgreement (NodesRecord.inputAt (visitLayout l i j x) (reader s) e.request)
      (NodesRecord.inputAt (visitLayout l i j x) (reader t) f.request)) :
    RecordData e f :=
  ⟨regs,table,h.row,h.used,ctx.authorities⟩

end Discv5.OnNodes.X86_64
