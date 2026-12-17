import ImportedProofs.Discv5OnNodes.X86_64Invariant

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

theorem enter_rule (o : Start l i d code initial) :
    Total (Step c) (Audit auth c) (.body .enter) initial (Inv l i d code initial .idSize) := by
  have cur : Cursor initial 7 (frameState initial) :=
    ⟨(setup_cursor initial).1,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  have sp := (setup_cursor initial).2.1
  exact local_step (o.initial_path.append (setup_call o.entry cur)) (by intro e; cases e)
    ⟨⟨rfl,sp.trans o.sp,o.work,rfl,o.entry.running,fun _ _ => rfl⟩,o.save.same o.envelope,o.work⟩

theorem leave_rule (o : Start l i d code initial) (w : Inv l i d code initial .leave s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .leave) s (Inv l i d code initial .returned) := by
  obtain ⟨pin,done⟩ := w
  obtain ⟨t,path,mem,abi,_⟩ := leave o pin guard
  have same : (byteView t.mem) = (byteView s.mem) := by rw [mem]
  exact local_step path (fun _ => same) ⟨abi,by rw [same]; exact done⟩

end Discv5.OnNodes.X86_64
