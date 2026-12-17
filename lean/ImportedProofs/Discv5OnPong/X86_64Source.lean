import ImportedProofs.Discv5OnPong.X86_64Protocol
namespace Discv5.OnPong.X86_64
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

variable {c : Driver l i d code initial}

theorem payload_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .payload s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .payload) s (Inv l i d code initial .copyIP) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty⟩ := w
  let word := OnPong.start (byteView s.mem) (ipRoot l i.query)
  have raw : s.mem.readSize .q ((ipRoot l i.query)+8#64) = word := by rw [byteView_read64]; rfl
  obtain ⟨one,ca⟩ := ipStart_run o.entry (h.cursor o guard)
    (show s.regs.r13 + 8#64 = ((ipRoot l i.query)+8#64) by rw [ptr]) raw
  obtain ⟨two,cb⟩ := ipSource_run o.entry ca
  have step := (travel_ipStart initial.rip word s).trans
    (travel_ipSource initial.rip (ipStartState initial.rip word s))
  have pins := step.pins h cb.pc
  apply local_step (one.append two) (by intro e; cases e)
  refine ⟨pins,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty,?_,?_⟩
  · change s.regs.r12 + 32 = baseAt l d 32
    rw [slotReg]
    rfl
  · change s.regs.r15 + word + 9408#64 = l.scratch.base + 9408#64 + word
    rw [h.work,BitVec.add_assoc,BitVec.add_comm word,BitVec.add_assoc]

end Discv5.OnPong.X86_64
