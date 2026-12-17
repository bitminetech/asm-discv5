import ImportedProofs.Discv5OnPong.ARM64Protocol
namespace Discv5.OnPong.ARM64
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

variable {c : Driver l i d code initial}

theorem payload_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .payload s) (guard : Guard initial s)
    (read : s.mem.canRead ((ipRoot l i.query)+8#64) 8 = true) :
    Total (Step c) (Audit c) (.body .payload) s (Inv l i d code initial .copyIP) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty⟩ := w
  let word := OnPong.start s.mem (ipRoot l i.query)
  obtain ⟨one,ca⟩ := ipStart_run o.entry (h.cursor o guard)
  have raw : (ipStartState initial.pc s).mem.read64 ((ipRoot l i.query)+8#64) = word := rfl
  have ptrA : (ipStartState initial.pc s).readReg64 (.gpr 23) = (ipRoot l i.query) := ptr
  obtain ⟨two,cb⟩ := readOffset_run o.entry ca
    (show (ipStartState initial.pc s).readReg64 (.gpr 23) + 8#64 = ((ipRoot l i.query)+8#64) by rw [ptrA]) raw read
  obtain ⟨three,cc⟩ := ipOrigin_run o.entry cb
  have step := ((travel_ipStart initial.pc s).trans (travel_readOffset initial.pc word (ipStartState initial.pc s))).trans
    (travel_ipOrigin initial.pc (readOffsetState initial.pc word (ipStartState initial.pc s)))
  have pins := step.pins h cc.pc
  apply local_step ((one.append two).append three) (by intro e; cases e)
  refine ⟨pins,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty,?_,?_⟩
  · change s.readReg64 (.gpr 22) + 32 = baseAt l d 32
    rw [slotReg]
    rfl
  · change word + 9408 + s.readReg64 (.gpr 28) = l.scratch.base + 9408#64 + word
    rw [h.work,BitVec.add_comm _ l.scratch.base,BitVec.add_comm word,BitVec.add_assoc]
    rfl

end Discv5.OnPong.ARM64
