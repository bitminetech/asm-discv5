import ImportedProofs.Discv5OnPong.X86_64SaveArgs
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

theorem writePort_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .writePort s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .writePort) s (Inv l i d code initial .version) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,port,slotReg,res⟩ := w
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (baseAt l d 16) 8) l.actions :=
    piece_in o.before.valid res.changed.room (by decide : 16+8 ≤ 80) (by decide)
  have free (z : Nat) (hz : z < 8) : ¬ (callerCode initial).Contains ((baseAt l d 16)+BitVec.ofNat 64 z) :=
    fun hit => o.envelope.apart _ (.inl (o.image _ hit)) (.inr (.inr (area.2 _ (in_word area.1 hz))))
  rw [← byteView_read64] at port
  obtain ⟨pathA,curA⟩ := takeAction_run o.entry (h.cursor o guard) (by rw [BitVec.add_zero,h.sp]) port
  have step := travel_takeAction initial.rip (portOf i) s
  have pin := step.pins h curA.pc
  have dst : (takeActionState initial.rip (portOf i) s).regs.r12 = (slot l d).base := slotReg
  have word : (takeActionState initial.rip (portOf i) s).regs.rax = (portOf i) := rfl
  obtain ⟨pathB,_⟩ := portWrite_run o.entry curA
    (show (takeActionState initial.rip (portOf i) s).regs.r12 + 16#64 = baseAt l d 16 by rw [dst]; rfl)
    word free
  obtain ⟨patch,pins⟩ := edit o (portOf i) (sitePC initial.rip 62) area pin
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,selected,seq,
    req,loc,len,
    ptr,
    size,
    dst,
    (byteView s.mem),res,patch⟩

end Discv5.OnPong.X86_64
