import ImportedProofs.Discv5OnPong.ARM64SaveArgs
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

theorem writePort_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .writePort s) (guard : Guard initial s)
    (write : s.mem.canWrite (baseAt l d 16) 8 = true) :
    Total (Step c) (Audit c) (.body .writePort) s (Inv l i d code initial .version) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,port,slotReg,res⟩ := w
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (baseAt l d 16) 8) l.actions :=
    piece_in o.before.valid res.changed.room (by decide : 16+8 ≤ 80) (by decide)
  have free (z : Nat) (hz : z < 8) : ¬ (callerCode initial).Contains ((baseAt l d 16)+BitVec.ofNat 64 z) :=
    fun hit => o.envelope.apart _ (.inl (o.image _ hit)) (.inr (.inr (area.2 _ (in_word area.1 hz))))
  obtain ⟨pathA,curA⟩ := takeAction_run o.entry (h.cursor o guard)
  have step := travel_takeAction initial.pc s
  have pin := step.pins h curA.pc
  have dst : (takeActionState initial.pc s).readReg64 (.gpr 22) = (slot l d).base := slotReg
  have word : (takeActionState initial.pc s).readReg64 (.gpr 25) = (portOf i) := port
  obtain ⟨pathB,_⟩ := portWrite_run o.entry curA
    (show (takeActionState initial.pc s).readReg64 (.gpr 22) + 16#64 = baseAt l d 16 by rw [dst]; rfl)
    word write free
  obtain ⟨patch,pins⟩ := edit o (portOf i) (sitePC initial.pc 58) area pin
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,selected,seq,
    req,loc,len,
    ptr,
    size,
    dst,
    s.mem,res,patch⟩

end Discv5.OnPong.ARM64
