import ImportedProofs.Discv5OnPong.X86_64Store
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

theorem version_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .version s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .version) s (Inv l i d code initial .payload) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,m,res,first⟩ := w
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (baseAt l d 24) 8) l.actions :=
    piece_in o.before.valid res.changed.room (by decide : 24+8 ≤ 80) (by decide)
  have free (z : Nat) (hz : z < 8) : ¬ (callerCode initial).Contains ((baseAt l d 24)+BitVec.ofNat 64 z) :=
    fun hit => o.envelope.apart _ (.inl (o.image _ hit)) (.inr (.inr (area.2 _ (in_word area.1 hz))))
  obtain ⟨one,ca⟩ := versions_run o.entry (h.cursor o guard)
  have arg : (versionsState initial.rip s).regs.r14 = (BitVec.ofNat 64 (octets i)) := size
  obtain ⟨two,cb⟩ := family_run o.entry ca arg rfl rfl
  have value : familyValue (BitVec.ofNat 64 (octets i)) = (seen i).family := by
    have width := loc.size
    rw [Observation.family,len]
    rw [len] at width
    rcases width with four|six
    · rw [four]; rfl
    · rw [six]; rfl
  have word : (familyState initial.rip (BitVec.ofNat 64 (octets i)) (versionsState initial.rip s)).regs.rax = (seen i).family := value
  have dst : (familyState initial.rip (BitVec.ofNat 64 (octets i)) (versionsState initial.rip s)).regs.r12 = (slot l d).base := slotReg
  obtain ⟨three,_⟩ := versionWrite_run o.entry cb
    (show (familyState initial.rip (BitVec.ofNat 64 (octets i)) (versionsState initial.rip s)).regs.r12 + 24#64 = baseAt l d 24 by rw [dst]; rfl)
    word free
  have step := (travel_versions initial.rip s).trans (travel_family initial.rip (BitVec.ofNat 64 (octets i)) (versionsState initial.rip s))
  obtain ⟨patch,pins⟩ := edit o (seen i).family (sitePC initial.rip 67) area (step.pins h cb.pc)
  rw [step.data] at patch
  obtain ⟨addressed,empty⟩ := res.set o.before.valid o.envelope first patch
  apply local_step ((one.append two).append three) (by intro e; cases e)
  exact ⟨pins,selected,seq,req,loc,len,ptr,size,dst,addressed,empty⟩

end Discv5.OnPong.X86_64
