import ImportedProofs.Discv5OnTalkReq.ARM64Recovery

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

theorem Start.loaded (o : Start l i id code initial)
    (same : ∀ q, code q → s.mem.read8 q = initial.mem.read8 q)
    (exec : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
    : ImageLoaded initial.pc s.mem := by
  intro j
  obtain ⟨align,_,word⟩ := o.entry.callerImage j
  refine ⟨align,exec j,Eq.trans ?_ word⟩
  have byte (k : Nat) (fit : k < 4) :
      s.mem.read8 (sitePC initial.pc j+BitVec.ofNat 64 k) =
      initial.mem.read8 (sitePC initial.pc j+BitVec.ofNat 64 k) := by
    apply same
    apply o.image
    unfold sitePC
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Bucket.ARM64.offset_in o.entry.callerCodeValid
      (by change 4*j.val+k < 88; have := j.isLt; omega)
  have zero := byte 0 (by decide)
  simp only [BitVec.add_zero] at zero
  simp only [Memory.read32,BitVec.add_zero,zero,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

theorem leave (o : Start l i id code initial)
    (u : Parameters l id (childPC initial.pc .reply) (sitePC initial.pc 15) s)
    (ret : SendMessage.ARM64.Returned l s t)
    (fixed : fixedRegs s = fixedRegs initial)
    (saved : SameBytes (pushed initial 6).mem t.mem (outer l))
    (loaded : ImageLoaded initial.pc t.mem)
    (read : ∀ q, (stack initial).Contains q → t.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      SendMessage.ARM64.Returned l initial v := by
  have eq : (pushed initial 6).mem = spilled initial := by
    unfold spilled privateSP
    exact (setup_cursor initial).2.2.1
  rw [eq] at saved
  have restore := restore_frame (s := t) o.entry o.parent loaded saved read
  have top := (ret.sp.trans u.sp).trans o.sp.symm
  have cur : AfterCursor initial 15 t := ⟨ret.pc.trans u.link,ret.running,restore,top⟩
  obtain ⟨v,path,pc,sp',live,mem,value,regs,r18,machine⟩ := finish o.entry cur
  have platform' := PacketEncode.ARM64.platform_of_kept machine r18
  exact ⟨v,path,mem,pc,sp',live,value.trans ret.value,regs,platform'.trans (ret.fixed.trans fixed)⟩

end Discv5.OnTalkReq.ARM64
