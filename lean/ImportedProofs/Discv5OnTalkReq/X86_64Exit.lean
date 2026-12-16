import ImportedProofs.Discv5OnTalkReq.X86_64Recovery

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

theorem Start.loaded (o : Start l i id code initial)
    (same : ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q)
    : ImageLoaded initial.rip s.mem := by
  unfold ImageLoaded
  have loaded := o.entry.ownImage
  unfold ImageLoaded at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro j fit
  exact congrArg UInt8.ofBitVec
    (same _ (o.image _ (Bucket.X86_64.offset_in o.entry.codeValid (List.mem_range.mp fit))))

theorem leave (o : Start l i id code initial)
    (u : Parameters l id (childPC initial.rip .reply) (sitePC initial.rip 14) s)
    (ret : SendMessage.X86_64.Returned l s t)
    (fixed : fixedRegs s = fixedRegs initial)
    (saved : SameBytes (byteView (frameState initial).mem) (byteView t.mem) (outer l))
    (loaded : ImageLoaded initial.rip t.mem) :
    ∃ v, Replay initial.rip (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      SendMessage.X86_64.Returned l initial v := by
  obtain ⟨words,link⟩ := restore_frame o saved
  have top : t.regs.rsp = (stack initial).base := by
    rw [ret.sp,u.sp,← o.sp,BitVec.sub_add_cancel]
  have cur : Cursor initial 14 t := ⟨ret.pc.trans u.link,ret.running,loaded⟩
  obtain ⟨v,path,pc,sp',live,mem,value,regs,machine⟩ := finish o.entry cur top words o.back link
  have platform' := PacketEncode.X86_64.platform_of_kept machine
  exact ⟨v,path,mem,pc,sp',live,value.trans ret.value,regs,platform'.trans (ret.fixed.trans fixed)⟩

end Discv5.OnTalkReq.X86_64
