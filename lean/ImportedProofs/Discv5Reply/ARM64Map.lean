import ImportedProofs.Discv5Reply.ARM64Read

namespace Discv5.MsgFinish.ARM64
open Discv5.Baseline
open Arm64

/-- Image placement and machine permissions for the resolved first call. -/
structure ReplyMapping (s : State) (image : Address → Prop) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  headerImage : RLPHeader.ARM64.ImageLoaded (headerTarget s.pc) s.mem
  copyImage : Copy.ARM64.ImageLoaded (copyTarget s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleesBelow : 0x2480 ≤ s.pc.toNat
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  inputRead : ∀ i < (input s).size, s.mem.canRead ((input s).base + BitVec.ofNat 64 i) 1 = true
  outputWrite : s.mem.canWrite (output s).base (output s).size = true
  returnOutside : ∀ loan ∈ code s, ¬loan.Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  text : ∀ reg ∈ code s, ∀ q, reg.Contains q → image q

end Discv5.MsgFinish.ARM64

namespace Discv5.Reply.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

theorem finish_entry (h : Args l r s) (g : Space l i r code)
    (m : MsgFinish.ARM64.ReplyMapping s code)
    (live : s.status = .Running) :
    MsgFinish.ARM64.Entry s := by
  have low : 96 ≤ s.sp.toNat := h.sp.symm ▸ h.room.trans g.valid.stackRoom
  have bound := g.input_end
  rw [← h.work,← g.count,← h.length] at bound
  refine ⟨live,m.callerImage,m.headerImage,m.copyImage,m.callerValid,
    m.calleesBelow,low,h.aligned g,m.stackRead,m.stackWrite,
    bound,h.lengthFits g,m.inputRead,m.outputWrite,?_,
    ?_,m.returnOutside,m.returnAligned,m.returnExecutable⟩
  · intro reg member q hit st
    have stack := h.stack_in g st
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with mem|rfl|rfl
    · exact (g.text q (m.text _ mem q hit)).2 (.inl stack)
    · exact g.valid.stackScratch q ⟨stack,h.scratch_in g hit⟩
    · exact g.valid.stackScratch q ⟨stack,h.scratch_out g hit⟩
  · intro reg member q hit dst
    have scratch := h.scratch_out g dst
    exact (g.text q (m.text _ member q hit)).2 (.inr (.inr (.inl scratch)))

end Discv5.Reply.ARM64
