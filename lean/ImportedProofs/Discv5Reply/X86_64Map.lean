import ImportedProofs.Discv5Reply.X86_64Read

namespace Discv5.MsgFinish.X86_64
open Discv5.Baseline
open X86

/-- Image placement and machine permissions for the resolved first call. -/
structure ReplyMapping (authority : Authority) (s : Cpu) (image : Address → Prop) : Prop where
  callerImage : ImageLoaded s.rip s.mem
  headerImage : RLPHeader.X86_64.ImageLoaded (headerTarget s.rip) s.mem
  copyImage : Copy.X86_64.ImageLoaded (copyTarget s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeBelow : 9136 ≤ s.rip.toNat
  codeExecutable : ∀ loan ∈ code s, ∀ a, loan.Contains a → authority.executable a
  inputReadable : ∀ a, (input s).Contains a → authority.readable a
  stackReadable : ∀ a, (stack s).Contains a → authority.readable a
  stackWritable : ∀ a, (stack s).Contains a → authority.writable a
  returnReadable : ∀ a, (returnSlot s).Contains a → authority.readable a
  outputWritable : ∀ a, (output s).Contains a → authority.writable a
  returnCanonical : canonical (continuation s) = true
  callerCanonical : ∀ i < 135, canonical (s.rip + BitVec.ofNat 64 i) = true
  headerCanonical : ∀ i < 70, canonical (headerTarget s.rip + BitVec.ofNat 64 i) = true
  copyCanonical : ∀ i < Copy.Image.x86_64.length, canonical (copyTarget s.rip + BitVec.ofNat 64 i) = true
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  nestedStackCanonical : canonical (s.regs.rsp - 56#64) = true
  returnExecutable : authority.executable (continuation s)
  returnSeparate : ∀ loan ∈ code s, ¬loan.Contains (continuation s)
  text : ∀ reg ∈ code s, ∀ q, reg.Contains q → image q

end Discv5.MsgFinish.X86_64

namespace Discv5.Reply.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

theorem Args.slot_in (h : Args l r s) (g : Space l i r code) {q}
    (hit : (MsgFinish.X86_64.returnSlot s).Contains q) : l.stack.Contains q := by
  have start : l.stack.base.toNat = l.sp.toNat - l.depth :=
    Layout.stack_start g.valid (Nat.le_refl _)
  have bytes : l.stack.bytes = l.depth + 8 := by
    change l.depth + l.linkBytes = _
    rw [Layout.linkBytes,h.arch]
    rfl
  have room := g.valid.stackRoom
  simp only [MsgFinish.X86_64.returnSlot,Region.Contains,h.sp] at hit
  unfold Crypto.Baseline.Region.Contains
  omega

theorem finish_entry (h : Args l r s) (g : Space l i r code)
    (m : MsgFinish.X86_64.ReplyMapping auth s code)
    (live : s.ms = none) (df : s.flags.df = false) :
    MsgFinish.X86_64.Entry auth s := by
  have low : 64 ≤ s.regs.rsp.toNat := h.sp.symm ▸ h.room.trans g.valid.stackRoom
  have bound := g.input_end
  rw [← h.work,← g.count,← h.length] at bound
  have slot : (MsgFinish.X86_64.returnSlot s).Valid := by
    have top := g.valid.stackTop
    rw [Layout.linkBytes,h.arch] at top
    rw [MsgFinish.X86_64.returnSlot,h.sp]
    exact top
  refine ⟨live,m.callerImage,m.headerImage,m.copyImage,m.callerCodeValid,
    m.calleeBelow,low,h.aligned g,df,slot,
    bound,h.lengthFits g,m.codeExecutable,m.inputReadable,m.stackReadable,
    m.stackWritable,m.returnReadable,m.outputWritable,?_,?_,
    m.returnCanonical,m.callerCanonical,m.headerCanonical,m.copyCanonical,m.returnStackCanonical,
    m.nestedStackCanonical,m.returnExecutable,m.returnSeparate⟩
  · intro reg member q hit st
    have stack := h.stack_in g st
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with mem|rfl|rfl|rfl
    · exact (g.text q (m.text _ mem q hit)).2 (.inl stack)
    · exact g.valid.stackScratch q ⟨stack,h.scratch_in g hit⟩
    · exact g.valid.stackScratch q ⟨stack,h.scratch_out g hit⟩
    · have low' : (s.regs.rsp - 64#64).toNat = s.regs.rsp.toNat - 64 :=
        BitVec.toNat_sub_of_le low
      simp only [MsgFinish.X86_64.returnSlot,Region.Contains] at hit
      simp only [MsgFinish.X86_64.stack,Region.Contains] at st
      omega
  · intro reg member q hit dst
    have scratch := h.scratch_out g dst
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with mem|rfl
    · exact (g.text q (m.text _ mem q hit)).2 (.inr (.inr (.inl scratch)))
    · exact g.valid.stackScratch q ⟨h.slot_in g hit,scratch⟩

end Discv5.Reply.X86_64
