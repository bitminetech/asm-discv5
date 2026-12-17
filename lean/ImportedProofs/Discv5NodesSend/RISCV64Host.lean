import ImportedProofs.Discv5OnTalkReq.RISCV64Host
import ImportedProofs.Discv5NodesSend.RISCV64Identifier
import ImportedProofs.Discv5NodesSend.RISCV64Encode
import ImportedProofs.Discv5NodesSend.RISCV64Next

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

structure Parameters (l : Layout) (r : Request) (dest ret : Address) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some dest
  link : Discv5.LogDistance.RISCV64.link s = ret
  sp : s.regs.get? .x2 = some (level l)
  work : s.regs.get? .x10 = some l.scratch.base
  kind : s.regs.get? .x11 = some 4
  last : s.regs.get? .x12 = some ((Reply.payload l).base + BitVec.ofNat 64 (response r).payload.length)
  linkReg : s.regs.get? .x1 = some ret
  saved : ∀ j < 13, ∃ w, savedGpr s j = some w

theorem Here.reply (o : Start p base l i r code initial)
    (w : Here p base l r code initial r.records.length (response r).payload 42 s)
    (g : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)) :
    BodyReplay base (link initial) s (replyEvents base) (replyCall s base l.scratch.base (atField l (response r).payload.length)) ∧
    Parameters l r (childPC base .reply) (sitePC base 46) (replyCall s base l.scratch.base (atField l (response r).payload.length)) ∧
    fixedRegs (replyCall s base l.scratch.base (atField l (response r).payload.length)) = fixedRegs initial ∧
    KeptBytes l i r code (ramView p initial) (ramView p (pushState p initial base 13)) (ramView p (replyCall s base l.scratch.base (atField l (response r).payload.length))) := by
  have path := reply_call g w.pc w.work w.ptr (o.aligned .reply)
  have saved : Carried (replyCall s base l.scratch.base (atField l (response r).payload.length)) := by
    apply w.carried.transfer
    intro u hu
    obtain ⟨pc,ra,np,tmp,a0,a1,a2,a7⟩ := hu
    unfold replyCall called
    all_goals
      repeat first
        | rw [read_put_other _ _ _ _ pc]
        | rw [read_put_other _ _ _ _ ra]
        | rw [read_put_other _ _ _ _ np]
        | rw [advance_other _ _ _ _ _ pc a0 np]
        | rw [advance_other _ _ _ _ _ pc a1 np]
        | rw [advance_other _ _ _ _ _ pc a2 np]
  have ra : (replyCall s base l.scratch.base (atField l (response r).payload.length)).regs.get? .x1 = some (sitePC base 46) := by
    unfold replyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨path.1,⟨read_put _ _ _,?_,?_,?_,?_,?_,ra,?_⟩,?_,retained o.space o.input o.save w.frame w.stored⟩
  · unfold link; rw [ra]; rfl
  · unfold replyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.sp
  · unfold replyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  · unfold replyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  · unfold replyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]; rfl
  · intro j hj
    by_cases zero : j = 0
    · subst j; exact ⟨_,ra⟩
    exact saved j hj zero
  · refine Eq.trans ?_ w.fixed
    unfold fixedRegs replyCall called advanceData
    apply Prod.ext
    all_goals dsimp only
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]

variable {dest ret : Address} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}

theorem establish (g : Space l i r code) (a : l.isa = .riscv64)
    (u : Parameters l r dest ret s)
    (input : Reply.Before (ramView p s) l i)
    (fields : Copy.ARM64.readBytes (ramView p s) (Reply.payload l).base
      (response r).payload.length = (response r).payload)
    (m : Reply.RISCV64.TalkHost dest g.inner.valid c s) :
    Reply.RISCV64.Entry dest (response r) c s := by
  have width : (Reply.upper l).bytes = 112 := by rw [Reply.upper,a]
  have top : (stackPointer s) = level l := by unfold stackPointer; rw [u.sp]; rfl
  have low : 112 ≤ (stackPointer s).toNat := by rw [top,g.level_nat,width]; omega
  have stackEq : (Bucket.RISCV64.stack s).base = l.sp := by
    change (stackPointer s) - 112#64 = l.sp
    rw [top,level,width]
    exact BitVec.add_sub_cancel _ 112#64
  have align : (stackPointer s).toNat % 16 = 0 := by
    have h := g.inner.valid.stackAlign
    have n : l.linkBytes = 0 := by rw [Layout.linkBytes,a]; rfl
    rw [top,g.level_nat,width]
    omega
  have save : Reply.RISCV64.SaveEntry p s dest :=
    ⟨u.pc,u.sp.trans (congrArg some top.symm),low,align,u.saved,m.callerValid,m.alignment,
      m.outside,m.callerLoaded,m.profile,m.fetchRam,m.stackWriteRam,m.normal,m.contiguous,m.disjoint⟩
  have origin : Reply.RISCV64.Start p dest l i (response r) (loan l code) s :=
    ⟨g.inner,save,a,stackEq,u.work,u.kind,u.last,input,fields,m.image,m.distinct,m.aligned,m.prepare⟩
  exact ⟨⟨origin,m.finish,m.target,m.returnPC,m.host,m.region,m.exit⟩,m.fetch,m.data⟩

end Discv5.NodesSend.RISCV64
