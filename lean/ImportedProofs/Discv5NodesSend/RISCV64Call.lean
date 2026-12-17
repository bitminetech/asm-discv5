import ImportedProofs.Discv5NodesSend.RISCV64Guard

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

variable {k : Nat} {a : Id} {rec : Record}

structure Called (p : Placement) (base : Address) (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Machine) (k : Nat) (a : Id) (j : SiteIndex) (s : Machine) : Prop extends Held p base l r code initial k a s where
  back : s.regs.get? .x1 = some (sitePC base j)

theorem Held.lease (o : Start p base l i r code initial) (h : Held p base l r code initial k a s)
    (member : rec ∈ r.records) : Lease l (ramView p s) rec :=
  ⟨(o.source.keep o.space o.save h.frame).records rec member,
    (OnTalkReq.before o.space.inner.valid o.input (stable o.space o.save h.frame)).state,
    o.space.valid.canonical rec member⟩

theorem Held.transfer (h : Held p base l r code initial k a s)
    (keep : ∀ u, DataReg u → t.regs.get? u = s.regs.get? u)
    (same : t.mem = s.mem) : Held p base l r code initial k a t := by
  have mem : ramView p t = ramView p s := by
    unfold ramView
    apply congrArg Arm64.Memory.ofFn
    funext q
    change (t.mem[(p.physical q).toNat]?).getD 0 = (s.mem[(p.physical q).toNat]?).getD 0
    rw [same]
  have fx : fixedRegs t = fixedRegs s := Prod.ext
    (keep .x3 (by unfold DataReg; decide)) (keep .x4 (by unfold DataReg; decide))
  refine ⟨(keep .x26 (by unfold DataReg; decide)).trans h.work,
    (keep .x9 (by unfold DataReg; decide)).trans h.idx,
    (keep .x18 (by unfold DataReg; decide)).trans h.limit,
    (keep .x21 (by unfold DataReg; decide)).trans h.ptr,fx.trans h.fixed,?_,?_,h.carried.transfer keep⟩
  · rw [mem]; exact h.frame
  · rw [mem]; exact h.stored

theorem Here.record (o : Start p base l i r code initial) (h : Here p base l r code initial k a 27 s)
    (member : rec ∈ r.records)
    (selector : mappedBytes (view p s) (cell l.scratch.base (index r k)) 8 = rec.selector)
    (platform : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial))
    (read : ∀ u, Kept s u → u.mem = s.mem → WordRead p u (cell l.scratch.base (index r k)))
    (m : RecordMapping p (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)) :
    BodyReplay base (link initial) s (readTrace base l.scratch.base (index r k) ++ (recordEvents base)) (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) ∧
    Called p base l r code initial k a 35 (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) ∧
    RecordArgs p l rec (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) ∧
    Discv5.Requirements.ResultRecord.RISCV64.Entry (view p (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)) (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) := by
  obtain ⟨load,kp⟩ := read_run platform h.pc h.work h.idx read selector
  have work : (picked base l.scratch.base (index r k) rec.selector s).regs.get? .x26 = some l.scratch.base := by
    unfold picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.work
  have path := record_call (fun u ku um => platform u (kp.trans ku) um)
    (base := base) (s := (picked base l.scratch.base (index r k) rec.selector s)) (read_put _ _ _) work (o.aligned .record)
  have saved : Held p base l r code initial k a (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) := by
    refine h.toHeld.transfer (t := (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)) ?_ rfl
    intro u hu
    obtain ⟨pc,ra,np,tmp,a0,a1,a2,a7⟩ := hu
    unfold recordCall called picked
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
      advance_other _ _ _ _ _ pc a0 np,
      advance_other _ _ _ _ _ pc a1 np,
      advance_other _ _ _ _ _ pc a7 np,
      advance_other _ _ _ _ _ pc a7 np,
      advance_other _ _ _ _ _ pc a7 np,
      advance_other _ _ _ _ _ pc tmp np,
      advance_other _ _ _ _ _ pc tmp np]
  have x1 : (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base).regs.get? .x1 = some (sitePC base 35) := by
    unfold recordCall called picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x2 : (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base).regs.get? .x2 = some (level l) := by
    unfold recordCall called picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  have x10 : (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base).regs.get? .x10 = some l.scratch.base := by
    unfold recordCall called picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x11 : (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base).regs.get? .x11 = some rec.selector := by
    unfold recordCall called picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have called : Called p base l r code initial k a 35 (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) := ⟨saved,x1⟩
  have args : RecordArgs p l rec (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) := by
    refine ⟨⟨o.arch,?_,?_⟩,?_,?_,saved.lease o member,?_,?_,?_,?_⟩
    · unfold stackPointer; rw [x2]; rfl
    · unfold stackPointer; rw [x2]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.scratch,x10]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.selected,x11]; rfl
    · have pc : (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base).regs.get? .PC = some (childPC base .record) := read_put _ _ _
      rw [Discv5.Model.ResultRecord.RISCV64.pc,pc]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.scratch,x10]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.selected,x11]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.link,x1]; rfl
  exact ⟨load.append path.1,called,args,args.enter o.space m⟩

theorem Here.copy (o : Start p base l i r code initial) (h : Here p base l r code initial k a 35 s)
    (member : rec ∈ r.records)
    (recordPtr : s.regs.get? .x10 = some (rec.ptr l))
    (length : s.regs.get? .x11 = some rec.size)
    (space : a.length + rec.bytes.length ≤ (response r).payload.length)
    (platform : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial))
    (m : CopyMapping p base (copyCall s base rec.size (rec.ptr l) (atField l a.length)) code) :
    BodyReplay base (link initial) s (copyEvents base) (copyCall s base rec.size (rec.ptr l) (atField l a.length)) ∧
    Called p base l r code initial k a 39 (copyCall s base rec.size (rec.ptr l) (atField l a.length)) ∧
    CopyArgs p l a rec (copyCall s base rec.size (rec.ptr l) (atField l a.length)) ∧
    Copy.RISCV64.Entry (ReqidOut.RISCV64.layout p) (childPC base .copy) (copyCall s base rec.size (rec.ptr l) (atField l a.length)) := by
  have path := copy_call platform h.pc length recordPtr h.ptr (o.aligned .copy)
  have saved : Held p base l r code initial k a (copyCall s base rec.size (rec.ptr l) (atField l a.length)) := by
    refine h.toHeld.transfer (t := (copyCall s base rec.size (rec.ptr l) (atField l a.length))) ?_ rfl
    intro u hu
    obtain ⟨pc,ra,np,tmp,a0,a1,a2,a7⟩ := hu
    unfold copyCall called
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
      advance_other _ _ _ _ _ pc a0 np,
      advance_other _ _ _ _ _ pc a1 np,
      advance_other _ _ _ _ _ pc a2 np]
  have x1 : (copyCall s base rec.size (rec.ptr l) (atField l a.length)).regs.get? .x1 = some (sitePC base 39) := by
    unfold copyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x2 : (copyCall s base rec.size (rec.ptr l) (atField l a.length)).regs.get? .x2 = some (level l) := by
    unfold copyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  have x10 : (copyCall s base rec.size (rec.ptr l) (atField l a.length)).regs.get? .x10 = some (atField l a.length) := by
    unfold copyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x11 : (copyCall s base rec.size (rec.ptr l) (atField l a.length)).regs.get? .x11 = some (rec.ptr l) := by
    unfold copyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x12 : (copyCall s base rec.size (rec.ptr l) (atField l a.length)).regs.get? .x12 = some rec.size := by
    unfold copyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have called : Called p base l r code initial k a 39 (copyCall s base rec.size (rec.ptr l) (atField l a.length)) := ⟨saved,x1⟩
  have args : CopyArgs p l a rec (copyCall s base rec.size (rec.ptr l) (atField l a.length)) := by
    refine ⟨⟨o.arch,?_,?_⟩,?_,?_,?_,saved.lease o member,?_,?_,?_,?_⟩
    · unfold stackPointer; rw [x2]; rfl
    · unfold stackPointer; rw [x2]; rfl
    · rw [Copy.RISCV64.pointer,x10]; rfl
    · rw [Copy.RISCV64.sourcePointer,x11]; rfl
    · rw [Copy.RISCV64.count,x12]; rfl
    · rw [Copy.RISCV64.pointer,x10]; rfl
    · rw [Copy.RISCV64.sourcePointer,x11]; rfl
    · rw [Copy.RISCV64.count,x12]; rfl
    · rw [Copy.RISCV64.link,x1]; rfl
  exact ⟨path.1,called,args,args.enter o.space (slice o.space space) m (read_put _ _ _)⟩

end Discv5.NodesSend.RISCV64
