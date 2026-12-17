import ImportedProofs.Discv5NodesPack.RISCV64Visit

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}

def inspectCall (base : Address) (l : Layout) (r : Request) (k : Nat) (rec : Record) (s : Machine) :=
  (recordCall (picked base l.scratch.base (ix r k) rec.selector s) base l.scratch.base)

theorem Group.inspect {rec : Record} (o : Start p base l I R flag code initial) (w : Group p base l code initial flag r i k n 23 s)
    (fit : k < r.records.length) (id : r.records[k] = rec)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) (read : (∀ t, Kept s t → t.mem = s.mem → WordRead p t (cell l.scratch.base (ix r k)))) :
    BodyReplay base (link initial) s (readTrace base l.scratch.base (ix r k) ++ recordEvents base) (inspectCall base l r k rec s) ∧
    Visit p base l code initial flag r i k n rec s (inspectCall base l r k rec s) := by
  have h := w.here.regs
  have data := w.here.mem.inputs
  have sel : mappedBytes (view p s) (cell l.scratch.base (ix r k)) 8 = rec.selector := by
    rw [← view_word]
    exact (data.data.source.selected _ fit).trans (congrArg Record.selector id)
  have d : NodesSend.Lease l (ramView p s) rec := id ▸ data.lease fit
  obtain ⟨load,kp⟩ := read_run g w.here.pc h.work h.idx read sel
  have work : (picked base l.scratch.base (ix r k) rec.selector s).regs.get? .x26 = some l.scratch.base := by
    unfold picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.work
  have path := record_call (fun u ku um => g u (kp.trans ku) um)
    (base := base) (s := (picked base l.scratch.base (ix r k) rec.selector s)) (read_put _ _ _) work (o.aligned .record)
  let u := (recordCall (picked base l.scratch.base (ix r k) rec.selector s) base l.scratch.base)
  have same (z : Register) (pc : z ≠ .PC) (ra : z ≠ .x1) (np : z ≠ .nextPC)
      (tmp : z ≠ .x5) (a0 : z ≠ .x10) (a1 : z ≠ .x11) (a7 : z ≠ .x17) :
      u.regs.get? z = s.regs.get? z := by
    unfold u recordCall called picked
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
      advance_other _ _ _ _ _ pc a0 np,
      advance_other _ _ _ _ _ pc a1 np,
      advance_other _ _ _ _ _ pc a7 np,
      advance_other _ _ _ _ _ pc a7 np,
      advance_other _ _ _ _ _ pc a7 np,
      advance_other _ _ _ _ _ pc tmp np,
      advance_other _ _ _ _ _ pc tmp np]
  have x1 : (recordCall (picked base l.scratch.base (ix r k) rec.selector s) base l.scratch.base).regs.get? .x1 = some (sitePC base 31) := by
    unfold recordCall called picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x2 : (recordCall (picked base l.scratch.base (ix r k) rec.selector s) base l.scratch.base).regs.get? .x2 = some (level l) := by
    unfold recordCall called picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  have x10 : (recordCall (picked base l.scratch.base (ix r k) rec.selector s) base l.scratch.base).regs.get? .x10 = some l.scratch.base := by
    unfold recordCall called picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x11 : (recordCall (picked base l.scratch.base (ix r k) rec.selector s) base l.scratch.base).regs.get? .x11 = some rec.selector := by
    unfold recordCall called picked advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have args : RecordArgs p l rec (recordCall (picked base l.scratch.base (ix r k) rec.selector s) base l.scratch.base) := by
    refine ⟨⟨o.arch,?_,?_⟩,?_,?_,d,?_,?_,?_,?_⟩
    · unfold stackPointer; rw [x2]; rfl
    · unfold stackPointer; rw [x2]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.scratch,x10]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.selected,x11]; rfl
    · have pc : (recordCall (picked base l.scratch.base (ix r k) rec.selector s) base l.scratch.base).regs.get? .PC = some (childPC base .record) := read_put _ _ _
      rw [Discv5.Model.ResultRecord.RISCV64.pc,pc]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.scratch,x10]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.selected,x11]; rfl
    · rw [Discv5.Model.ResultRecord.RISCV64.link,x1]; rfl
  have back : Discv5.Model.ResultRecord.RISCV64.link u = sitePC base 31 := Option.some.inj (args.back.symm.trans x1)
  unfold inspectCall
  exact ⟨load.append path.1,args,read_put _ _ _,back,
    ⟨(same .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work,
    (same .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.idx,
    (same .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit,
    (same .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.mode,
    (same .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.total,
    (same .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.packets,
    (Prod.ext (same .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (same .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.fixed,
    (same .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp,
    ⟨by rw [(same .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x8,
    by rw [(same .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x24,
    by rw [(same .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x25,
    by rw [(same .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x27⟩⟩,w.here.mem.copy rfl,
    (same .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans w.start,(same .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans w.used,fun _ _ => rfl⟩

end Discv5.NodesPack.RISCV64
