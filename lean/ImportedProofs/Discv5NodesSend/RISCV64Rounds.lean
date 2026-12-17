import ImportedProofs.Discv5NodesSend.RISCV64Compare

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

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))} {other v v' : Machine} {e f : Trace}
variable (a : Interface base r c initial) (b : Interface base r c' other)
    (same : Comparable c c' initial other)

theorem iteration_trace {j : Nat} {rec : Record} {d g : Round} {s' u u' w w' : Machine}
    (p1 : CopiedAt p base l r initial j rec d s u w)
    (p2 : CopiedAt p base l r other j rec g s' u' w') (branch : d.branch = g.branch) :
    d = g := by
  have eq1 : Discv5.Requirements.ResultRecord.RISCV64.PublicEq (view p (recordCall (picked base l.scratch.base (index r j) rec.selector s) base l.scratch.base)) (view p (recordCall (picked base l.scratch.base (index r j) rec.selector s') base l.scratch.base)) (recordCall (picked base l.scratch.base (index r j) rec.selector s) base l.scratch.base) (recordCall (picked base l.scratch.base (index r j) rec.selector s') base l.scratch.base) := by
    have left := p1.recordArgs
    have right := p2.recordArgs
    refine ⟨?_,left.selector.trans right.selector.symm,?_,
      fun _ => ⟨left.work.trans right.work.symm,left.state.trans right.state.symm⟩⟩
    · have pc (s : Machine) : (recordCall (picked base l.scratch.base (index r j) rec.selector s) base l.scratch.base).regs.get? .PC = some (childPC base .record) :=
        read_put _ _ _
      exact Option.some.inj (left.pc.symm.trans ((pc _).trans ((pc _).symm.trans right.pc)))
    ·
      have ret (s : Machine) : (recordCall (picked base l.scratch.base (index r j) rec.selector s) base l.scratch.base).regs.get? .x1 = some (sitePC base 35) := by
        unfold recordCall called advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        rw [read_put]
      exact Option.some.inj (left.back.symm.trans ((ret _).trans ((ret _).symm.trans right.back)))
  have tr1 := links.record.publicTrace _ _ _ _ _ _ _ _
    p1.recordEntry p2.recordEntry eq1 p1.recordRun p2.recordRun
  have eq2 : Copy.RISCV64.SamePublic (copyCall u base rec.size (rec.ptr l) (atField l (assembled r j).length)) (copyCall u' base rec.size (rec.ptr l) (atField l (assembled r j).length)) := by
    have left := p1.copyArgs
    have right := p2.copyArgs
    refine ⟨left.ptr.trans right.ptr.symm,left.src.trans right.src.symm,
      congrArg BitVec.toNat (left.count.trans right.count.symm),?_,?_⟩
    · rw [left.known,right.known,left.sp,right.sp]
    ·
      have ret (s : Machine) : (copyCall s base rec.size (rec.ptr l) (atField l (assembled r j).length)).regs.get? .x1 = some (sitePC base 39) := by
        unfold copyCall called advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        rw [read_put]
      exact Option.some.inj (left.linkReg.symm.trans ((ret _).trans ((ret _).symm.trans right.linkReg)))
  have tr2 := links.copy.publicTrace _ _ _ _ _ _ _ _
    p1.copyEntry p2.copyEntry eq2 p1.copyRun p2.copyRun
  have step1 : d.toRecord = g.toRecord := by rw [p1.toRecord,p2.toRecord]
  have step2 : d.toCopy = g.toCopy := by rw [p1.toCopy,p2.toCopy]
  have step3 : d.advance = g.advance := by rw [p1.advance,p2.advance]
  cases d
  cases g
  simp only [Round.mk.injEq]
  exact ⟨branch,step1,tr1,step2,tr2.1,step3⟩

theorem rounds_trace {ds gs : List Round} {b c₀ : Opening}
    (p1 : Walked p base l r initial b ds)
    (p2 : Walked p base l r other c₀ gs)
    (eq : ds.length = gs.length) : ds = gs := by
  refine List.ext_getElem eq ?_
  intro j j1 j2
  obtain ⟨b1,_,s,u,w,data⟩ := p1.parts j j1
  obtain ⟨b2,_,s',u',w',data'⟩ := p2.parts j j2
  exact iteration_trace data data' (by rw [b1,b2])

end Discv5.NodesSend.RISCV64
