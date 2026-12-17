import ImportedProofs.Discv5NodesSend.RISCV64Outcome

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

open Discv5.Bucket.RISCV64 (slotAddress)
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))} {other v v' : Machine} {e f : Trace}

structure Comparable (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (d : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) (initial other : Machine) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.regs.get? .PC = other.regs.get? .PC
  stack : (stackPointer initial) = (stackPointer other)

theorem local_trace (same : Comparable c c' initial other) :
    (startTrace base initial) = (startTrace base other) ∧
    (exitTrace initial base) = (exitTrace other base) := by
  have ptr := same.stack
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  refine ⟨?_,?_⟩
  · rw [startTrace,startTrace,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]

variable (a : Interface base r c initial) (b : Interface base r c' other)
    (same : Comparable c c' initial other)

include a b same

theorem opening_trace {e f : Opening} {u w t u' w' t' : Machine}
    (p1 : OpenedAt p base l r initial e u w t)
    (p2 : OpenedAt p base l r other f u' w' t') : e = f := by
  have eq0 : ReqidOut.RISCV64.PublicEq p (first p base initial l r) (first p base other l r) := by
    have left := a.origin.id_args
    have right := b.origin.id_args
    refine ⟨left.sp.trans right.sp.symm,left.work.trans right.work.symm,?_,
      BitVec.eq_of_toNat_eq (left.size.trans right.size.symm),left.bytes.trans right.bytes.symm⟩
    unfold link; rw [first_link,first_link]
  have tr0 := links.finish.publicTrace _ _ _ _ _ _ _ _
    p1.idEntry p2.idEntry eq0 p1.idRun p2.idRun
  have step0 : e.toId = f.toId := by
    rw [p1.idSegment,p2.idSegment,(local_trace (base := base) same).1]
  have eq1 : RLPUInt.RISCV64.SamePublic (scalarCall u base r.total) (scalarCall u' base r.total) := by
    have left := p1.totalArgs
    have right := p2.totalArgs
    refine ⟨left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,?_,?_⟩
    · have ret (s : Machine) : (scalarCall s base r.total).regs.get? .x1 = some (sitePC base 22) := by
        unfold scalarCall called advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        rw [read_put]
      exact Option.some.inj (left.linkReg.symm.trans ((ret _).trans ((ret _).symm.trans right.linkReg)))
    · rw [left.known,right.known,left.sp,right.sp]
  have tr1 := links.scalar.publicTrace _ _ _ _ _ _ _ _
    p1.totalEntry p2.totalEntry eq1 p1.totalRun p2.totalRun
  have step1 : e.toTotal = f.toTotal := by
    rw [p1.totalSegment,p2.totalSegment]
  have eq2 : RLPHeader.RISCV64.SamePublic (headerCall w base r.size) (headerCall w' base r.size) := by
    have left := p1.listArgs
    have right := p2.listArgs
    refine ⟨left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,left.isList.trans right.isList.symm,?_,?_⟩
    · have ret (s : Machine) : (headerCall s base r.size).regs.get? .x1 = some (sitePC base 25) := by
        unfold headerCall called advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        rw [read_put]
      exact Option.some.inj (left.linkReg.symm.trans ((ret _).trans ((ret _).symm.trans right.linkReg)))
    · rw [left.known,right.known,left.sp,right.sp]
  have tr2 := links.header.publicTrace _ _ _ _ _ _ _ _
    p1.listEntry p2.listEntry eq2 p1.listRun p2.listRun
  have step2 : e.toList = f.toList := by
    rw [p1.listSegment,p2.listSegment]
  have beginEq : e.beginLoop = f.beginLoop := by
    rw [p1.beginTrace,p2.beginTrace]
  cases e
  cases f
  simp only [Opening.mk.injEq]
  exact ⟨step0,tr0,step1,tr1,step2,tr2,beginEq⟩

end Discv5.NodesSend.RISCV64
