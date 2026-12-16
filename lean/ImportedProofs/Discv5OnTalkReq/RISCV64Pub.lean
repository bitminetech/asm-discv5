import ImportedProofs.Discv5OnTalkReq.RISCV64Path

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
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

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open Discv5.Bucket.RISCV64 (slotAddress)
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {v : Machine} {k : Input} {d : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))}
    {other w : Machine} {e f : Trace}

structure Comparable (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (d : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) (initial other : Machine) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.regs.get? .PC = other.regs.get? .PC
  stack : (stackPointer initial) = (stackPointer other)

theorem local_trace (id : Id) (same : Comparable c d initial other) :
    (startTrace base initial) = (startTrace base other) ∧ (middle base l id) = (middle base l id) ∧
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
  refine ⟨?_,rfl,?_⟩
  · rw [startTrace,startTrace,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]

theorem public_trace (a : Interface base id c initial) (b : Interface base id d other)
    (same : Comparable c d initial other)
    (run : Execution base c initial e v) (run' : Execution base d other f w) : e = f := by
  obtain ⟨u,z,p1⟩ := (decompose a run).1
  obtain ⟨u',z',p2⟩ := (decompose b run').1
  have eq : ReqidOut.RISCV64.PublicEq p (first p base initial l) (first p base other l) := by
    have work := a.origin.args.work.trans b.origin.args.work.symm
    have len := BitVec.eq_of_toNat_eq (a.origin.args.size.trans b.origin.args.size.symm)
    have bytes := a.origin.args.bytes.trans b.origin.args.bytes.symm
    refine ⟨a.origin.args.sp.trans b.origin.args.sp.symm,work,?_,len,bytes⟩
    unfold link
    rw [first_link,first_link]
  have finish := links.finish.publicTrace p (childPC base .identifier) _ _ _ _ _ _
    (a.origin.enter a.finish) (b.origin.enter b.finish) eq p1.finish p2.finish
  have left := (a.send p1.finish).2.1
  have right := (b.send p2.finish).2.1
  have comp : Reply.RISCV64.Comparable (response id) (response id) c d (second p base l id u) (second p base l id u') := by
    refine ⟨rfl,same.choices,same.bind,?_,?_⟩
    · rw [left.pc,right.pc]
    · unfold stackPointer; rw [left.sp,right.sp]
  have send := links.send.publicTrace p (childPC base .reply) l i k (response id) (response id) (loan l code) c d _ _
    p1.entry p2.entry comp _ _ _ _ p1.send p2.send
  obtain ⟨front,midEq,last⟩ := local_trace (base := base) id same
  have pre := p1.pre.trans (front.trans p2.pre.symm)
  have mid := p1.setup.trans (midEq.trans p2.setup.symm)
  have post := p1.post.trans (last.trans p2.post.symm)
  cases e
  cases f
  simp only [Trace.mk.injEq]
  exact ⟨pre,finish,mid,send,post⟩

end Discv5.OnTalkReq.RISCV64
