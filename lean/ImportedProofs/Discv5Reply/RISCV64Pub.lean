import ImportedProofs.Discv5Reply.RISCV64Path

noncomputable section

namespace Discv5.Reply.RISCV64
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
variable {c : SendMessage.RISCV64.Context p l i (loan l code)} {xs : List MsgFinish.RISCV64.Access} {ys : List SendMessage.RISCV64.Event} {v : Machine} {k : Input} {d : SendMessage.RISCV64.Context p l k (loan l code)}
    {other w : Machine} {r' : Request} {e f : Trace}

structure Comparable (r r' : Request) (c : SendMessage.RISCV64.Context p l i (loan l code))
    (d : SendMessage.RISCV64.Context p l k (loan l code)) (initial other : Machine) : Prop where
  length : r.payload.length = r'.payload.length
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.regs.get? .PC = other.regs.get? .PC
  stack : (stackPointer initial) = (stackPointer other)

theorem local_trace (same : Comparable r r' c d initial other) :
    (startTrace base initial) = (startTrace base other) ∧ (sendEvents base) = (sendEvents base) ∧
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

theorem public_trace (a : Interface base r c initial) (b : Interface base r' d other)
    (same : Comparable r r' c d initial other)
    (run : Execution base c initial e v) (run' : Execution base d other f w) : e = f := by
  obtain ⟨u,z,p1⟩ := (decompose a run).1
  obtain ⟨u',z',p2⟩ := (decompose b run').1
  have eq : MsgFinish.RISCV64.PublicEq (first p base initial l) (first p base other l) := by
    have work := a.origin.args.work.trans b.origin.args.work.symm
    have len := a.origin.args.length.trans ((congrArg (BitVec.ofNat 64) same.length).trans
      b.origin.args.length.symm)
    refine ⟨a.origin.args.sp.trans b.origin.args.sp.symm,work,?_,len⟩
    unfold link
    rw [first_link,first_link]
  have finish := links.finish.publicTrace p (childPC base .finishMessage) _ _ _ _ _ _
    (a.origin.enter a.finish) (b.origin.enter b.finish) eq p1.finish p2.finish
  have target : c.base = d.base := by
    rw [a.target,b.target]
  have comp : SendMessage.RISCV64.Comparable c d (sendCall u base l.scratch.base) (sendCall u' base l.scratch.base) :=
    ⟨p1.entry.call.origin,p2.entry.call.origin,same.choices,target,same.bind⟩
  have send := links.send.publicTrace p l i k (loan l code) c d _ _ p1.entry p2.entry comp
    _ _ _ _ p1.send p2.send
  obtain ⟨front,middle,last⟩ := local_trace same
  have pre := p1.pre.trans (front.trans p2.pre.symm)
  have mid := p1.setup.trans (middle.trans p2.setup.symm)
  have post := p1.post.trans (last.trans p2.post.symm)
  have firstSame := finish
  cases e
  cases f
  simp only [Trace.mk.injEq]
  exact ⟨pre,firstSame,mid,send,post⟩

end Discv5.Reply.RISCV64
