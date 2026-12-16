import ImportedProofs.Discv5OnPing.RISCV64Resp

noncomputable section

namespace Discv5.OnPing.RISCV64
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

variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))} {other v v' : Machine} {e f : Trace}
variable (a : Interface base r d c initial) (b : Interface base r d c' other)
    (same : Comparable d c c' initial other)

include a b same in
theorem public_trace (run : Execution base c initial e v) (run' : Execution base c' other f v') :
    e = f := by
  have lout := decompose a run
  have rout := decompose b run'
  obtain ⟨_,_,_,p1⟩ := lout.probe
  obtain ⟨_,_,_,p2⟩ := rout.probe
  have front := selection a b same p1 p2
  have post := lout.restore.trans ((local_trace same (base := base)).2.trans rout.restore.symm)
  have left := lout.result
  have right := rout.result
  have status := same.input.status_eq
  have middle : e.answer = f.answer := by
    cases h : e.answer <;> cases h' : f.answer <;> rw [h] at left <;> rw [h'] at right
    · exact (right.1 (status.symm.trans left.1)).elim
    · exact (left.1 (status.trans right.1)).elim
    obtain ⟨_,_,_,_,_,_,path,_⟩ := left.2.2
    obtain ⟨_,_,_,_,_,_,path',_⟩ := right.2.2
    exact congrArg some (response_trace a b same path path')
  cases e
  cases f
  simp only [Trace.mk.injEq]
  exact ⟨front,middle,post⟩

theorem unique_trace (h : Interface base r d c initial) (run : Execution base c initial e v)
    (run' : Execution base c initial f v') : e = f :=
  public_trace h h
    ⟨⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,
      ⟨fun _ => ⟨rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩⟩ run run'

end Discv5.OnPing.RISCV64
