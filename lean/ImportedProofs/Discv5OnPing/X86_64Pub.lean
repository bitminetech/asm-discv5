import ImportedProofs.Discv5OnPing.X86_64Resp

namespace Discv5.OnPing.X86_64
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

variable {auth' : MsgFinish.X86_64.Authority}
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))} {other v v' : Cpu} {e f : Trace}
variable (a : Interface auth r d c initial) (b : Interface auth' r d c' other)
    (same : Comparable d c c' initial other)

include a b same in
theorem public_trace (run : Execution c initial e v) (run' : Execution c' other f v') :
    e = f := by
  have lout := decompose a run
  have rout := decompose b run'
  obtain ⟨_,_,_,p1⟩ := lout.probe
  obtain ⟨_,_,_,p2⟩ := rout.probe
  have front := selection a b same p1 p2
  have post := lout.restore.trans ((local_trace same).2.trans rout.restore.symm)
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

theorem unique_trace (h : Interface auth r d c initial) (run : Execution c initial e v)
    (run' : Execution c initial f v') : e = f :=
  public_trace h h
    ⟨⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,
      ⟨fun _ => ⟨rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩⟩ run run'

end Discv5.OnPing.X86_64
