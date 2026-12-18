import ImportedProofs.Discv5OnHandshake.RISCV64IdRun

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.RISCV64
open Discv5.Requirements.ByteEqual.RISCV64
open PacketEncode.RISCV64 (fixedRegs ramView)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement view)

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : Machine} {p : Placement}

theorem id_pair {q' : Pointers} {u v : Machine} {p' : Placement}
    {xs ys : List Observation}
    (call : AtChild base l q .equal s) (other : AtChild base l q' .equal u)
    (work : q.work = l.scratch.base) (work' : q'.work = l.scratch.base)
    (start : Entry (view p s) s) (start' : Entry (view p' u) u)
    (run : Completed s t xs) (run' : Completed u v ys) :
    xs = ys := by
  obtain ⟨a,b,n⟩ := id_args call work
  obtain ⟨c,d,m⟩ := id_args other work'
  have same : PublicEq s u := by
    refine ⟨?_,a.trans c.symm,b.trans d.symm,n.trans m.symm,
      ?_⟩
    · rw [pc,pc,call.pc,other.pc]
    · rw [link,link,call.link,other.link]
  exact _root_.RISCV64.discv5_equal.equal.publicTrace _ _ _ _ _ _ _ _ start start' same run run'

end Discv5.OnHandshake.RISCV64
