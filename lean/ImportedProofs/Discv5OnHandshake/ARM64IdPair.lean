import ImportedProofs.Discv5OnHandshake.ARM64IdRun

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.ARM64
open Discv5.Requirements.ByteEqual.ARM64
open PacketEncode.ARM64 (fixedRegs)
open Arm64

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : State}

theorem id_pair {q' : Pointers} {u v : State}
    {xs ys : List Observation}
    (call : AtChild base l q .equal s) (other : AtChild base l q' .equal u)
    (work : q.work = l.scratch.base) (work' : q'.work = l.scratch.base)
    (start : Entry s) (start' : Entry u)
    (run : Completed s t xs) (run' : Completed u v ys) :
    xs = ys := by
  obtain ⟨a,b,n⟩ := id_args call work
  obtain ⟨c,d,m⟩ := id_args other work'
  have same : PublicEq s u := by
    refine ⟨?_,a.trans c.symm,b.trans d.symm,n.trans m.symm,
      ?_⟩
    · exact call.pc.trans other.pc.symm
    · exact call.link.trans other.link.symm
  exact _root_.ARM64.discv5_equal.equal.publicTrace _ _ _ _ _ _ start start' same run run'

end Discv5.OnHandshake.ARM64
