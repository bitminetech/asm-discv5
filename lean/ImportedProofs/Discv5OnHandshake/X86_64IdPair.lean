import ImportedProofs.Discv5OnHandshake.X86_64IdRun

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.X86_64
open Discv5.Requirements.ByteEqual.X86_64
open PacketEncode.X86_64 (fixedRegs)
open X86
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : Cpu} {g : Authority}

theorem id_pair {q' : Pointers} {u v : Cpu} {g' : Authority}
    {xs ys : List (Fin 14)}
    (call : AtChild base l q .equal s) (other : AtChild base l q' .equal u)
    (work : q.work = l.scratch.base) (work' : q'.work = l.scratch.base)
    (start : Entry g s) (start' : Entry g' u)
    (run : Completed s t xs) (run' : Completed u v ys) :
    xs = ys ∧ dataReads s xs = dataReads u ys := by
  obtain ⟨a,b,n⟩ := id_args call work
  obtain ⟨c,d,m⟩ := id_args other work'
  have same : PublicEq s u := by
    refine ⟨?_,a.trans c.symm,b.trans d.symm,n.trans m.symm,
      call.sp.trans other.sp.symm,?_⟩
    · exact call.pc.trans other.pc.symm
    · exact call.link.trans other.link.symm
  exact _root_.X86_64.discv5_equal.equal.publicTrace _ _ _ _ _ _ _ _ start start' same run run'

end Discv5.OnHandshake.X86_64
