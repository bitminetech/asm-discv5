import ImportedProofs.Discv5RequestDispatch.RISCV64Public

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

open RequestMessage.RISCV64
open Discv5.LogDistance.RISCV64 (link)

variable {j : Fin 32} {w : Wire} {image : Address → Prop}

theorem message_shape {w' : Wire}
    (kind : w.kind = w'.kind) (seq : w.sequence = w'.sequence) (dist : w.distances = w'.distances)
    {s' t' : Machine} {xs ys}
    (left : MessageArgs l j p base s) (right : MessageArgs l j p base s')
    (v : wireAt (ramView p s) l j.val = w) (v' : wireAt (ramView p s') l j.val = w')
    (ret : link s = link s')
    (entry : RequestMessage.RISCV64.Entry p s base) (other : RequestMessage.RISCV64.Entry p s' base)
    (run : RequestMessage.RISCV64.Completed base s t xs) (run' : RequestMessage.RISCV64.Completed base s' t' ys) : xs = ys := by
  obtain ⟨ka,sa,da⟩ := message_values left v
  obtain ⟨kb,sb,db⟩ := message_values right v'
  have work := left.work.trans right.work.symm
  have slot := left.slot.trans right.slot.symm
  have sp := left.sp.trans right.sp.symm
  have state := left.state.trans right.state.symm
  have same : SamePublic p s s' :=
    ⟨work,slot,sp,ret,ka.trans (kind.trans kb.symm),state,sa.trans (seq.trans sb.symm),fun _ => da.trans (dist.trans db.symm)⟩
  exact (RISCV64.discv5_request_message.equal.publicTrace p base s s' t t' xs ys entry other same run run').1

end Discv5.RequestDispatch.RISCV64
