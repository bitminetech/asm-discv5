import ImportedProofs.Discv5RequestDispatch.ARM64Public

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}

open RequestMessage.ARM64

variable {j : Fin 32} {w : Wire} {image : Address → Prop}

theorem message_shape {w' : Wire}
    (kind : w.kind = w'.kind) (seq : w.sequence = w'.sequence) (dist : w.distances = w'.distances)
    {s' t' : State} {xs ys}
    (left : MessageArgs l j s) (right : MessageArgs l j s')
    (v : wireAt s.mem l j.val = w) (v' : wireAt s'.mem l j.val = w')
    (pc : s.pc = s'.pc) (ret : returnPC s = returnPC s')
    (entry : RequestMessage.ARM64.Entry s) (other : RequestMessage.ARM64.Entry s')
    (run : RequestMessage.ARM64.completed s t xs) (run' : RequestMessage.ARM64.completed s' t' ys) : xs = ys := by
  obtain ⟨ka,sa,da⟩ := message_values left v
  obtain ⟨kb,sb,db⟩ := message_values right v'
  have work := left.work.trans right.work.symm
  have slot := left.slot.trans right.slot.symm
  have sp := left.sp.trans right.sp.symm
  have state := left.state.trans right.state.symm
  have same : SamePublic s s' :=
    ⟨pc,sp,work,slot,ret,ka.trans (kind.trans kb.symm),fun _ => ⟨state,sa.trans (seq.trans sb.symm)⟩,fun _ => da.trans (dist.trans db.symm)⟩
  exact (ARM64.discv5_request_message.equal.publicTrace s s' t t' xs ys entry other same run run').1

end Discv5.RequestDispatch.ARM64
