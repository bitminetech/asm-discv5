import ImportedProofs.Discv5RequestDispatch.X86_64Public

namespace Discv5.RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}

open RequestMessage.X86_64

variable {j : Fin 32} {w : Wire} {image : Address → Prop}

theorem message_shape {w' : Wire}
    (kind : w.kind = w'.kind) (seq : w.sequence = w'.sequence) (dist : w.distances = w'.distances)
    {s' t' : Cpu} {xs ys} {auth' : MsgFinish.X86_64.Authority}
    (left : MessageArgs l j s) (right : MessageArgs l j s')
    (v : wireAt (byteView s.mem) l j.val = w) (v' : wireAt (byteView s'.mem) l j.val = w')
    (pc : s.rip = s'.rip) (ret : continuation s = continuation s')
    (entry : RequestMessage.X86_64.Entry auth s) (other : RequestMessage.X86_64.Entry auth' s')
    (run : RequestMessage.X86_64.completed s t xs) (run' : RequestMessage.X86_64.completed s' t' ys) : xs = ys := by
  obtain ⟨ka,sa,da⟩ := message_values left v
  obtain ⟨kb,sb,db⟩ := message_values right v'
  have work := left.work.trans right.work.symm
  have slot := left.slot.trans right.slot.symm
  have sp := left.sp.trans right.sp.symm
  have state := left.state.trans right.state.symm
  have same : SamePublic s s' :=
    ⟨pc,sp,work,slot,ret,ka.trans (kind.trans kb.symm),fun _ => ⟨state,sa.trans (seq.trans sb.symm)⟩,fun _ => da.trans (dist.trans db.symm)⟩
  exact (X86_64.discv5_request_message.equal.publicTrace auth auth' s s' t t' xs ys entry other same run run').1

end Discv5.RequestDispatch.X86_64
