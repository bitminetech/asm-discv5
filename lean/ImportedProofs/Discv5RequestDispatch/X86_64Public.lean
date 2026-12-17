import ImportedProofs.Discv5RequestDispatch.X86_64Effect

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

theorem message_total (en : RequestMessage.X86_64.Entry auth s) :
    (∃ t xs, RequestMessage.X86_64.completed s t xs) ∧ ∀ t xs, RequestMessage.X86_64.completed s t xs → xs.length ≤ 1750 := by
  obtain ⟨t,xs,run,limit,unique,_⟩ := X86_64.discv5_request_message.equal.termination auth s en
  refine ⟨⟨t,xs,run⟩,?_⟩
  intro u ys other
  rw [(unique u ys other).2]
  exact limit

theorem message_values (args : MessageArgs l j s)
    (wire : wireAt (byteView s.mem) l j.val = w) :
    requestType s = w.kind ∧ RequestMessage.X86_64.sequence s = w.sequence ∧
    distances s = w.distances := by
  rw [← wire]
  unfold wireAt readSlot RequestMessage.X86_64.sequence requestType
  rw [args.slot,args.state,read_table args.slot,byteView_read64]
  exact ⟨rfl,rfl,rfl⟩

theorem message_public {s' t' : Cpu} {xs ys} {auth' : MsgFinish.X86_64.Authority}
    (left : MessageArgs l j s) (right : MessageArgs l j s')
    (v : wireAt (byteView s.mem) l j.val = w) (v' : wireAt (byteView s'.mem) l j.val = w)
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
    ⟨pc,sp,work,slot,ret,ka.trans kb.symm,fun _ => ⟨state,sa.trans sb.symm⟩,fun _ => da.trans db.symm⟩
  exact (X86_64.discv5_request_message.equal.publicTrace auth auth' s s' t t' xs ys entry other same run run').1

theorem message_ready {xs} (h : MessageArgs l j s) (g : Space l i image)
    (en : RequestMessage.X86_64.Entry auth s) (run : RequestMessage.X86_64.completed s t xs)
    (src : Reply.Before (byteView s.mem) l i)
    (wire : wireAt (byteView s.mem) l j.val = w) (ok : w.Valid) :
    Unchanged l image (byteView s.mem) (byteView t.mem) ∧
    SendMessage.Inputs (byteView t.mem) l (w.packet i) ∧
    (byteView t.mem).read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes ∧
    (byteView t.mem).read64 (l.actions.base+8) = 24 := by
  have frame := message_effect h g en run
  refine ⟨frame,?_⟩
  subst w
  exact output en run h.work h.slot src ok g.valid g.offset (frame.stable g)

end Discv5.RequestDispatch.X86_64
