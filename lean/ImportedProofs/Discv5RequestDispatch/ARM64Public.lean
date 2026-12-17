import ImportedProofs.Discv5RequestDispatch.ARM64Effect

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

theorem message_total (en : RequestMessage.ARM64.Entry s) :
    (∃ t xs, RequestMessage.ARM64.completed s t xs) ∧ ∀ t xs, RequestMessage.ARM64.completed s t xs → xs.length ≤ 6800 := by
  obtain ⟨t,xs,run,limit,_,unique,_⟩ := ARM64.discv5_request_message.equal.termination s en
  refine ⟨⟨t,xs,run⟩,?_⟩
  intro u ys other
  rw [(unique u ys other).2]
  exact limit

theorem message_values (args : MessageArgs l j s)
    (wire : wireAt s.mem l j.val = w) :
    requestType s = w.kind ∧ RequestMessage.ARM64.sequence s = w.sequence ∧
    distances s = w.distances := by
  rw [← wire]
  unfold wireAt readSlot RequestMessage.ARM64.sequence requestType
  rw [args.slot,args.state,read_table args.slot]
  exact ⟨rfl,rfl,rfl⟩

theorem message_public {s' t' : State} {xs ys}
    (left : MessageArgs l j s) (right : MessageArgs l j s')
    (v : wireAt s.mem l j.val = w) (v' : wireAt s'.mem l j.val = w)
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
    ⟨pc,sp,work,slot,ret,ka.trans kb.symm,fun _ => ⟨state,sa.trans sb.symm⟩,fun _ => da.trans db.symm⟩
  exact (ARM64.discv5_request_message.equal.publicTrace s s' t t' xs ys entry other same run run').1

theorem message_ready {xs} (h : MessageArgs l j s) (g : Space l i image)
    (en : RequestMessage.ARM64.Entry s) (run : RequestMessage.ARM64.completed s t xs)
    (src : Reply.Before s.mem l i)
    (wire : wireAt s.mem l j.val = w) (ok : w.Valid) :
    Unchanged l image s.mem t.mem ∧
    SendMessage.Inputs t.mem l (w.packet i) ∧
    t.mem.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes ∧
    t.mem.read64 (l.actions.base+8) = 24 := by
  have frame := message_effect h g en run
  refine ⟨frame,?_⟩
  subst w
  exact output en run h.work h.slot src ok g.valid g.offset (frame.stable g)

end Discv5.RequestDispatch.ARM64
