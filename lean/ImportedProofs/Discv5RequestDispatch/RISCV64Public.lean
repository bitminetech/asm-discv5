import ImportedProofs.Discv5RequestDispatch.RISCV64Effect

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

theorem message_total (en : RequestMessage.RISCV64.Entry p s base) :
    (∃ t xs, RequestMessage.RISCV64.Completed base s t xs) ∧ ∀ t xs, RequestMessage.RISCV64.Completed base s t xs → xs.length ≤ 9600 := by
  obtain ⟨t,xs,run,limit,unique,_⟩ := RISCV64.discv5_request_message.equal.termination p s base en
  refine ⟨⟨t,xs,run⟩,?_⟩
  intro u ys other
  rw [(unique u ys other).2]
  exact limit

theorem message_values (args : MessageArgs l j p base s)
    (wire : wireAt (ramView p s) l j.val = w) :
    requestType p s = w.kind ∧ RequestMessage.RISCV64.sequence p s = w.sequence ∧
    distances p s = w.distances := by
  rw [← wire]
  unfold wireAt readSlot RequestMessage.RISCV64.sequence requestType
  rw [args.slot,args.state,read_table (p := p) args.slot,← view_word]
  exact ⟨rfl,rfl,rfl⟩

theorem message_public {s' t' : Machine} {xs ys}
    (left : MessageArgs l j p base s) (right : MessageArgs l j p base s')
    (v : wireAt (ramView p s) l j.val = w) (v' : wireAt (ramView p s') l j.val = w)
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
    ⟨work,slot,sp,ret,ka.trans kb.symm,state,sa.trans sb.symm,fun _ => da.trans db.symm⟩
  exact (RISCV64.discv5_request_message.equal.publicTrace p base s s' t t' xs ys entry other same run run').1

theorem message_ready {xs} (h : MessageArgs l j p base s) (g : Space l i image)
    (en : RequestMessage.RISCV64.Entry p s base) (run : RequestMessage.RISCV64.Completed base s t xs)
    (src : Reply.Before (ramView p s) l i)
    (wire : wireAt (ramView p s) l j.val = w) (ok : w.Valid)
    (unique : ∀ a b, Reply.footprint l image a → Reply.footprint l image b → p.physical a = p.physical b → a = b) :
    Unchanged l image (ramView p s) (ramView p t) ∧
    SendMessage.Inputs (ramView p t) l (w.packet i) ∧
    (ramView p t).read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes ∧
    (ramView p t).read64 (l.actions.base+8) = 24 := by
  have frame := message_effect h g en run unique
  refine ⟨frame,?_⟩
  subst w
  exact output en run h.work h.slot src ok g.valid g.offset (frame.stable g)

end Discv5.RequestDispatch.RISCV64
