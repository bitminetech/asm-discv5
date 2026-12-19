import ImportedProofs.Discv5OnHandshake.X86_64Regrant
import ImportedProofs.Discv5OnHandshake.X86_64Comparability

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {e f : Event}


def DecoderReport (c : Driver auth l code d b initial) (i : Input)
    (s t : Cpu) (e : Event) (log : List ENRDecode.X86_64.Observation) : Prop :=
  ∃ (x : ENRDecode.X86_64.Invocation (deployment l initial.rip c.record)) (xs : List ENRDecode.X86_64.Observation),
    x.cpu = s ∧ x.wire = i.record ∧ x.off = 24 ∧ e = .decode xs ∧ xs.length = log.length ∧
    x.Completed log t ∧ ENRDecode.X86_64.SerialResult (deployment l initial.rip c.record).scope s t i.record log

theorem decode_trace (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (seen : Both c c' i j (.child .decode) s s')
    (first : Audit c i (.child .decode) s e t) (second : Audit c' j (.child .decode) s' f t') :
    ∃ log, DecoderReport c i s t e log ∧ DecoderReport c' j s' t' f log := by
  obtain ⟨regs,loan,loan',caller,point,verify⟩ := same.decode _ _ seen
  cases first with
  | decode x call _ off wire start path _ =>
  cases second with
  | decode y call' _ off' wire' start' path' _ =>
    obtain ⟨u,atU,cu,pu,vu⟩ := regrant call x start off loan
    obtain ⟨v,atV,cv,pv,vv⟩ := regrant call' y start' off' loan'
    obtain ⟨ou,wu⟩ := u.same_record x (atU.trans start.symm)
    obtain ⟨ov,wv⟩ := v.same_record y (atV.trans start'.symm)
    have pub := same.visible.record (Classical.choice a.decoded) (Classical.choice b.decoded)
    clear * - v atV cv pv vv ov wv y off' wire' start' path' loan' caller point verify u x atU cu pu vu ou wu off wire start path regs same pub
    revert v atV cv pv vv ov wv
    revert y off' wire' start' path'
    unfold DecoderReport
    revert loan' caller point verify
    rw [← same.deployment.start,← same.deployment.record]
    intro loan' caller point verify y off' wire' start' path' v atV cv pv vv ov wv
    obtain ⟨log,_,_,first,sa,second,sb⟩ := OnAddNode.X86_64.paired_decoder u v rfl
      (by rw [atU,atV]; exact regs) (by rw [cu,cv,caller]) (by rw [pu,pv,point]) (by rw [vu,vv,verify])
      (by rw [ou,ov,off,off']) (by rw [wu,wv,wire,wire',pub]) (Nat.le_refl 10240)
    obtain ⟨l1,rfl⟩ := x.same_return u (start.trans atU.symm) path first
    obtain ⟨l2,rfl⟩ := y.same_return v (start'.trans atV.symm) path' second
    rw [atU,wu,wire] at sa
    rw [atV,wv,wire'] at sb
    exact ⟨log,⟨u,_,atU,wu.trans wire,ou.trans off,rfl,l1,first,sa⟩,
      ⟨v,_,atV,wv.trans wire',ov.trans off',rfl,l2,second,sb⟩⟩

end Discv5.OnHandshake.X86_64
