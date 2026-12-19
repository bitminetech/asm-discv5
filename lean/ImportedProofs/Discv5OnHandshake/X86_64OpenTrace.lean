import ImportedProofs.Discv5OnHandshake.SignedAt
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

def OpenTrace : Event → Event → Prop
  | .decrypt xs, .decrypt ys => xs.map MessageDecrypt.X86_64.observation = ys.map MessageDecrypt.X86_64.observation
  | _, _ => False

theorem open_trace (a : Boundary c i) (b : Boundary c' j)
    (comparison : Comparable c c' i j) (seen : Both c c' i j (.child .openMessage) s s')
    (left : Audit c i (.child .openMessage) s e t) (right : Audit c' j (.child .openMessage) s' f t') :
    OpenTrace e f := by
  cases left with
  | @decrypt _ _ _ x _ call work leftKey entry path ret _ _ =>
  cases right with
  | @decrypt _ _ _ y _ call' work' rightKey entry' path' ret' _ _ =>
    have same := comparison.visible
    have link := comparison.deployment
    have dec := Classical.choice a.decoded
    have dec' := Classical.choice b.decoded
    obtain ⟨h,key,src,dst⟩ := decrypt_args work call.args.2
    obtain ⟨h',key',src',dst'⟩ :=
      decrypt_args work' call'.args.2
    have header := congrArg ByteArray.size same.header
    have addr := call'.link
    rw [← link.start] at addr ret'
    rw [← link.start,← link.decryptCopy,← link.gcm,← link.copyWord,← link.gcmWord] at entry' path'
    obtain ⟨xs,ys,out,out',run,run',agree,back,back'⟩ :=
      MessageDecrypt.X86_64.timing_serial entry entry'
        ⟨h.trans h'.symm,key.trans key'.symm,src.trans src'.symm,dst.trans dst'.symm,
          call.sp.trans call'.sp.symm,call.link.trans addr.symm,link.offset,same.length,header⟩
        (same.opened_status dec dec' seen.member leftKey rightKey)
    have first := (MessageDecrypt.X86_64.returned_unique a.host.images path run ret
      (back.pc.trans call.link)).2
    have second := (MessageDecrypt.X86_64.returned_unique a.host.images path' run' ret'
      (back'.pc.trans addr)).2
    unfold OpenTrace
    rw [first,second]
    exact agree

end Discv5.OnHandshake.X86_64
