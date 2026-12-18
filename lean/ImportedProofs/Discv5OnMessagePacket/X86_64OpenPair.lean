import ImportedProofs.Discv5OnMessagePacket.X86_64Limits
import ImportedProofs.Discv5OnMessagePacket.Visible

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)


variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {k : Nat} {e f : Event}

structure Deployment (c : Driver auth l code d b initial)
    (c' : Driver auth l code d' b' other) : Prop where
  start : initial.rip = other.rip
  offset : c.offset = c'.offset
  decryptCopy : c.decryptCopy = c'.decryptCopy
  gcm : c.gcm = c'.gcm
  copyWord : c.copyWord = c'.copyWord
  gcmWord : c.gcmWord = c'.gcmWord
  sha : c.sha = c'.sha
  shaWord : c.shaWord = c'.shaWord
  sender : c.sender = c'.sender

def OpenTrace : Event → Event → Prop
  | .decrypt xs, .decrypt ys => xs.map MessageDecrypt.X86_64.observation = ys.map MessageDecrypt.X86_64.observation
  | _, _ => False

theorem open_pair (a : Boundary c i) (b : Boundary c' j)
    (link : Deployment c c') (same : Visible i j) (hit : session i = some k)
    (left : Audit c i (.decrypt k) s e t) (right : Audit c' j (.decrypt k) s' f t') :
    OpenTrace e f := by
  cases left with
  | decrypt call entry path ret _ _ =>
  cases right with
  | decrypt call' entry' path' ret' _ _ =>
    have dec := Classical.choice a.decoded
    have dec' := Classical.choice b.decoded
    obtain ⟨h,key,src,dst⟩ := decrypt_args hit call.args.2.1
    obtain ⟨h',key',src',dst'⟩ :=
      decrypt_args (same.found.symm.trans hit) call'.args.2.1
    have header := dec.bounds.1.trans dec'.bounds.1.symm
    have addr := call'.link
    rw [← link.start] at addr ret'
    rw [← link.start,← link.decryptCopy,← link.gcm,← link.copyWord,← link.gcmWord] at entry' path'
    obtain ⟨xs,ys,out,out',run,run',agree,back,back'⟩ :=
      MessageDecrypt.X86_64.timing_serial entry entry'
        ⟨h.trans h'.symm,key.trans key'.symm,src.trans src'.symm,dst.trans dst'.symm,
          call.sp.trans call'.sp.symm,call.link.trans addr.symm,link.offset,same.length,header⟩
        (same.status dec dec' hit)
    have first := (MessageDecrypt.X86_64.returned_unique a.host.images path run ret
      (back.pc.trans call.link)).2
    have second := (MessageDecrypt.X86_64.returned_unique a.host.images path' run' ret'
      (back'.pc.trans addr)).2
    unfold OpenTrace
    rw [first,second]
    exact agree

end Discv5.OnMessagePacket.X86_64
