import ImportedProofs.Discv5OnMessagePacket.ARM64Limits
import ImportedProofs.Discv5OnMessagePacket.Visible

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)


variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

variable {other s' t' : State} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver l code d' b' other} {j : Input} {k : Nat} {e f : Event}

structure Deployment (c : Driver l code d b initial)
    (c' : Driver l code d' b' other) : Prop where
  start : initial.pc = other.pc
  offset : c.offset = c'.offset
  decryptCopy : c.decryptCopy = c'.decryptCopy
  gcm : c.gcm = c'.gcm
  decryptCalls : c.decryptCalls = c'.decryptCalls
  sha : c.sha = c'.sha
  randomCalls : c.randomCalls = c'.randomCalls
  sendCopy : c.sendCopy = c'.sendCopy
  ctr : c.ctr = c'.ctr
  queue : c.queue = c'.queue
  sendCalls : c.sendCalls = c'.sendCalls

def OpenTrace : Event → Event → Prop
  | .decrypt xs, .decrypt ys => xs = ys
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
    rw [← link.start,← link.decryptCopy,← link.gcm,← link.decryptCalls] at entry' path'
    obtain ⟨xs,out,out',run,run',back,back'⟩ :=
      entry.native_timing_serial entry'
        ⟨h.trans h'.symm,key.trans key'.symm,src.trans src'.symm,dst.trans dst'.symm,
          call.sp.trans call'.sp.symm,call.link.trans addr.symm,link.offset,same.length,header⟩
        (same.status dec dec' hit)
    have first := (MessageDecrypt.ARM64.returned_unique a.host.images path run ret
      (back.trans call.link)).2
    have second := (MessageDecrypt.ARM64.returned_unique a.host.images path' run' ret'
      (back'.trans addr)).2
    exact first.trans second.symm

end Discv5.OnMessagePacket.ARM64
