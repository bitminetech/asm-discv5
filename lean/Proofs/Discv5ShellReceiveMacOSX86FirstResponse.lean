import Proofs.Discv5ShellReceiveMacOSX86OverlayReply

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellReceive.MacOSQueue (CancelState)
open Discv5.ShellSend.X86_64.Linux (patch_outside patch_readN)

namespace Binding

theorem overlay_read (edits : ByteEdits) {m n : Mem} {a : Val} (h : m.read a = n.read a) :
    (overlay edits m).read a = (overlay edits n).read a := by
  refine ByteEdits.both (P := fun u v : Mem => u.read a = v.read a) h ?_
  intro u v eq w _
  by_cases atByte : a = w.1
  · subst a
    exact (patch_here u _ _).trans (patch_here v _ _).symm
  exact (patch_outside _ _ _ _ atByte).trans (eq.trans (patch_outside _ _ _ _ atByte).symm)

theorem overlay_away (edits : ByteEdits) (m : Mem) (p : Val) (n : Nat)
    (safe : ∀ w ∈ edits, ApartBytes p w.1 n) : (overlay edits m).readN p n = m.readN p n := by
  refine ByteEdits.preserve (P := fun u : Mem => u.readN p n = m.readN p n) rfl ?_
  intro u eq w hw
  exact (patch_readN _ _ _ _ _ (safe w hw)).trans eq

theorem poll_response {mode : WaitPlan} {poll : SocketPoll mode}
    {stack : Val} {r : Return} {p : ProcessView} {edits : ByteEdits}
    (valid : PollResponse poll p stack s r)
    (safe : ∀ w ∈ edits, NativePollApart p stack w.1)
    (pre : SameBytes (overlay edits s.mem) t.mem) :
    PollResponse poll p stack t (replyWith edits r) := by
  refine ⟨fun a h => (overlay_read edits (valid.1 a h)).trans (pre a),?_⟩
  have flag : (replyWith edits r).memory.readSize .w (stack+158) = r.memory.readSize .w (stack+158) :=
    overlay_away _ _ _ 2 (fun w hw => (safe w hw).1)
  have err : (replyWith edits r).memory.readSize .d p.errnoAddress = r.memory.readSize .d p.errnoAddress :=
    overlay_away _ _ _ 4 (fun w hw => (safe w hw).2)
  rw [flag,err]
  exact valid.2

end Binding

namespace Timer

inductive FirstResponse (s : Cpu) (p : ProcessView) (mode : WaitPlan) (w : Cpu) : Return → Prop where
  | disable {due : Nat} (timer : mode = .timer due) (old : CancelState) (r : Return)
      (reply : Binding.SameReply r (setCancelReturn p w.mem (sp s+168) (cancelWord old))) :
      FirstResponse s p mode w r
  | poll (single : NoTimer mode) {result : SocketPoll mode} (r : Return)
      (reply : PollResponse result p (sp s) w r) : FirstResponse s p mode w r

def FirstFree (s : Cpu) (p : ProcessView) (mode : WaitPlan) (a : Val) :=
  match mode with
  | .timer _ => ApartBytes (sp s+168) a 4
  | _ => NativePollApart p (sp s) a

theorem FirstResponse.move {mode : WaitPlan} {r : Return} {p : ProcessView} {edits : ByteEdits}
    (valid : FirstResponse s p mode u r)
    (safe : ∀ w ∈ edits, FirstFree s p mode w.1)
    (pre : Binding.SameBytes (Binding.overlay edits u.mem) v.mem) :
    FirstResponse s p mode v (Binding.replyWith edits r) := by
  cases valid with
  | disable eq old r same =>
    subst mode
    have effect := Binding.cancel_reply edits (sp s+168) (cancelWord old) p safe pre
    exact .disable rfl old _ ⟨same.1,fun a =>
      (Binding.overlay_read edits (same.2 a)).trans (effect.2 a)⟩
  | poll single r reply =>
    refine .poll single _ (Binding.poll_response reply ?_ pre)
    rcases single with eq | eq <;> subst mode <;> exact safe

end Timer

end Discv5.ShellReceive.MacOS.X86_64
