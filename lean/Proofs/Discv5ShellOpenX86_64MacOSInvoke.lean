import Proofs.Discv5ShellOpenX86_64MacOSResume
import Proofs.Discv5ShellOpenTransfer

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

theorem requestWithin (e : Entry g ep s) (c : Exchange) (op : Operation) :
    CallWithin s (asked s ep c op) := by
  cases op <;> simp only [asked, request, CallWithin, scratch] <;> try trivial
  · exact stackRead e 132 4 (by decide)
  · have len : (bindBytes .macos ep).length ≤ 28 := by rw [bindExtent]; split <;> decide
    have small : (BitVec.ofNat 32 (bindBytes .macos ep).length).toNat = (bindBytes .macos ep).length :=
      Nat.mod_eq_of_lt (by omega)
    rw [small]
    simpa using stackRead e 0 (bindBytes .macos ep).length (by omega)
  · exact ⟨by simpa using stackWrite e 0 128 (by decide), stackRead e 128 4 (by decide),
      stackWrite e 128 4 (by decide)⟩

theorem Path.invoke (p : Path ep s c flags t v (callSite op) n log) (e : Entry g ep s)
    (unused : op ∉ visited log) (args : arguments (gate s t flags op) op = asked s ep c op) :
    Replay c flags s.rip (continuation s) s.regs.rsp t
      (requestTrace (layout ep s) op (asked s ep c op)) [record s ep c op]
      (finish s t c flags op) := by
  let b := MacOS.outgoing s t op
  have call := p.outgoing e
  have slots : Pending s b log := p.pending.local e call.confined.localFrame
  have fr : Frame s b := LocalFrame.weak p.work.frame call.confined.localFrame
  have dispatch := dispatchRun e fr flags op p.work.live rfl call.stack (slots op unused)
  have running : b.rip ≠ continuation s := by
    intro eq
    apply e.returnOutside
    rw [← eq]
    exact loaderBase e (stubMember s op) (by change 0 < 6; decide)
  have api := Replay.native (c := c) (t := gate s t flags op) op rfl running dispatch
    ((gate_live s t flags op).trans p.work.live) (gate_pc s t flags op) (gate_stack p.work flags op) (.done _)
  rw [gate_pc,gate_stack p.work,args] at api
  exact call.run.append api

theorem Path.issue (op : Operation) (p : Path ep s c flags t v (callSite op) n log) (e : Entry g ep s)
    (unused : op ∉ visited log) (args : arguments (gate s t flags op) op = asked s ep c op) :
    Path ep s c flags (finish s t c flags op) v (linkSlot op) (n+9)
      (log ++ [record s ep c op]) := by
  obtain ⟨prior, run, bound, safe, guide⟩ := p.body
  have more : Guide (layout ep s) c.replies (callSite op).val
      (requestTrace (layout ep s) op (asked s ep c op)) [record s ep c op] (linkSlot op).val := by
    simpa only [List.append_nil] using Guide.native op (record s ep c op)
      (Guide.done (p := layout ep s) (q := c.replies) (linkSlot op).val)
  have size : (requestTrace (layout ep s) op (asked s ep c op)).length ≤ 9 := by
    unfold requestTrace dispatchTrace
    split <;> simp
  have scope : TraceWithin s (requestTrace (layout ep s) op (asked s ep c op)) := by
    have native : (Observation.native (host.exportPC op) (s.regs.rsp-208) host.tls op
        (asked s ep c op)).Within s :=
      ⟨rfl,rfl,fun _ hi => .inl (stackLink e hi),rfl,
        fun _ hi => sysWrite ⟨_,tlsMember s,systemInside e (tlsMember s) hi⟩,requestWithin e c op⟩
    exact (TraceWithin.single (p.outgoing e).safe).append
      ((dispatchWithin e op).append (.single native))
  exact ⟨p.workAfter e args,p.link e,p.pendingAfter e args,_,run.append (p.invoke e unused args),
    by rw [List.length_append]; exact Nat.add_le_add bound size,safe.append scope,guide.append more⟩

end Discv5.ShellOpen.X86_64.MacOS
