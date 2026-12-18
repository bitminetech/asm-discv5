import Proofs.Discv5ShellOpenX86_64WindowsExecute

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellClose.Windows (ResourceState cleanupOutcome)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellReceive.X86_64.Linux (lea load store)
variable {owner : Nat} {r : ResourceState} {old : Option UInt32}

set_option maxRecDepth 5000

open Discv5.Bucket.X86_64 (spillRegister)
open Discv5.ShellReceive.X86_64.Linux (popState)

def firstTrace (s : Cpu) : List Observation :=
  pushTrace s 6 ++ [.user (observe (afterPush s 6) allocInstruction),
    .user (observe (reserved s) inputInstruction),
    .user (observe (savedInput s) contextInstruction),
    .user (observe (savedContext s) eventInstruction)]

def lastTrace (u : Cpu) : List Observation :=
  [.user (observe u clearStatus), .user (observe (step clearStatus u) releaseFrame)] ++
    popTrace (epilogueState u) 6 ++ [.user (observe (popState (epilogueState u) 6) ⟨.ret, 1⟩)]

def ResultABI (s u : Cpu) : Prop :=
  u.rip = continuation s ∧ u.regs.rsp = s.regs.rsp + 8 ∧ u.regs.rax = 0 ∧ u.ms = none ∧
    ∀ k < 6, u.regs.get (spillRegister k) = s.regs.get (spillRegister k)

def Guided (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers)
    (trace : List Observation) (log : List Receipt) : Prop :=
  ∃ u mid, u.rip = pcAt s.rip 107 ∧ u.regs.rsp = localBase s ∧ u.ms = none ∧
    Guide (layout ep s) c.replies flags 10 mid log 107 ∧ trace = firstTrace s ++ mid ++ lastTrace u

theorem finish (e : Entry g ep s) (env : Ready .windows ep owner r c.replies)
    (startup : StartupBytes s c flags) (bytes : NameBytes s c flags) :
    let log := nativeTrace (scratch s) ep c
    ∃ t trace, Finished c flags s t trace log ∧ trace.length ≤ 219 ∧ TraceWithin s trace ∧
      Guided ep s c flags trace log ∧ ResultABI s t ∧ Frame s t ∧ Tail s t ∧
      inspect s t = resultView ep (reference .windows ep c.replies).output := by
  obtain ⟨u, p⟩ := execute e env startup bytes
  obtain ⟨mid, main, len, safe, guide⟩ := p.body
  have w := p.work
  have last := epilogue_replay (env := c) (flags := flags) e p.pc w.stack w.live w.frame
  have first := prepare (c := c) (flags := flags) e
  obtain ⟨ret, sp, zero, mem, live, saved⟩ := epilogue_result p.pc w.stack w.live w.saved
  refine ⟨returnedState s (epilogueState u), firstTrace s ++ mid ++ lastTrace u, ⟨⟨none, ?_⟩, ret⟩, ?_,
    ((prepare_within e).append safe).append (epilogue_within e p.pc w.stack w.live),
    ⟨u, mid, p.pc, w.stack, w.live, guide, rfl⟩, ⟨ret, sp, zero, live, saved⟩, ?_, ?_, ?_⟩
  · simpa only [firstTrace, lastTrace, List.nil_append, List.append_nil] using (first.append main).append last
  · rw [List.length_append, List.length_append, show (firstTrace s).length = 10 from rfl,
      show (lastTrace u).length = 9 from rfl]
    omega
  · intro a h; rw [mem]; exact w.frame a h
  · intro j lo hi; rw [mem]; exact w.tail j lo hi
  · unfold inspect; rw [mem]; exact w.output

end Discv5.ShellOpen.X86_64.Windows
