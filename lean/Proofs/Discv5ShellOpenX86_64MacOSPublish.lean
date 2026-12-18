import Proofs.Discv5ShellOpenX86_64MacOSEndpoint

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {resources : ResourceState}

open Discv5.ShellOpen.Linux (allocated)

theorem publish (e : Entry g ep s) (env : Available ep owner resources c)
    (bytes : NameBytes s c) (ready : ReadyEndpoint ep s c flags) : Done ep s c flags := by
  obtain ⟨ok, ⟨addr, reply⟩, _, p67, fd, mem, src, dst⟩ := ready
  have valid := env.ready.name
  rw [reply] at valid
  obtain ⟨u, p68, keep⟩ := runEndpoint e p67 mem src dst bytes valid reply
  have p69 := p68.storeCell e 69 .fd .rbp 0 (.reg .r13) 4 (allocated c.replies).fd rfl rfl rfl
    (by change u.regs.r13 &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes, keep, fd])
    (congrArg (· + _) p68.work.ctx) rfl rfl rfl rfl rfl rfl
  have p76 := p69.jump e 76 21 2
  obtain ⟨out, receipts⟩ := nameProjection ok
  unfold Done
  rw [out, receipts]
  simp only [inspectName, reply, issue, List.append_nil]
  have eq : putCell (withEndpoint ep (Discv5.ShellEndpoint.reference addr).2) .fd
      (allocated c.replies).fd = resultView ep
      ⟨⟨(allocated c.replies).fd, .released⟩, 0, (Discv5.ShellEndpoint.reference addr).2, 0, 56, 6⟩ := by
    funext i
    cases i <;> rfl
  rw [eq] at p76
  exact ⟨_, p76.weaken (by decide)⟩

theorem runBody (e : Entry g ep s) (env : Available ep owner resources c)
    (bytes : NameBytes s c) (flags : Clobbers) : Done ep s c flags := by
  rcases configure e env flags with done | configured
  · exact done
  rcases boundOrFailed e env configured with done | bound
  · exact done
  rcases nameResult e env bound with done | ready
  · exact done
  exact publish e env bytes ready

open Discv5.ShellReceive.X86_64.Linux (popState)
open Discv5.Bucket.X86_64 (spillRegister)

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

def Guided (ep : UDPEndpoint) (s : Cpu) (c : Exchange)
    (trace : List Observation) (log : List Receipt) : Prop :=
  ∃ u mid, u.rip = pcAt s.rip 76 ∧ u.regs.rsp = localBase s ∧ u.ms = none ∧
    Guide (layout ep s) c.replies 10 mid log 76 ∧ trace = firstTrace s ++ mid ++ lastTrace u

theorem execute (e : Entry g ep s) (env : Available ep owner resources c)
    (bytes : NameBytes s c) (flags : Clobbers) :
    let log := nativeTrace (scratch s) ep c
    ∃ t trace, Finished c flags s t trace log ∧ trace.length ≤ 243 ∧ TraceWithin s trace ∧
      Guided ep s c trace log ∧ ResultABI s t ∧ Frame s t ∧ Tail s t ∧
      inspect s t = resultView ep (reference .macos ep c.replies).output := by
  obtain ⟨u, p⟩ := runBody e env bytes flags
  obtain ⟨mid, main, len, safe, guide⟩ := p.body
  have w := p.work
  have last := epilogue_replay (env := c) (flags := flags) e p.pc w.stack w.live w.frame
  have first := prepare (c := c) (flags := flags) e
  obtain ⟨ret, sp, zero, mem, live, saved⟩ := epilogue_result p.pc w.stack w.live w.saved
  refine ⟨returnedState s (epilogueState u), firstTrace s ++ mid ++ lastTrace u, ⟨?_, ret⟩, ?_,
    ((prepare_within e).append safe).append (epilogue_within e p.pc w.stack w.live),
    ⟨u, mid, p.pc, w.stack, w.live, guide, rfl⟩, ⟨ret, sp, zero, live, saved⟩, ?_, ?_, ?_⟩
  · simpa only [firstTrace, lastTrace, List.nil_append, List.append_nil] using (first.append main).append last
  · rw [List.length_append, List.length_append, show (firstTrace s).length = 10 from rfl,
      show (lastTrace u).length = 9 from rfl]
    omega
  · intro a h; rw [mem]; exact w.frame a h
  · intro j lo hi; rw [mem]; exact w.tail j lo hi
  · unfold inspect; rw [mem]; exact w.output

end Discv5.ShellOpen.X86_64.MacOS
