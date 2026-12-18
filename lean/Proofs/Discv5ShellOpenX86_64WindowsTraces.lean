import Proofs.Discv5ShellOpenX86_64WindowsPublic

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows


open Discv5.Bucket.X86_64 (spillAddress)
open Discv5.ShellReceive.X86_64.Linux (popState popLength)

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

theorem first_public {h : Grants} (e : Entry g ep s) (f : Entry h ep t)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) : firstTrace s = firstTrace t := by
  have pushes (n : Nat) : pushTrace s n = pushTrace t n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pushTrace, ih, observe, pushInstruction, afterPush, spillAddress, pc, sp]
  obtain ⟨_, _, _, _, a, b, d, _⟩ := setup_facts e
  obtain ⟨_, _, _, _, a', b', d', _⟩ := setup_facts f
  simp only [firstTrace, pushes, observe, allocInstruction, inputInstruction,
    contextInstruction, eventInstruction, a, b, d, a', b', d', afterPush, pc]

theorem last_public (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (a : u.rip = pcAt s.rip 107) (b : u.regs.rsp = localBase s) (d : u.ms = none)
    (a' : z.rip = pcAt t.rip 107) (b' : z.regs.rsp = localBase t) (d' : z.ms = none) :
    lastTrace u = lastTrace z := by
  obtain ⟨k, _, _, j, m, _, live, _⟩ := epilogue_setup s u a b d
  obtain ⟨k', _, _, j', m', _, live', _⟩ := epilogue_setup t z a' b' d'
  have props (n : Nat) (fit : n ≤ 6) :
      (popState (epilogueState u) n).rip = (popState (epilogueState z) n).rip ∧
      (popState (epilogueState u) n).regs.rsp = (popState (epilogueState z) n).regs.rsp := by
    obtain ⟨_, _, rsp, rip⟩ := pop_properties s _ j m live n fit
    obtain ⟨_, _, rsp', rip'⟩ := pop_properties t _ j' m' live' n fit
    simp only [rip, rip', rsp, rsp', spillAddress, pc, sp, and_self]
  have pops (n : Nat) (fit : n ≤ 6) : popTrace (epilogueState u) n = popTrace (epilogueState z) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have lt : n ≤ 6 := by omega
      rw [popTrace, popTrace, ih lt, (props n lt).1, (props n lt).2]
  have rip : (step clearStatus u).rip = (step clearStatus z).rip := by rw [k, k', pc]
  have eq : u.rip = z.rip := by rw [a, a', pc]
  obtain ⟨endPc, endSp⟩ := props 6 (by decide)
  unfold lastTrace
  rw [pops 6 (by decide)]
  unfold clearStatus at rip ⊢
  simp only [observe, endPc, endSp, eq, rip, releaseFrame]

theorem Guided.public {otherFlags : Clobbers} {h : Grants} {trace other} (e : Entry g ep s) (f : Entry h ep t)
    (same : layout ep s = layout ep t)
    (left : Guided ep s c flags trace log) (right : Guided ep t c otherFlags other log) (homes : SameHome flags otherFlags) : trace = other := by
  obtain ⟨l, mid, a, b, d, guide, rfl⟩ := left
  obtain ⟨r, mid', a', b', d', guide', rfl⟩ := right
  have pc : s.rip = t.rip := congrArg Layout.base same
  have sp : s.regs.rsp = t.regs.rsp := congrArg Layout.sp same
  rw [same] at guide
  rw [first_public e f pc sp, last_public pc sp a b d a' b' d', guide.unique guide' rfl rfl rfl homes]
end Discv5.ShellOpen.X86_64.Windows
