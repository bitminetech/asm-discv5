import Proofs.Discv5ShellSendRISCV64LinuxChildEntry
import Equal.Discv5ShellSockaddrRISCV64Linux

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

theorem childReplay {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial current finished : Machine} {completion : Completion}
    {events : List Child} (entry : Entry place table socket action initial)
    (run : ChildReplay (childBase (pc initial)) (childReturn (pc initial))
      current events finished) :
    Replay place completion (pc initial) (link initial) current (events.map .sockaddr) [] finished := by
  induction run with
  | done state => exact .done state
  | @next state next result tail site listed atPC _ fetched decoded retired _ ih =>
    have offset : site.offset < 144 := by
      obtain ⟨slot, eq⟩ := Discv5.ShellSockaddr.RISCV64.Linux.site_for listed
      rw [← eq]
      have bound : ∀ slot : Discv5.ShellSockaddr.RISCV64.Linux.Slot,
          (Discv5.ShellSockaddr.RISCV64.Linux.siteAt slot).offset < 144 := by decide +kernel
      exact bound slot
    have address : pc state = childBase (pc initial) + BitVec.ofNat 64 site.offset := by
      simp only [pc, atPC, Option.getD_some]
    have extent := entry.valid (childCode initial) (by simp [immutable])
    have executable : Executable initial (pc state) := by
      rw [address]
      exact .inr (offset_in_region extent offset)
    exact .inChild (fun equal => entry.returnOutside (equal ▸ executable))
      (.next site listed atPC (by assumption) fetched decoded retired (.done next)) ih


open Discv5.ShellSockaddr.RISCV64.Linux (Script Encoded Encodes)

local notation "ChildRegs" => Discv5.ShellSockaddr.RISCV64.Linux.Registers
local notation "ChildAgrees" => Discv5.ShellSockaddr.RISCV64.Linux.agrees
local notation "ChildKept" => Discv5.ShellSockaddr.RISCV64.Linux.Kept
local notation "ChildCompleted" => Discv5.ShellSockaddr.RISCV64.Linux.Completed
local notation "ChildOwned" => Discv5.ShellSockaddr.RISCV64.Linux.Owned

private theorem childFinalRegisters {place : Discv5.ShellSockaddr.RISCV64.Linux.Placement}
    {base src dst stop : Address} {initial before after : Machine}
    {events : List Discv5.ShellSockaddr.RISCV64.Linux.Footprint}
    (run : Script place base src dst stop initial before events after)
    (full : ∃ regs, ChildAgrees before regs) :
    ∃ regs, ChildAgrees after regs := by
  induction run with
  | done => exact full
  | next _ _ _ _ _ _ _ _ head _ ih => exact ih ⟨_, head.known⟩

def resumedRegisters (before : Registers) (after : ChildRegs) : Registers
  | .t0 => after .t0
  | .t1 => after .t1
  | .t2 => after .t2
  | .t3 => after .t3
  | .a0 => after .a0
  | g => before g

private theorem childPreservedRegisters {before after : Machine}
    {parent : Registers} {child : ChildRegs}
    (beforeKnown : agrees before parent) (afterKnown : ChildAgrees after child)
    (kept : ChildKept before after) : agrees after (resumedRegisters parent child) := by
  intro g
  have old := beforeKnown g
  have h0 := afterKnown .t0
  have h1 := afterKnown .t1
  have h2 := afterKnown .t2
  have h3 := afterKnown .t3
  have ha := afterKnown .a0
  cases g
  all_goals first
  | exact h0
  | exact h1
  | exact h2
  | exact h3
  | exact ha
  | exact old
  | simp only [GPR.read, resumedRegisters] at old ⊢
    rw [kept.registers _ (by decide)]
    exact old

private theorem childAmbient {r : Register} (outside : localRegisters r = false) :
    Discv5.ShellSockaddr.RISCV64.Linux.volatile r = false := by
  cases r <;> simp_all [localRegisters, Discv5.ShellSockaddr.RISCV64.Linux.volatile]

private theorem childPeer {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial source : Machine} {a : Address} (entry : Entry place table socket (.send endpoint payload) initial)
    (args : ChildArguments initial socket source) (peer : Peer place initial (.send endpoint payload) a) :
    Discv5.ShellSockaddr.RISCV64.Linux.Peer (childPlacement place source) source a := by
  refine ⟨peer.1, ?_, ?_⟩
  · intro v lease alias
    unfold Discv5.ShellSockaddr.RISCV64.Linux.leased at lease
    rw [args.src, args.pc] at lease
    rcases lease with code | input
    · exact peer.2.2 (childCode initial) (by simp [immutable]) ⟨v, code, alias⟩
    · exact peer.2.2 (actionStorage initial (.send endpoint payload)) (by simp [immutable])
        ⟨v, (endpointRegion entry).2 v input, alias⟩
  · rintro ⟨v, owned, alias⟩
    rw [args.dst] at owned
    exact peer.2.1 ⟨frame initial, by simp [scratch], v, (sockaddrRegion entry).2 v owned, alias⟩

private theorem childMirrored {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial source s t : Machine} {completion : Completion}
    {events : List Discv5.ShellSockaddr.RISCV64.Linux.Footprint}
    (entry : Entry place table socket (.send endpoint payload) initial)
    (args : ChildArguments initial socket source)
    (admitted : Discv5.ShellSockaddr.RISCV64.Linux.Entry (childPlacement place source) source)
    (script : Script (childPlacement place source) (Discv5.ShellSockaddr.RISCV64.Linux.pc source)
      (Discv5.ShellSockaddr.RISCV64.Linux.source source) (Discv5.ShellSockaddr.RISCV64.Linux.destination source)
      (Discv5.ShellSockaddr.RISCV64.Linux.link source) source s events t) :
    Mirrored place completion initial (.send endpoint payload) s
      ((events.map (Discv5.ShellSockaddr.RISCV64.Linux.observationAt
        (Discv5.ShellSockaddr.RISCV64.Linux.pc source))).map .sockaddr) [] t := by
  induction script with
  | done state => exact .done state
  | @next current next final tail slot rf stable known atPC atLink loan granted head rest ih =>
    let observed := Discv5.ShellSockaddr.RISCV64.Linux.observationAt
      (Discv5.ShellSockaddr.RISCV64.Linux.pc source)
      ⟨slot, (Discv5.ShellSockaddr.RISCV64.Linux.localAt slot).read rf,
        (Discv5.ShellSockaddr.RISCV64.Linux.localAt slot).write rf⟩
    have step : ChildReplay (childBase (pc initial)) (childReturn (pc initial))
        current [observed] next := by
      rw [← args.pc, ← args.ra]
      exact head.replay
    have single : Script (childPlacement place source) (Discv5.ShellSockaddr.RISCV64.Linux.pc source)
      (Discv5.ShellSockaddr.RISCV64.Linux.source source) (Discv5.ShellSockaddr.RISCV64.Linux.destination source)
      (Discv5.ShellSockaddr.RISCV64.Linux.link source) source current [_] next :=
      .next slot rf stable known atPC atLink loan granted head (.done _)
    refine .next (childReplay entry step) ?_ ih
    intro a b peer
    have alternate : ChildReplay (childBase (pc initial)) (childReturn (pc initial))
        (patch current a b) [observed] (patch next a b) := by
      rw [← args.pc, ← args.ra]
      exact single.patch_all admitted a b (childPeer entry args peer)
    exact childReplay entry alternate

structure ChildReturned (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (before after : RunState) : Prop where
  reached : Reached place completion initial action after (childReturn (pc initial))
  completed : ∃ events, ChildCompleted before.machine after.machine events ∧
    events.length ≤ 33 ∧ after.trace = before.trace ++ events.map .sockaddr
  unchanged : ∀ g, g ≠ .t0 → g ≠ .t1 → g ≠ .t2 → g ≠ .t3 → g ≠ .a0 →
    after.registers g = before.registers g
  effects : after.effects = before.effects
  output : ∀ p, ¬ChildOwned (childPlacement place before.machine) (sockaddrAddress initial) p →
    after.machine.mem[p.toNat]? = before.machine.mem[p.toNat]?
  reference : ∀ endpoint, Encoded (childPlacement place before.machine) before.machine endpoint →
    Encodes (childPlacement place before.machine) before.machine after.machine endpoint

theorem runChild {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial : Machine} {completion : Completion} {before : RunState}
    (entry : Entry place table socket (.send endpoint payload) initial)
    (reached : Reached place completion initial (.send endpoint payload) before (childBase (pc initial)))
    (handoff : Handoff initial socket before.registers) :
    ∃ after, ChildReturned place completion initial (.send endpoint payload) before after := by
  let placed := childPlacement place before.machine
  have admitted := childEntry entry reached handoff
  have args := childArguments reached handoff
  obtain ⟨finished, events, complete, bound, _⟩ :=
    RISCV64.Linux.discv5_shell_sockaddr.equal.termination placed before.machine admitted
  have abi := RISCV64.Linux.discv5_shell_sockaddr.equal.abi placed before.machine finished events admitted complete
  have safe := (RISCV64.Linux.discv5_shell_sockaddr.equal.memorySafety placed before.machine finished events admitted complete).2
  have verified := (Discv5.ShellSockaddr.RISCV64.Linux.exact_completed admitted complete).1
  obtain ⟨rf, known⟩ := childFinalRegisters verified.script admitted.fullRegs
  have output : ∀ p, ¬ChildOwned placed (sockaddrAddress initial) p →
      finished.mem[p.toNat]? = before.machine.mem[p.toNat]? := by
    intro p outside
    apply safe
    rw [args.dst]
    exact outside
  have childFrame : Kept place initial before.machine finished := by
    refine ⟨fun r outside => abi.1.registers r (childAmbient outside), ?_,
      abi.1.tags, abi.1.output, abi.1.counter, abi.1.choice⟩
    intro p outside
    apply output p
    intro ⟨v, inside, eq⟩
    exact outside ⟨frame initial, by simp [scratch], v, (sockaddrRegion entry).2 v inside, eq⟩
  have childRun : ChildReplay (childBase (pc initial)) (childReturn (pc initial))
      before.machine events finished := by
    rw [← args.pc, ← args.ra]
    exact complete.1
  let after : RunState :=
    ⟨finished, resumedRegisters before.registers rf, before.trace ++ events.map .sockaddr, before.effects⟩
  have childAllowed := (RISCV64.Linux.discv5_shell_sockaddr.equal.memorySafety placed before.machine finished events admitted complete).1
  have allowed : ∀ observation ∈ after.trace, Granted place initial (.send endpoint payload) observation := by
    intro observation member
    change observation ∈ before.trace ++ events.map Observation.sockaddr at member
    rcases List.mem_append.mp member with previous | added
    · exact reached.authority _ previous
    · obtain ⟨child, seen, rfl⟩ := List.mem_map.mp added
      have grants := childAllowed child seen
      refine ⟨?_, ?_, ?_⟩
      · intro f hf i hi
        have fetch := grants.1 f hf i hi
        rw [args.pc] at fetch
        exact ⟨.inr fetch.1, fetch.2⟩
      · intro a w access
        have loan := grants.2.1 a w access
        refine ⟨loan.1, loan.2.1, fun i hi => ⟨?_, (loan.2.2 i hi).2⟩⟩
        have contained := (loan.2.2 i hi).1
        rw [args.src] at contained
        exact ⟨actionStorage initial (.send endpoint payload), by simp,
          (endpointRegion entry).2 _ contained⟩
      · intro a w access
        have loan := grants.2.2 a w access
        refine ⟨loan.1, loan.2.1, fun i hi => ⟨?_, (loan.2.2 i hi).2⟩⟩
        have contained := (loan.2.2 i hi).1
        rw [args.dst] at contained
        exact ⟨frame initial, by simp [scratch], (sockaddrRegion entry).2 _ contained⟩
  refine ⟨after, ⟨?_, ⟨events, complete, bound, rfl⟩, ?_, rfl, output,
    (RISCV64.Linux.discv5_shell_sockaddr.equal.reference placed before.machine finished events admitted complete).1⟩⟩
  · refine ⟨args.ra ▸ abi.2, childPreservedRegisters reached.regs known abi.1,
      reached.frame.trans childFrame, ?_, allowed, ?_⟩
    · simpa only [after, List.append_nil] using reached.replay.append (childReplay entry childRun)
    · have recorded := childMirrored (completion := completion) entry args admitted verified.script
      change Mirrored place completion initial (.send endpoint payload) before.machine
        ((Discv5.ShellSockaddr.RISCV64.Linux.programTrace placed before.machine).map .sockaddr) [] finished at recorded
      have trace := (Discv5.ShellSockaddr.RISCV64.Linux.exact_completed admitted complete).2
      rw [← trace] at recorded
      simpa only [after, List.append_nil] using reached.mirrored.append recorded
  · intro g t0 t1 t2 t3 a0
    cases g <;> simp_all [after, resumedRegisters]

end Discv5.ShellSend.RISCV64.Linux
