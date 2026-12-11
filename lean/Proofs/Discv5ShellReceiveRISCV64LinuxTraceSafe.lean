import Proofs.Discv5ShellReceiveRISCV64LinuxPrefix

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp)

set_option linter.unusedSimpArgs false

local notation "Clock" => Discv5.ShellNow.LinuxRISCV64.Observation
local notation "EP" => Discv5.ShellEndpoint.LinuxRISCV64.Observation

def FetchLoan (place : Placement) (owner : Machine) (groups : List (Address × Nat)) : Prop :=
  ∀ g ∈ groups, ∀ j < g.2, let addr := g.1 + BitVec.ofNat 64 j
    inRegions (executableRegions owner) addr ∧ place.mapping.executable addr ∧
      place.ordinary (place.backing addr)

def ReadAccess (place : Placement) (owner : Machine) (access : Option (Address × Nat)) : Prop :=
  access.elim True (fun (a, n) => readLoan place owner a n)

def WriteAccess (place : Placement) (owner : Machine) (access : Option (Address × Nat)) : Prop :=
  access.elim True (fun (a, n) => writeLoan place owner a n)

def TraceGrant (place : Placement) (owner : Machine) : Observation → Prop
  | .user _ fetch read write _ =>
    FetchLoan place owner fetch ∧ ReadAccess place owner read ∧ WriteAccess place owner write
  | .clock observation =>
    FetchLoan place owner observation.fetches ∧ ReadAccess place owner observation.read ∧
      ∀ a ∈ observation.kernelWrites, writeLoan place owner a 1
  | .endpoint observation =>
    FetchLoan place owner observation.fetches ∧ ReadAccess place owner observation.read ∧
      WriteAccess place owner observation.write
  | .poll _ fetch call => FetchLoan place owner fetch ∧ pollLoan place owner call
  | .receive _ fetch call => FetchLoan place owner fetch ∧ receiveLoan place owner call

def TraceWithin (place : Placement) (owner : Machine) (trace : List Observation) : Prop :=
  ∀ event ∈ trace, TraceGrant place owner event

theorem callerFetchGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial s : Machine} {site : Site}
    (entry : Entry place table socket deadline initial) (current : currentAt initial s site) :
    FetchLoan place initial (granulesAt (pc s) site.encoding) := by
  have now : pc s = pc initial + BitVec.ofNat 64 site.offset := by
    simp only [pc, current.2.1, Option.getD_some]
  intro g member j hi
  rw [now] at member
  have bound := entry.valid (code initial) (by simp [stableRegions, executableRegions])
  have covered := covered_granules bound entry.codeAlignment (siteGeometry current.1) member j hi
  have inside : inRegions (executableRegions initial) (g.1 + BitVec.ofNat 64 j) :=
    ⟨code initial, by simp [executableRegions], covered⟩
  exact ⟨inside, entry.exec _ inside,
    entry.ordinaryBacking _ ⟨code initial, by simp [stableRegions, executableRegions], covered⟩⟩

theorem clockTraceGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial start : Machine} {event : Clock}
    (entry : Entry place table socket deadline initial)
    (address : pc start = clockBase (pc initial)) (stack : sp start = wrapperStack initial)
    (grant : Discv5.ShellNow.LinuxRISCV64.Granted (clockPlacement place start) start event) :
    TraceGrant place initial (.clock event) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g member j hi
    obtain ⟨inside, exec⟩ := grant.1 g member j hi
    rw [address] at inside
    exact ⟨clockInside inside, exec, entry.ordinaryBacking _
      ⟨clockCode initial, by simp [stableRegions, executableRegions], inside⟩⟩
  · unfold ReadAccess
    cases read : event.read with
    | none => exact True.intro
    | some pair =>
      obtain ⟨a, n⟩ := pair
      intro j hi
      obtain ⟨_, _, span, permitted⟩ := grant.2.1 a n read
      have inside := span j hi
      rw [stack] at inside
      have member := readStackInside (initial := initial) inside
      exact ⟨member, permitted j hi,
        entry.ordinaryBacking _ ⟨frame initial, by simp [writableRegions, stableRegions], clockLoanInFrame inside⟩⟩
  · intro a member j hi
    have zero : j = 0 := by omega
    subst j
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    obtain ⟨inside, permitted⟩ := grant.2.2 a member
    rw [stack] at inside
    exact ⟨writeStackInside inside, permitted,
      entry.ordinaryBacking _ ⟨frame initial, by simp [writableRegions, stableRegions], clockLoanInFrame inside⟩⟩

theorem endpointTraceGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial start : Machine} {event : EP}
    (entry : Entry place table socket deadline initial)
    (address : pc start = endpointBase (pc initial))
    (checked : Discv5.ShellEndpoint.LinuxRISCV64.Entry (endpointPlacement place start) start)
    (source : readLoan place initial (readGPR start (r 10)) 24)
    (target : writeLoan place initial (readGPR start (r 11)) 32)
    (grant : Discv5.ShellEndpoint.LinuxRISCV64.Granted (endpointPlacement place start) start event) :
    TraceGrant place initial (.endpoint event) := by
  obtain ⟨src, dst⟩ := endpointArgRegs checked
  rw [src] at source
  rw [dst] at target
  refine ⟨?_, ?_, ?_⟩
  · intro g member j hi
    obtain ⟨inside, exec⟩ := grant.1 g member j hi
    change (Discv5.ShellEndpoint.LinuxRISCV64.code (pc start)).Contains _ at inside
    rw [address] at inside
    exact ⟨endpointExecute inside, exec, entry.ordinaryBacking _ ⟨endpointCode initial, by simp [executableRegions], inside⟩⟩
  · unfold ReadAccess
    cases access : event.read with
    | none => exact True.intro
    | some pair =>
      obtain ⟨a, n⟩ := pair
      intro j hi
      have inside := (grant.2.1 a n access).2.2 j hi
      obtain ⟨i, fits, atOffset⟩ := region_offset_exists checked.inputExtent inside.1
      change i < 24 at fits
      change a + BitVec.ofNat 64 j =
        Discv5.ShellEndpoint.LinuxRISCV64.source start + BitVec.ofNat 64 i at atOffset
      dsimp only
      rw [atOffset]
      exact source i fits
  · unfold WriteAccess
    cases access : event.write with
    | none => exact True.intro
    | some pair =>
      obtain ⟨a, n⟩ := pair
      intro j hi
      have inside := (grant.2.2 a n access).2.2 j hi
      obtain ⟨i, fits, atOffset⟩ := region_offset_exists checked.outputExtent inside.1
      change i < 32 at fits
      change a + BitVec.ofNat 64 j =
        Discv5.ShellEndpoint.LinuxRISCV64.destination start + BitVec.ofNat 64 i at atOffset
      dsimp only
      rw [atOffset]
      exact target i fits

theorem Replay.traceSafe {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial s t : Machine} {trace : List Observation} {effects : List Effect}
    (entry : Entry place table socket deadline initial) (run : Replay place initial s trace effects t) :
    TraceWithin place initial trace := by
  induction run with
  | done => simp [TraceWithin]
  | ordinary site actual notTrap allowed step _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨callerFetchGrant entry actual, allowed⟩
    · exact ih event later
  | clock c childPlace linked start live returns stack checked child _ ih =>
    subst childPlace
    have allowed := (RISCV64.Linux.discv5_shell_now.equal.memorySafety _ c _ _ _ checked child).1
    intro event member
    rcases List.mem_append.mp member with localEvent | later
    · obtain ⟨observed, present, rfl⟩ := List.mem_map.mp localEvent
      exact clockTraceGrant entry start stack (allowed observed present)
    · exact ih event later
  | endpoint childPlace linked start live returns checked source target child _ ih =>
    subst childPlace
    have allowed := (RISCV64.Linux.discv5_shell_endpoint.equal.memorySafety _ _ _ _ checked child).1
    intro event member
    rcases List.mem_append.mp member with localEvent | later
    · obtain ⟨observed, present, rfl⟩ := List.mem_map.mp localEvent
      exact endpointTraceGrant entry start checked source target (allowed observed present)
    · exact ih event later
  | poll site actual offset isTrap grant call trap c _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨callerFetchGrant entry actual, grant⟩
    · exact ih event later
  | receive site actual offset isTrap grant call flags trap c _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨callerFetchGrant entry actual, grant⟩
    · exact ih event later

end Discv5.ShellReceive.RISCV64.Linux
