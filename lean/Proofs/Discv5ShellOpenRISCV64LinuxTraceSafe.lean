import Proofs.Discv5ShellOpenRISCV64LinuxPublic

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

def FetchLoan (place : Placement) (owner : Machine) (groups : List (Address × Nat)) : Prop :=
  ∀ g ∈ groups, ∀ j < g.2, let addr := g.1 + BitVec.ofNat 64 j
    inRegions (executableRegions owner) addr ∧ place.mapping.executable addr ∧
      place.ordinary (place.backing addr)

def ReadAccess (place : Placement) (owner : Machine) (access : Option (Address × Nat)) : Prop :=
  access.elim True (fun (a, n) => readLoan place owner a n)

def WriteAccess (place : Placement) (owner : Machine) (access : Option (Address × Nat)) : Prop :=
  access.elim True (fun (a, n) => writeLoan place owner a n)

def CallLoan (place : Placement) (owner : Machine) : Call → Prop
  | .socket .. | .close .. => True
  | .setOption _ _ _ _ a _ _ => readLoan place owner a 4
  | .bind _ _ a n _ => readLoan place owner a n.toNat
  | .name _ _ a n _ => writeLoan place owner a 128 ∧ readLoan place owner n 4 ∧ writeLoan place owner n 4

def TraceGrant (place : Placement) (owner : Machine) : Observation → Prop
  | .user _ fetch read write _ =>
    FetchLoan place owner fetch ∧ ReadAccess place owner read ∧ WriteAccess place owner write
  | .sockaddr observation =>
    FetchLoan place owner observation.fetches ∧ ReadAccess place owner observation.read ∧
      WriteAccess place owner observation.write
  | .endpoint observation =>
    FetchLoan place owner observation.fetches ∧ ReadAccess place owner observation.read ∧
      WriteAccess place owner observation.write
  | .trap _ fetch call => FetchLoan place owner fetch ∧ CallLoan place owner call

def TraceWithin (place : Placement) (owner : Machine) (trace : List Observation) : Prop :=
  ∀ event ∈ trace, TraceGrant place owner event

theorem callerFetchGrant {place : Placement} {ep : UDPEndpoint} {initial s : Machine} {site : Site}
    (entry : Entry place ep initial) (current : currentAt initial s site) :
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
    entry.ordinaryBacking _ ⟨code initial, by simp [executableRegions], covered⟩⟩

theorem endpointTraceGrant {place : Placement} {ep : UDPEndpoint} {initial start : Machine} {event : EndpointObservation}
    (entry : Entry place ep initial)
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

theorem sockaddrArgRegs {place : Discv5.ShellSockaddr.RISCV64.Linux.Placement} {s : Machine}
    (entry : Discv5.ShellSockaddr.RISCV64.Linux.Entry place s) :
    readGPR s (r 10) = Discv5.ShellSockaddr.RISCV64.Linux.source s ∧
      readGPR s (r 12) = Discv5.ShellSockaddr.RISCV64.Linux.destination s := by
  obtain ⟨rf, good⟩ := entry.fullRegs
  have src := good .a0
  have dst := good .a2
  change s.regs.get? .x10 = some (rf .a0) at src
  change s.regs.get? .x12 = some (rf .a2) at dst
  have readSrc : (rX_bits (r 10)).run s = .ok (rf .a0) s :=
    Discv5.ShellSockaddr.RISCV64.Linux.GPR.run_read s .a0 _ src
  have readDst : (rX_bits (r 12)).run s = .ok (rf .a2) s :=
    Discv5.ShellSockaddr.RISCV64.Linux.GPR.run_read s .a2 _ dst
  simp only [readGPR, readSrc, readDst, Discv5.ShellSockaddr.RISCV64.Linux.source,
    Discv5.ShellSockaddr.RISCV64.Linux.destination, src, dst, Option.getD_some, and_self]

theorem sockaddrTraceGrant {place : Placement} {ep : UDPEndpoint} {initial start : Machine} {event : Discv5.ShellSockaddr.RISCV64.Linux.Observation}
    (entry : Entry place ep initial)
    (address : pc start = sockaddrBase (pc initial))
    (checked : Discv5.ShellSockaddr.RISCV64.Linux.Entry (sockaddrPlacement place start) start)
    (source : readLoan place initial (readGPR start (r 10)) 32)
    (target : writeLoan place initial (readGPR start (r 12)) 32)
    (grant : Discv5.ShellSockaddr.RISCV64.Linux.Granted (sockaddrPlacement place start) start event) :
    TraceGrant place initial (.sockaddr event) := by
  obtain ⟨src, dst⟩ := sockaddrArgRegs checked
  rw [src] at source
  rw [dst] at target
  refine ⟨?_, ?_, ?_⟩
  · intro g member j hi
    obtain ⟨inside, exec⟩ := grant.1 g member j hi
    change (Discv5.ShellSockaddr.RISCV64.Linux.code (pc start)).Contains _ at inside
    rw [address] at inside
    exact ⟨⟨sockaddrCode initial, by simp [executableRegions], inside⟩, exec, entry.ordinaryBacking _ ⟨sockaddrCode initial, by simp [executableRegions], inside⟩⟩
  · unfold ReadAccess
    cases access : event.read with
    | none => exact True.intro
    | some pair =>
      obtain ⟨a, n⟩ := pair
      intro j hi
      have inside := (grant.2.1 a n access).2.2 j hi
      obtain ⟨i, fits, atOffset⟩ := region_offset_exists checked.inputExtent inside.1
      change i < 32 at fits
      change a + BitVec.ofNat 64 j =
        Discv5.ShellSockaddr.RISCV64.Linux.source start + BitVec.ofNat 64 i at atOffset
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
        Discv5.ShellSockaddr.RISCV64.Linux.destination start + BitVec.ofNat 64 i at atOffset
      dsimp only
      rw [atOffset]
      exact target i fits

theorem Replay.traceSafe {place : Placement} {ep : UDPEndpoint} {initial s t : Machine} {trace : List Observation} {effects : List Receipt}
    {c : Exchange} (entry : Entry place ep initial) (run : Replay place c initial s trace effects t) :
    TraceWithin place initial trace := by
  induction run with
  | done => simp [TraceWithin]
  | ordinary site actual notTrap allowed step _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨callerFetchGrant entry actual, allowed⟩
    · exact ih event later
  | sockaddr childPlace linked start live returns checked source target child _ ih =>
    subst childPlace
    have allowed := (RISCV64.Linux.discv5_shell_sockaddr.equal.memorySafety _ _ _ _ checked child).1
    intro event member
    rcases List.mem_append.mp member with localEvent | later
    · obtain ⟨observed, present, rfl⟩ := List.mem_map.mp localEvent
      exact sockaddrTraceGrant entry start checked source target (allowed observed present)
    · exact ih event later
  | endpoint childPlace linked start live returns checked source target child _ ih =>
    subst childPlace
    have allowed := (RISCV64.Linux.discv5_shell_endpoint.equal.memorySafety _ _ _ _ checked child).1
    intro event member
    rcases List.mem_append.mp member with localEvent | later
    · obtain ⟨observed, present, rfl⟩ := List.mem_map.mp localEvent
      exact endpointTraceGrant entry start checked source target (allowed observed present)
    · exact ih event later
  | trap site actual op offset isTrap grant trap _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨callerFetchGrant entry actual, by cases op <;> exact grant⟩
    · exact ih event later


end Discv5.ShellOpen.RISCV64.Linux
