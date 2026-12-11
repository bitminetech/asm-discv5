import Proofs.Discv5ShellReceiveRISCV64LinuxClockPeerScalar
import Proofs.Discv5ShellReceiveRISCV64LinuxClockGeometry
import Equal.Discv5ShellNowLinuxRISCV64

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

private theorem completeClockShift {place : Placement} {initial s : Machine} {alter : ClockRAM → ClockRAM}
    (permit : ClockMorph place initial alter) (c : ClockCompletion) (resume : Address) :
    completeClock place (timespec (sp initial)).base resume c (shiftRAM s alter) =
      shiftRAM (completeClock place (timespec (sp initial)).base resume c s) alter := by
  unfold completeClock
  have same := permit.writes s.mem c.bytes
  change put (put (put {s with mem := clockWrites place (timespec (sp initial)).base c.bytes (alter s.mem)}
    .x10 c.reply.status) .nextPC resume) .PC resume = _
  rw [same]
  rfl

theorem Replay.shift {place : Placement} {c : ClockCompletion} {initial s t : Machine}
    {trace : List Observation} {alter : ClockRAM → ClockRAM}
    (entry : Entry place initial) (permit : ClockMorph place initial alter)
    (run : Replay place c (pc initial) (sp initial) (link initial) s trace t)
    (grants : ∀ obs ∈ trace, Granted place initial obs)
    (stable : Stable place (pc initial) initial s) (registers : ∃ rf, agrees s rf) :
    Replay place c (pc initial) (sp initial) (link initial) (shiftRAM s alter) trace (shiftRAM t alter) ∧
      Stable place (pc initial) initial t ∧ ∃ rf, agrees t rf := by
  induction run with
  | done => exact ⟨.done _, stable, registers⟩
  | next slot ordinary atPC active fetched decoded retired tail ih =>
    obtain ⟨rf, known⟩ := registers
    have loc : Cursor place initial slot rf _ := ⟨stable, known, atPC⟩
    obtain ⟨next, paired⟩ := ordinaryPair (c := c) (alter := alter) slot entry loc permit ordinary
      (grants _ (List.mem_cons_self ..))
    have same := EStateM.Result.ok.inj (retired.symm.trans paired.native) |>.2
    subst next
    have rest := ih (fun e seen => grants e (List.mem_cons_of_mem _ seen)) paired.stable paired.registers
    exact ⟨paired.shifted.append rest.1, rest.2⟩
  | @clock sourceState ready final tail atPC active fetched decoded trapped number clockId buffer later ih =>
    obtain ⟨rf, known⟩ := registers
    have loc : Cursor place initial 4 rf sourceState := ⟨stable, known, atPC⟩
    have prior : sourceState.regs.get? .cur_privilege = some .User := (stable.1.registers .cur_privilege rfl).trans entry.ram.user
    have atTrap := prepare_clock_trap sourceState (sitePC (pc initial) 4) prior atPC
    have same := EStateM.Result.ok.inj (trapped.symm.trans atTrap) |>.2
    subst ready
    have calls : rf .a7 = 113#64 := Option.some.inj ((known .a7).symm.trans number)
    have id : rf .a0 = 1#64 := Option.some.inj ((known .a0).symm.trans clockId)
    have address : rf .a1 = (timespec (sp initial)).base := Option.some.inj ((known .a1).symm.trans buffer)
    have live : Cursor place (shiftRAM initial alter) 4 rf (shiftRAM sourceState alter) :=
      ⟨shiftedClockStable permit loc.stable, shiftedClockKnown known alter, loc.atPC⟩
    obtain ⟨advanced, _⟩ := clock_at (c := c) entry loc calls id address
    obtain ⟨_, shifted⟩ := clock_at (c := c) (permit.entry entry) live calls id address
    have complete :
        completeClock place (timespec (sp initial)).base (sitePC (pc initial) 5) c
          (put (shiftRAM sourceState alter) .nextPC (straight (pc initial) 4)) =
        shiftRAM (completeClock place (timespec (sp initial)).base (sitePC (pc initial) 5) c
          (put sourceState .nextPC (straight (pc initial) 4))) alter := by
      rw [clockPutShift]
      exact completeClockShift permit c _
    have rest := ih (fun e seen => grants e (List.mem_cons_of_mem _ seen)) advanced.stable ⟨_, advanced.known⟩
    exact ⟨(complete ▸ shifted).append rest.1, rest.2⟩

theorem Replay.commutePeer {place : Placement} {c : ClockCompletion} {initial s t : Machine}
    {trace : List Observation} {a : Address} {b : BitVec 8}
    (entry : Entry place initial) (peer : Peer place initial a)
    (run : Replay place c (pc initial) (sp initial) (link initial) s trace t)
    (grants : ∀ obs ∈ trace, Granted place initial obs)
    (stable : Stable place (pc initial) initial s) (registers : ∃ rf, agrees s rf) :
    Replay place c (pc initial) (sp initial) (link initial) (patch s a b) trace (patch t a b) ∧
      Stable place (pc initial) initial t ∧ ∃ rf, agrees t rf :=
  run.shift entry (ClockMorph.peer entry peer b) grants stable registers


theorem Replay.reback {p q : Placement} {c : ClockCompletion} {base stack stop : Address}
    {s t : Machine} {trace : List Observation}
    (run : Replay p c base stack stop s trace t) (same : p.backing = q.backing) :
    Replay q c base stack stop s trace t := by
  induction run with
  | done => exact .done _
  | next i ordinary atPC live fetched decoded retired _ ih =>
    exact .next i ordinary atPC live fetched decoded retired ih
  | clock atPC live fetched decoded trapped number clockId buffer _ ih =>
    have compat (u : Machine) :
        completeClock p (timespec stack).base (sitePC base 5) c u =
        completeClock q (timespec stack).base (sitePC base 5) c u := by
      unfold completeClock clockWrites
      rw [same]
    exact .clock atPC live fetched decoded trapped number clockId buffer ((compat _) ▸ ih)

end Discv5.ShellNow.LinuxRISCV64

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link ClockCompletion)

local notation "ClockEntry" => Discv5.ShellNow.LinuxRISCV64.Entry
local notation "ClockPeer" => Discv5.ShellNow.LinuxRISCV64.Peer
local notation "ClockStable" => Discv5.ShellNow.LinuxRISCV64.Stable
local notation "ClockCode" => Discv5.ShellNow.LinuxRISCV64.code
local notation "ClockComplete" => Discv5.ShellNow.LinuxRISCV64.finished
local notation "ClockReplay" => Discv5.ShellNow.LinuxRISCV64.Replay

theorem clockPeerLoan {place : Placement} {initial s : Machine} {a : Address}
    (peer : Peer place initial a) (start : pc s = clockBase (pc initial))
    (stack : sp s = wrapperStack initial) : ClockPeer (clockPlacement place s) s a := by
  refine ⟨peer.1, ?_, ?_⟩
  · intro v inside
    rw [start] at inside
    exact peer.2.2 v ⟨clockCode initial, by simp [stableRegions, executableRegions], inside⟩
  · rintro ⟨v, inside, alias⟩
    rw [stack] at inside
    exact peer.2.1 ⟨v, writeStackInside inside, alias⟩

theorem clockShiftedEntry {place : Placement} {s : Machine}
    {alter : RAM → RAM}
    (entry : ClockEntry (clockPlacement place s) s)
    (permit : Discv5.ShellNow.LinuxRISCV64.ClockMorph (clockPlacement place s) s alter) :
    ClockEntry (clockPlacement place (Discv5.ShellNow.LinuxRISCV64.shiftRAM s alter)) (Discv5.ShellNow.LinuxRISCV64.shiftRAM s alter) := by
  have stable (t : Machine)
      (updated : ClockStable (clockPlacement place (Discv5.ShellNow.LinuxRISCV64.shiftRAM s alter)) (pc s) (Discv5.ShellNow.LinuxRISCV64.shiftRAM s alter) t) :
      ClockStable (clockPlacement place s) (pc s) s t := by
    refine ⟨⟨updated.1.registers, updated.1.tags, updated.1.output, updated.1.counter, updated.1.choice⟩,
      (fun p pinned => (updated.2.1 p pinned).trans (permit.metadata s.mem p pinned)), ?_⟩
    intro p code
    exact (updated.2.2 p code).trans (permit.code s.mem p code)
  refine {entry with
    image := ?_
    ram := {entry.ram with
      profile := fun t ok => entry.ram.profile t (stable t ok)
      fetchRAM := ?_
      stackRAM := fun t ok p n align => entry.ram.stackRAM t (stable t ok) p n align
      unmasked := fun t ok p inside => entry.ram.unmasked t (stable t ok) p inside
      dataProfile := fun t ok => entry.ram.dataProfile t (stable t ok) }}
  · intro t ok p w sizes grant
    have before := entry.ram.fetchRAM t (stable t ok) p w sizes grant
    have bytes : mappedBytes (memoryView place (Discv5.ShellNow.LinuxRISCV64.shiftRAM s alter)) p w = mappedBytes (memoryView place s) p w :=
      Discv5.ShellSend.RISCV64.Linux.bytesViewSame _ _ _ _ (fun i hi =>
        congrArg (fun v => v.getD 0) (permit.code s.mem _ (grant i hi)))
    exact ⟨before.1, bytes ▸ before.2⟩
  · intro i hi
    have fits : i < (ClockCode (pc s)).size := Nat.lt_of_lt_of_le hi
      (show Discv5.ShellNow.LinuxRISCV64.imageBytes.length ≤ 52 from by decide +kernel)
    have bound := offset_in_region entry.codeExtent fits
    have same := permit.code s.mem (pc s + BitVec.ofNat 64 i) bound
    change (alter s.mem)[(place.backing (pc s + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    change (alter s.mem)[(place.backing (pc s + BitVec.ofNat 64 i)).toNat]? = _ at same
    rw [same]
    exact entry.image i hi

theorem clockPatch {place : Placement} {initial s t : Machine} {a : Address}
    {c : ClockCompletion} {trace : List Discv5.ShellNow.LinuxRISCV64.Observation}
    (peer : Peer place initial a) (b : BitVec 8) (start : pc s = clockBase (pc initial))
    (stack : sp s = wrapperStack initial)
    (entry : ClockEntry (clockPlacement place s) s)
    (done : ClockComplete (clockPlacement place s) c s t trace) :
    ClockEntry (clockPlacement place (patch s a b)) (patch s a b) ∧
    ClockComplete (clockPlacement place (patch s a b)) c (patch s a b) (patch t a b) trace ∧
    ∀ mid pre post, ClockReplay (clockPlacement place s) c (pc s) (sp s) (link s) s pre mid →
      ClockReplay (clockPlacement place s) c (pc s) (sp s) (link s) mid post t → trace = pre ++ post →
      ClockReplay (clockPlacement place (patch s a b)) c (pc s) (sp s) (link s) (patch s a b) pre (patch mid a b) ∧
      ClockReplay (clockPlacement place (patch s a b)) c (pc s) (sp s) (link s) (patch mid a b) post (patch t a b) := by
  let original := clockPlacement place s
  have localPeer := clockPeerLoan peer start stack
  have grants := (RISCV64.Linux.discv5_shell_now.equal.memorySafety original c s t trace entry done).1
  have stable : ClockStable original (pc s) s s := Discv5.ShellNow.LinuxRISCV64.Stable.refl ..
  have full := done.1.commutePeer (b := b) entry localPeer grants stable entry.registers
  have rebind : original.backing = (clockPlacement place (patch s a b)).backing := rfl
  refine ⟨clockShiftedEntry entry (Discv5.ShellNow.LinuxRISCV64.ClockMorph.peer entry localPeer b), ⟨full.1.reback rebind, done.2⟩, ?_⟩
  intro mid pre post before after split
  have head := before.commutePeer (b := b) entry localPeer (fun ev seen => grants ev (split ▸ List.mem_append_left _ seen))
    stable entry.registers
  have tail := after.commutePeer (b := b) entry localPeer (fun ev seen => grants ev (split ▸ List.mem_append_right _ seen))
    head.2.1 head.2.2
  exact ⟨head.1.reback rebind, tail.1.reback rebind⟩

end Discv5.ShellReceive.RISCV64.Linux
