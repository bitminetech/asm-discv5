import Proofs.Discv5ShellReceiveRISCV64LinuxTimespec

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellSend.RISCV64.Linux (bytesViewSame)

set_option maxRecDepth 13000
set_option maxHeartbeats 1200000

def pollPointer (initial : Machine) : Address := (frame initial).base + 216

structure PollReady (place : Placement) (initial : Machine) (original : Registers)
    (socket : Socket) (before state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 35)
  arguments : Arguments initial state.registers
  delay : state.registers .s5 = before.registers .s5
  pointer : state.registers .a2 = before.registers .a2
  number : (pollCall place state.machine).number = 73
  fds : (pollCall place state.machine).fds = pollPointer initial
  count : (pollCall place state.machine).count = 1
  mask : (pollCall place state.machine).signalMask = 0
  size : (pollCall place state.machine).signalSetSize = 8
  timeout : (pollCall place state.machine).timeout = before.registers .a2
  descriptor : (pollCall place state.machine).descriptor = socket.descriptor.toBitVec.setWidth 32
  eventWord : mappedBytes (memoryView place state.machine) (pollPointer initial + 4) 4 = 1
  timerPreserved : ∀ i < 16,
    state.machine.mem[(place.backing (timerPointer initial + BitVec.ofNat 64 i)).toNat]? =
    before.machine.mem[(place.backing (timerPointer initial + BitVec.ofNat 64 i)).toNat]?
  saved : SavedFrame place initial state.machine original
  traceBound : state.trace.length ≤ before.trace.length + 9
  effects : state.effects = before.effects

theorem pollReady {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {before : RunState} (entry : Entry place table socket deadline initial)
    (reached : Reached place initial before (sitePC (pc initial) 26))
    (arguments : Arguments initial before.registers)
    (saved : SavedFrame place initial before.machine original) :
    ∃ next, PollReady place initial original socket before next := by
  let base := pc initial
  let s26 := before
  have r26 : Reached place initial s26 (sitePC base 26) := reached
  have zero26 : s26.registers .zero = 0#64 := (Option.some.inj (reached.regs .zero)).symm
  have stack26 : s26.registers .stack = wrapperStack initial := arguments.stack
  have load26 : LoadGranted initial ((operation 26).readAddress s26.registers) := by
    change LoadGranted initial (some (s26.registers .s1 + 0#64))
    rw [arguments.context, BitVec.add_zero]
    exact socketLoadGrant entry
  have edge26 : nextPC base 26 s26.registers = sitePC base 27 := by
    change (base + 72#64) + 4#64 = base + 76#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s27, e27⟩ := continueAt entry 26 r26
    (by intro h; cases h) rfl load26 (noStore initial) True.intro (by intro h; cases h) edge26
  have stack27 : s27.registers .stack = wrapperStack initial :=
    (congrFun e27.registers .stack).trans stack26
  have mem27 : s27.machine.mem = s26.machine.mem := e27.memory
  have edge27 : nextPC base 27 s27.registers = sitePC base 28 := by
    change (base + 76#64) + 2#64 = base + 78#64
    rw [BitVec.add_assoc]
    rfl
  have store27 : StoreGranted initial ((operation 27).writeAddress s27.registers) := by
    change StoreGranted initial (some (s27.registers .stack + 200#64, 4))
    rw [stack27, frameOffset]
    exact frameStoreGrant entry (offset := 216) (by simp) (by decide) (by decide)
  obtain ⟨s28, e28⟩ := continueAt entry 27 e27.reached
    (by intro h; cases h) rfl (noLoad initial) store27 True.intro (by intro h; cases h) edge27
  have stack28 : s28.registers .stack = wrapperStack initial :=
    (congrFun e28.registers .stack).trans stack27
  have edge28 : nextPC base 28 s28.registers = sitePC base 29 := by
    change (base + 78#64) + 2#64 = base + 80#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s29, e29⟩ := continueAt entry 28 e28.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge28
  have stack29 : s29.registers .stack = wrapperStack initial :=
    (congrFun e29.registers .stack).trans stack28
  have mem29 : s29.machine.mem = s28.machine.mem := e29.memory
  have edge29 : nextPC base 29 s29.registers = sitePC base 30 := by
    change (base + 80#64) + 2#64 = base + 82#64
    rw [BitVec.add_assoc]
    rfl
  have store29 : StoreGranted initial ((operation 29).writeAddress s29.registers) := by
    change StoreGranted initial (some (s29.registers .stack + 204#64, 4))
    rw [stack29, frameOffset]
    exact frameStoreGrant entry (offset := 220) (by simp) (by decide) (by decide)
  obtain ⟨s30, e30⟩ := continueAt entry 29 e29.reached
    (by intro h; cases h) rfl (noLoad initial) store29 True.intro (by intro h; cases h) edge29
  have stack30 : s30.registers .stack = wrapperStack initial :=
    (congrFun e30.registers .stack).trans stack29
  have edge30 : nextPC base 30 s30.registers = sitePC base 31 := by
    change (base + 82#64) + 2#64 = base + 84#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s31, e31⟩ := continueAt entry 30 e30.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge30
  have stack31 : s31.registers .stack = wrapperStack initial :=
    (congrFun e31.registers .stack).trans stack30
  have mem31 : s31.machine.mem = s30.machine.mem := e31.memory
  have edge31 : nextPC base 31 s31.registers = sitePC base 32 := by
    change (base + 84#64) + 2#64 = base + 86#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s32, e32⟩ := continueAt entry 31 e31.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge31
  have mem32 : s32.machine.mem = s31.machine.mem := e32.memory
  have edge32 : nextPC base 32 s32.registers = sitePC base 33 := by
    change (base + 86#64) + 2#64 = base + 88#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s33, e33⟩ := continueAt entry 32 e32.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge32
  have mem33 : s33.machine.mem = s32.machine.mem := e33.memory
  have edge33 : nextPC base 33 s33.registers = sitePC base 34 := by
    change (base + 88#64) + 2#64 = base + 90#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s34, e34⟩ := continueAt entry 33 e33.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge33
  have mem34 : s34.machine.mem = s33.machine.mem := e34.memory
  have edge34 : nextPC base 34 s34.registers = sitePC base 35 := by
    change (base + 90#64) + 4#64 = base + 94#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s35, e35⟩ := continueAt entry 34 e34.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge34
  have mem35 : s35.machine.mem = s34.machine.mem := e35.memory
  have fd : s27.registers .t0 = socket.descriptor.toBitVec := by
    rw [e27.registers]
    change mappedBytes (memoryView place s26.machine) (s26.registers .s1 + 0#64) 8 = _
    rw [arguments.context, BitVec.add_zero]
    exact socketWordStable entry reached.frame
  have event : s29.registers .t0 = 1#64 := by
    rw [e29.registers, e28.registers, e27.registers]
    change s26.registers .zero + 1#64 = _
    rw [zero26, BitVec.zero_add]
  have mem28 : s28.machine.mem = (writeRAM s27.machine (place.backing (pollPointer initial))
      4 (socket.descriptor.toBitVec.setWidth 32)).mem := by
    rw [e28.memory]
    change (writeRAM s27.machine (place.backing (s27.registers .stack + 200#64)) 4
      ((s27.registers .t0).setWidth 32)).mem = _
    rw [stack27, frameOffset, fd]
    rfl
  have mem30 : s30.machine.mem = (writeRAM s29.machine (place.backing ((frame initial).base + 220#64))
      4 1).mem := by
    rw [e30.memory]
    change (writeRAM s29.machine (place.backing (s29.registers .stack + 204#64)) 4
      ((s29.registers .t0).setWidth 32)).mem = _
    rw [stack29, frameOffset, event]
    rfl
  have tailMem := mem35.trans (mem34.trans (mem33.trans (mem32.trans mem31)))
  have savedFd := (saved.sameMemory mem27).storeScratch entry
    (offset := 216) (width := 4) (by simp) (by decide) (by decide) (by decide) mem28
  have savedEvent := (savedFd.sameMemory mem29).storeScratch entry
    (offset := 220) (width := 4) (by simp) (by decide) (by decide) (by decide) mem30
  have fdBytes := writeChunk entry (width := 4) (by simp)
    (frameStoreGrant entry (offset := 216) (by simp) (by decide) (by decide)) mem28
  have eventBytes := writeChunk entry (width := 4) (by simp)
    (frameStoreGrant entry (offset := 220) (by simp) (by decide) (by decide)) mem30
  have fdApart := frameStoreSeparate entry (left := 216) (right := 220)
    (w1 := 4) (w2 := 4) (by simp) (by decide) (by decide) (by decide) (by decide) mem30
  have timerFdApart := frameStoreSeparate entry (left := 224) (right := 216)
    (w1 := 16) (w2 := 4) (by simp) (by decide) (by decide) (by decide) (by decide) mem28
  have timerEvApart := frameStoreSeparate entry (left := 224) (right := 220)
    (w1 := 16) (w2 := 4) (by simp) (by decide) (by decide) (by decide) (by decide) mem30
  have registers := e35.reached.regs
  have args : Arguments initial s35.registers := by
    rw [e35.registers, e34.registers, e33.registers, e32.registers, e31.registers,
      e30.registers, e29.registers, e28.registers, e27.registers]
    exact argsOfUnchanged arguments rfl rfl rfl rfl
  have delay : s35.registers .s5 = before.registers .s5 := by
    rw [e35.registers, e34.registers, e33.registers, e32.registers, e31.registers,
      e30.registers, e29.registers, e28.registers, e27.registers]
    rfl
  have timer : s35.registers .a2 = before.registers .a2 := by
    rw [e35.registers, e34.registers, e33.registers, e32.registers, e31.registers,
      e30.registers, e29.registers, e28.registers, e27.registers]
    rfl
  have fds : s35.registers .a0 = pollPointer initial := by
    rw [e35.registers, e34.registers, e33.registers, e32.registers, e31.registers]
    change s30.registers .stack + 200#64 = _
    rw [stack30, frameOffset]
    rfl
  have number : s35.registers .a7 = 73#64 := by
    rw [e35.registers]
    change s34.registers .zero + _ = _
    rw [(Option.some.inj (e34.reached.regs .zero)).symm, BitVec.zero_add]
    rfl
  have count : s35.registers .a1 = 1#64 := by
    rw [e35.registers, e34.registers, e33.registers, e32.registers]
    change s31.registers .zero + _ = _
    rw [(Option.some.inj (e31.reached.regs .zero)).symm, BitVec.zero_add]
    rfl
  have mask : s35.registers .a3 = 0#64 := by
    rw [e35.registers, e34.registers, e33.registers]
    change s32.registers .zero + _ = _
    rw [(Option.some.inj (e32.reached.regs .zero)).symm, BitVec.zero_add]
    rfl
  have size : s35.registers .a4 = 8#64 := by
    rw [e35.registers, e34.registers]
    change s33.registers .zero + _ = _
    rw [(Option.some.inj (e33.reached.regs .zero)).symm, BitVec.zero_add]
    rfl
  have raw (reg : GPR) : readGPR s35.machine (r reg.number) = s35.registers reg := by
    unfold readGPR
    rw [GPR.runRead _ _ _ (registers reg)]
  have fdsRaw : readGPR s35.machine (r 10) = pollPointer initial := (raw .a0).trans fds
  refine ⟨s35, e35.reached, args, delay, timer, (raw .a7).trans number, fdsRaw,
    (raw .a1).trans count, (raw .a3).trans mask, (raw .a4).trans size, (raw .a2).trans timer,
    ?_, ?_, ?_, savedEvent.sameMemory tailMem, ?_, ?_⟩
  · change mappedBytes (memoryView place s35.machine) (readGPR s35.machine (r 10)) 4 = _
    rw [fdsRaw, ← fdBytes]
    apply bytesViewSame
    intro i inside
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    unfold pollPointer
    rw [tailMem]
    exact (fdApart i inside).trans (congrArg (fun m => m[(_ : Nat)]?) mem29)
  · unfold pollPointer
    rw [BitVec.add_assoc]
    rw [← eventBytes]
    apply bytesViewSame
    intro i _
    exact congrArg (fun mem => (mem[(place.backing ((frame initial).base + 220#64 + BitVec.ofNat 64 i)).toNat]?).getD 0) tailMem
  · intro i inside
    unfold timerPointer
    rw [tailMem]
    calc
      _ = s29.machine.mem[(place.backing ((frame initial).base + 224#64 + BitVec.ofNat 64 i)).toNat]? :=
        timerEvApart i inside
      _ = s28.machine.mem[(place.backing ((frame initial).base + 224#64 + BitVec.ofNat 64 i)).toNat]? := by rw [mem29]
      _ = s27.machine.mem[(place.backing ((frame initial).base + 224#64 + BitVec.ofNat 64 i)).toNat]? :=
        timerFdApart i inside
      _ = _ := by rw [mem27]; rfl
  · rw [e35.trace, e34.trace, e33.trace, e32.trace, e31.trace, e30.trace, e29.trace, e28.trace, e27.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    change s26.trace.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ s26.trace.length + 9
    omega
  · rw [e35.effects, e34.effects, e33.effects, e32.effects, e31.effects, e30.effects,
      e29.effects, e28.effects, e27.effects]

theorem PollReady.loan {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before state : RunState}
    (entry : Entry place table socket deadline initial)
    (ready : PollReady place initial original socket before state)
    (timer : before.registers .a2 = timerPointer initial ∨ before.registers .a2 = 0) :
    pollLoan place initial (pollCall place state.machine) := by
  unfold pollLoan
  rw [ready.fds, ready.timeout]
  refine ⟨readFrameLoan entry (offset := 216) (by decide), ?_, ?_⟩
  · unfold pollPointer
    rw [BitVec.add_assoc]
    exact writeFrameLoan entry (offset := 222) (by decide)
  · intro nonzero
    rcases timer with h | h
    · rw [h]
      exact ⟨readFrameLoan entry (offset := 224) (by decide), writeFrameLoan entry (offset := 224) (by decide)⟩
    · exact False.elim (nonzero h)

theorem PollReady.savedAfter {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before state after : RunState}
    (entry : Entry place table socket deadline initial)
    (ready : PollReady place initial original socket before state)
    (timer : before.registers .a2 = timerPointer initial ∨ before.registers .a2 = 0)
    (reply : PollCompletion)
    (memory : after.machine.mem = pollMemory place state.machine reply) :
    SavedFrame place initial after.machine original := by
  intro i
  apply (ready.saved i).transfer
  intro k hk
  rw [memory]
  apply pollOutside
  intro address permit alias
  have limit := i.isLt
  have savedFits : (16 + 8 * i.val) + 8 ≤ 240 := by omega
  have savedSpan := frameSpan entry savedFits k hk
  have savedIn : inRegions (writableRegions initial) _ := ⟨frame initial, by simp [writableRegions], savedSpan⟩
  have disjoint (off width j : Nat) (fits : off + width ≤ 240) (high : 72 ≤ off) (hj : j < width) :
      place.backing ((frame initial).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) ≠
      place.backing ((frame initial).base + BitVec.ofNat 64 (16 + 8 * i.val) + BitVec.ofNat 64 k) := by
    apply entry.scratchAliases
    · exact ⟨frame initial, by simp [writableRegions], frameSpan entry fits j hj⟩
    · exact savedIn
    · exact frameApart fits savedFits (.inr (by omega)) hj hk
  rcases permit with revents | ⟨nz, rest⟩
  · obtain ⟨j, hj, eq⟩ := revents
    rw [ready.fds] at eq
    unfold pollPointer at eq
    have eq' : address = (frame initial).base + 222#64 + BitVec.ofNat 64 j := by
      rw [← show (216#64 + 6#64) = 222#64 from rfl, ← BitVec.add_assoc]
      exact eq
    exact disjoint 222 2 j (by decide) (by decide) hj (eq' ▸ alias)
  · obtain ⟨j, hj, eq⟩ := rest
    rw [ready.timeout] at nz eq
    rcases timer with h | h
    · rw [h] at eq
      exact disjoint 224 16 j (by decide) (by decide) hj (eq ▸ alias)
    · exact nz h

theorem timerNonzero {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial) :
    timerPointer initial ≠ 0 := by
  have fits : (frame initial).base.toNat + 240 ≤ 2^64 :=
    entry.valid _ (by simp [writableRegions])
  intro zero
  have n := congrArg BitVec.toNat zero
  unfold timerPointer at n
  rw [BitVec.toNat_add] at n
  change (((frame initial).base.toNat + 224) % 2^64) = 0 at n
  rw [Nat.mod_eq_of_lt (by omega)] at n
  omega

theorem PollReady.timerWords {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before state : RunState}
    (entry : Entry place table socket deadline initial)
    (ready : PollReady place initial original socket before state) {ms : Nat}
    (timer : before.registers .a2 = timerPointer initial)
    (sec : WordAt place before.machine (timerPointer initial) (timerWords ms).1)
    (ns : WordAt place before.machine (timerPointer initial + 8) (timerWords ms).2) :
    (pollCall place state.machine).duration = some (timerWords ms) := by
  have sec' := sec.transfer (fun i hi => ready.timerPreserved i (by omega))
  have ns' := ns.transfer (s := before.machine) (t := state.machine) (by
    intro i inside
    have same := ready.timerPreserved (8 + i) (by omega)
    rw [← address_offset (timerPointer initial) 8 i] at same
    exact same)
  change (if readGPR state.machine (r 12) = 0 then none else
    some (mappedBytes (memoryView place state.machine) (readGPR state.machine (r 12)) 8,
      mappedBytes (memoryView place state.machine) (readGPR state.machine (r 12) + 8) 8)) = _
  have pointer : readGPR state.machine (r 12) = timerPointer initial := ready.timeout.trans timer
  rw [pointer, if_neg (timerNonzero entry)]
  change some (_, _) = _
  unfold WordAt at sec' ns'
  rw [sec', ns']

theorem PollReady.noTimer {place : Placement} {initial : Machine} {original : Registers}
    {socket : Socket} {before state : RunState} (ready : PollReady place initial original socket before state)
    (timer : before.registers .a2 = 0) :
    (pollCall place state.machine).duration = none := by
  change (if readGPR state.machine (r 12) = 0 then none else _) = _
  exact if_pos (ready.timeout.trans timer)

theorem PollReady.events {place : Placement} {initial : Machine} {original : Registers}
    {socket : Socket} {before state : RunState} (ready : PollReady place initial original socket before state) :
    (pollCall place state.machine).events = 1 := by
  have low (m : LinuxMapping) (a : Address) : (mappedBytes m a 4).setWidth 16 = mappedBytes m a 2 := by
    rw [Discv5.RISCV64.LinuxRAM.mappedBytes_four]
    exact BitVec.setWidth_append_eq_right
  change mappedBytes (memoryView place state.machine) (readGPR state.machine (r 10) + 4) 2 = _
  have fds : readGPR state.machine (r 10) = pollPointer initial := ready.fds
  rw [fds, ← low, ready.eventWord]
  rfl

end Discv5.ShellReceive.RISCV64.Linux
