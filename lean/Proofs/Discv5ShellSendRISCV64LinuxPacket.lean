import Proofs.Discv5ShellSendRISCV64LinuxOutcome

namespace Discv5.ShellSend.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ShellSockaddr (Layout sockaddr)

def OutsideSockaddr (initial : Machine) (v : Address) : Prop :=
  ¬(Discv5.ShellSockaddr.RISCV64.Linux.output (sockaddrAddress initial)).Contains v

theorem childWord {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion} {before after : RunState}
    {address value : Address} (entry : Entry place table socket action initial)
    (returned : ChildReturned place completion initial action before after)
    (writable : ∀ i < 8, Writable initial (address + BitVec.ofNat 64 i))
    (separate : ∀ i < 8, OutsideSockaddr initial (address + BitVec.ofNat 64 i))
    (old : WordAt place before.machine address value) :
    WordAt place after.machine address value := by
  apply old.transfer
  intro i bound
  apply returned.output
  rintro ⟨v, owned, alias⟩
  have within : (frame initial).Contains v := (sockaddrRegion entry).2 v owned
  have writableByte : Writable initial v := ⟨frame initial, by simp [scratch], within⟩
  by_cases equal : v = address + BitVec.ofNat 64 i
  · exact separate i bound (equal ▸ owned)
  · exact entry.scratchAliases _ _ writableByte (writable i bound) equal alias

theorem savedOutside {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    (offset : Nat) (fits : offset + 8 ≤ 56) :
    ∀ i < 8, OutsideSockaddr initial ((frame initial).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i byte inside
  have valid := entry.valid (frame initial) (by simp [scratch])
  have limit : (frame initial).base.toNat + 192 ≤ 2 ^ 64 := valid
  have noWrap : ((frame initial).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i).toNat =
      (frame initial).base.toNat + offset + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show offset + i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (frame initial).base.toNat + (offset + i) < 2 ^ 64 by omega)]
    omega
  have start : (sockaddrAddress initial).toNat = (frame initial).base.toNat + 64 := by
    unfold sockaddrAddress
    rw [BitVec.toNat_add]
    change ((frame initial).base.toNat + 64) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have lower : (sockaddrAddress initial).toNat ≤
      ((frame initial).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i).toNat := inside.1
  omega

theorem eventOutside {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    (offset : Nat) (fits : offset + 8 ≤ 24) :
    ∀ i < 8, OutsideSockaddr initial (eventAddress initial + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i byte inside
  have eventInside := wordSpan (entry.valid (eventStorage initial) (by simp [scratch])) fits i byte
  exact entry.distinctScratch _ ((sockaddrRegion entry).2 _ inside) eventInside

structure PacketReady (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (rf : Registers) (layout : Layout) (state : RunState) : Prop where
  reached : Reached place completion initial action state (sitePC (pc initial) 24)
  stack : state.registers .stack = (frame initial).base
  context : state.registers .s1 = contextAddress initial
  action : state.registers .s2 = actionAddress initial
  event : state.registers .s3 = eventAddress initial
  length : state.registers .a0 = BitVec.ofNat 64 layout.length
  frame : SavedFrame place initial state.machine rf
  size : WordAt place state.machine (eventAddress initial) 24#64
  kind : WordAt place state.machine (eventAddress initial + 8#64) 7#64
  clean : WordAt place state.machine (eventAddress initial + 16#64) 0#64
  bytes : ∀ i < 32, (currentView place state.machine).byteAt (sockaddrAddress initial + BitVec.ofNat 64 i) =
    (layout.byte i).toBitVec
  count : state.trace.length ≤ 57
  effects : state.effects = []

theorem packetReady {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial : Machine} {completion : Completion} {start : RunState} {rf : Registers}
    (entry : Entry place table socket (.send endpoint payload) initial)
    (ready : Preamble place completion initial (.send endpoint payload) rf start) :
    ∃ after, PacketReady place completion initial (.send endpoint payload) rf (sockaddr .linux socket.family endpoint) after ∧
      after.trace = nativePlan initial [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] ++
        childPlan (publicAddresses initial) socket.family.toBitVec (endpointTag endpoint) := by
  obtain ⟨before, entered⟩ := enterChild entry ready
  obtain ⟨after, returned⟩ := runChild entry entered.reached entered.handoff
  have laidOut := childLayout entry entered returned
  have stable : ∀ {address value}, WordAt place start.machine address value →
      (∀ i < 8, Writable initial (address + BitVec.ofNat 64 i)) →
      (∀ i < 8, OutsideSockaddr initial (address + BitVec.ofNat 64 i)) →
      WordAt place after.machine address value := fun old grant outside =>
    childWord entry returned grant outside (old.sameMemory entered.memory)
  have atEvent (offset : Nat) (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 24)
      {value : Address} (old : WordAt place start.machine (eventAddress initial + BitVec.ofNat 64 offset) value) :=
    stable old ((eventStoreGrant entry aligned fits) _ rfl).2 (eventOutside entry offset fits)
  have size : WordAt place after.machine (eventAddress initial) 24#64 := by
    have old : WordAt place start.machine (eventAddress initial + 0#64) 24#64 := by
      simpa only [BitVec.add_zero] using ready.eventSize
    simpa only [BitVec.add_zero] using atEvent 0 (by decide) (by decide) old
  refine ⟨after, ⟨returned.reached, ?_, ?_, ?_, ?_, laidOut.1, ?_, size,
    atEvent 8 (by decide) (by decide) ready.eventKind,
    atEvent 16 (by decide) (by decide) ready.eventError, laidOut.2.1, ?_,
    returned.effects.trans (entered.effects.trans ready.effects)⟩, ?_⟩
  · exact (returned.unchanged .stack (by decide) (by decide) (by decide) (by decide) (by decide)).trans entered.handoff.sp
  · exact (returned.unchanged .s1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans entered.context
  · exact (returned.unchanged .s2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans entered.action
  · exact (returned.unchanged .s3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans entered.event
  · intro i
    have fits : 8 * i.val + 8 ≤ 56 := by have := i.isLt; omega
    have align : (8 * i.val) % 8 = 0 := by omega
    exact stable (ready.frame i) ((frameStoreGrant entry align (by omega)) _ rfl).2
      (savedOutside entry _ fits)
  · obtain ⟨events, _, bound, trace⟩ := returned.completed
    rw [trace, List.length_append, List.length_map, entered.count, ready.count]
    omega
  · rw [laidOut.2.2, entered.trace, ready.trace]
    rfl

end Discv5.ShellSend.RISCV64.Linux
