import Proofs.Discv5ShellReceiveRISCV64LinuxDatagram

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option maxRecDepth 14000

theorem eventAddressNat {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    {k : Nat} (inside : k ≤ eventCapacity) :
    (eventAddress initial k).toNat = (eventStorage initial).base.toNat + k := by
  have endFits := entry.eventEnd
  unfold eventAddress
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega)]

structure PadLoop (place : Placement) (initial : Machine) (original : Registers)
    (sender : Discv5.ENREndpoint.Endpoint) (bytes : List UInt8) (index : Nat) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 76)
  stack : state.registers .stack = wrapperStack initial
  saved : SavedFrame place initial state.machine original
  header : DatagramHeader place initial state.machine sender bytes
  nextByte : state.registers .t1 = eventAddress initial (56 + bytes.length + index)
  endByte : state.registers .t2 = eventAddress initial (56 + bytes.length + tailPadding bytes.length)
  cleared : ∀ j < index, ByteAt place state.machine (eventAddress initial (56 + bytes.length + j)) 0

theorem padIterate {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {sender : Discv5.ENREndpoint.Endpoint} {bytes : List UInt8} {state : RunState} {index : Nat}
    (entry : Entry place table socket deadline initial) (loop : PadLoop place initial original sender bytes index state)
    (fits : 56 + bytes.length + tailPadding bytes.length ≤ eventCapacity) (more : index < tailPadding bytes.length) :
    ∃ next, PadLoop place initial original sender bytes (index + 1) next ∧
      next.trace.length ≤ state.trace.length + 4 ∧ next.effects = state.effects := by
  let base := pc initial
  let offset := 56 + bytes.length + index
  have room : offset + 1 ≤ eventCapacity := by dsimp [offset]; omega
  have greater : ¬(state.registers .t2).toNat ≤ (state.registers .t1).toNat := by
    rw [loop.nextByte, loop.endByte, eventAddressNat entry fits, eventAddressNat entry (by dsimp [offset] at room; omega)]
    omega
  have edge76 : nextPC base 76 state.registers = sitePC base 77 := by
    change (if (state.registers .t2).toNat ≤ (state.registers .t1).toNat
      then base + 222#64 + 32#64 else base + 222#64 + 4#64) = base + 226#64
    rw [if_neg greater, BitVec.add_assoc]
    rfl
  obtain ⟨s77, e77⟩ := continueAt entry 76 loop.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge76
  have target : s77.registers .t1 = eventAddress initial offset :=
    (congrFun e77.registers .t1).trans loop.nextByte
  have store77 : StoreGranted initial ((operation 77).writeAddress s77.registers) := by
    change StoreGranted initial (some (s77.registers .t1 + 0#64, 1))
    rw [target, BitVec.add_zero]
    exact eventStoreGrant entry (width := 1) (by decide) (Nat.mod_one _) room
  have edge77 : nextPC base 77 s77.registers = sitePC base 78 := by
    change (base + 226#64) + 4#64 = base + 230#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s78, e78⟩ := continueAt entry 77 e77.reached
    (by intro h; cases h) rfl (noLoad initial) store77 True.intro (by intro h; cases h) edge77
  have edge78 : nextPC base 78 s78.registers = sitePC base 79 := by
    change (base + 230#64) + 2#64 = base + 232#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s79, e79⟩ := continueAt entry 78 e78.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge78
  have edge79 : nextPC base 79 s79.registers = sitePC base 76 := by
    change (base + 232#64) + (-10#64) = base + 222#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨next, eNext⟩ := continueAt entry 79 e79.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge79
  have written : s78.machine.mem = (writeRAM s77.machine (place.backing (eventAddress initial offset)) 1 0).mem := by
    rw [e78.memory]
    change (writeRAM s77.machine (place.backing (s77.registers .t1 + 0#64)) 1
      ((s77.registers .zero).setWidth 8)).mem = _
    rw [target, BitVec.add_zero, (Option.some.inj (e77.reached.regs .zero)).symm]
    rfl
  have tailMem : next.machine.mem = s78.machine.mem := eNext.memory.trans e79.memory
  have priorOutside : ∀ j < offset,
      next.machine.mem[(place.backing (eventAddress initial j)).toNat]? =
      state.machine.mem[(place.backing (eventAddress initial j)).toNat]? := by
    intro j hj
    have separate := eventUnchanged entry (left := 0) (wl := offset)
      (wr := 1) (by decide) (Nat.mod_one _) (by omega) room (Or.inl (by omega)) written j hj
    rw [eventOffset, Nat.zero_add] at separate
    rw [tailMem, separate, e77.memory]
    rfl
  have header := loop.header.transfer (fun j hj => priorOutside j (by dsimp [offset]; omega))
  have saved := ((loop.saved.sameMemory e77.memory).storeEvent entry (width := 1) (by decide) (Nat.mod_one _) room written).sameMemory tailMem
  refine ⟨next, ⟨eNext.reached, ?_, saved, header, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [eNext.registers, e79.registers, e78.registers, e77.registers]
    exact loop.stack
  · rw [eNext.registers, e79.registers, e78.registers]
    change s77.registers .t1 + 1#64 = _
    rw [target, eventOffset]
    rfl
  · rw [eNext.registers, e79.registers, e78.registers, e77.registers]
    exact loop.endByte
  · intro j hj
    by_cases current : j = index
    · subst j
      have zero := writeChunk entry (width := 1) (by simp)
        (eventStoreGrant entry (width := 1) (by decide) (Nat.mod_one _) room) written
      change (memoryView place s78.machine).byteAt (eventAddress initial offset) = 0#8 at zero
      change (next.machine.mem[(place.backing (eventAddress initial offset)).toNat]?).getD 0 = 0#8
      rw [tailMem]
      exact zero
    · have before := loop.cleared j (by omega)
      have preserved := priorOutside (56 + bytes.length + j) (by dsimp [offset]; omega)
      change (next.machine.mem[(place.backing (eventAddress initial (56 + bytes.length + j))).toNat]?).getD 0 = 0#8
      rw [preserved]
      exact before
  · rw [eNext.trace, e79.trace, e78.trace, e77.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [eNext.effects, e79.effects, e78.effects, e77.effects]

theorem padFinish {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {sender : Discv5.ENREndpoint.Endpoint} {bytes : List UInt8} {state : RunState}
    (entry : Entry place table socket deadline initial)
    (loop : PadLoop place initial original sender bytes (tailPadding bytes.length) state) :
    ∃ next, Reached place initial next (sitePC (pc initial) 86) ∧
      next.registers .stack = wrapperStack initial ∧ SavedFrame place initial next.machine original ∧
      EventImage place initial next.machine (.datagram sender bytes) ∧
      next.trace.length ≤ state.trace.length + 1 ∧ next.effects = state.effects := by
  let base := pc initial
  have endPC : nextPC base 76 state.registers = sitePC base 86 := by
    change (if (state.registers .t2).toNat ≤ (state.registers .t1).toNat
      then base + 222#64 + 32#64 else base + 222#64 + 4#64) = base + 254#64
    rw [loop.nextByte, loop.endByte, if_pos (Nat.le_refl _), BitVec.add_assoc]
    rfl
  obtain ⟨next, endLoop⟩ := continueAt entry 76 loop.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) endPC
  have header := loop.header.sameMemory endLoop.memory
  refine ⟨next, endLoop.reached, (congrFun endLoop.registers .stack).trans loop.stack,
    loop.saved.sameMemory endLoop.memory, ⟨header.size, header.kind, header.source, header.count, header.payload, ?_⟩,
    ?_, endLoop.effects⟩
  · intro j hj
    have old := loop.cleared j hj
    unfold ByteAt memoryView at old ⊢
    rw [endLoop.memory]
    exact old
  · rw [endLoop.trace]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.le_refl]

theorem padRun {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {sender : Discv5.ENREndpoint.Endpoint} {bytes : List UInt8}
    (entry : Entry place table socket deadline initial)
    (fits : 56 + bytes.length + tailPadding bytes.length ≤ eventCapacity) (remaining : Nat) :
    ∀ {index state}, index + remaining = tailPadding bytes.length →
    PadLoop place initial original sender bytes index state →
    ∃ next, Reached place initial next (sitePC (pc initial) 86) ∧
      next.registers .stack = wrapperStack initial ∧ SavedFrame place initial next.machine original ∧
      EventImage place initial next.machine (.datagram sender bytes) ∧
      next.trace.length ≤ state.trace.length + 4 * remaining + 1 ∧ next.effects = state.effects := by
  induction remaining with
  | zero =>
    intro index state count loop
    have done : index = tailPadding bytes.length := by omega
    rw [done] at loop
    obtain ⟨next, reached, stack, saved, image, bound, effects⟩ := padFinish entry loop
    exact ⟨next, reached, stack, saved, image, by omega, effects⟩
  | succ rest ih =>
    intro index state count loop
    obtain ⟨mid, again, taken, effects⟩ := padIterate entry loop fits (by omega)
    obtain ⟨next, reached, stack, saved, image, bound, tailEffects⟩ := ih (by omega) again
    exact ⟨next, reached, stack, saved, image, by omega, tailEffects.trans effects⟩

theorem datagramPublished {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {sender : Discv5.ENREndpoint.Endpoint} {bytes : List UInt8} {before state : RunState}
    (entry : Entry place table socket deadline initial)
    (fit : bytes.length ≤ packetCapacity)
    (padding : PadReady place initial original before sender bytes state) :
    ∃ next, EventPublished place initial original before (.datagram sender bytes) next := by
  have start : PadLoop place initial original sender bytes 0 state :=
    ⟨padding.reached, padding.stack, padding.saved, padding.header, padding.nextByte, padding.endByte, by omega⟩
  obtain ⟨next, reached, stack, saved, image, bound, effects⟩ :=
    padRun entry (padded_fit fit) (tailPadding bytes.length) (by omega) start
  refine ⟨next, reached, stack, saved, image, ?_, effects.trans padding.effects⟩
  have limit := tailPadding_lt bytes.length
  have pre := padding.traceBound
  omega

end Discv5.ShellReceive.RISCV64.Linux
