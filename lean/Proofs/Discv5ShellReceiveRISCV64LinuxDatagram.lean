import Proofs.Discv5ShellReceiveRISCV64LinuxPayload

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

structure DatagramHeader (place : Placement) (initial state : Machine)
    (sender : Discv5.ENREndpoint.Endpoint) (bytes : List UInt8) : Prop where
  size : WordAt place state (eventAddress initial 0)
    (BitVec.ofNat 64 (Event.size (.datagram sender bytes)))
  kind : WordAt place state (eventAddress initial 8) 1
  count : WordAt place state (eventAddress initial 48) (BitVec.ofNat 64 bytes.length)
  source : SenderImage place initial state sender
  payload : PayloadImage place initial state bytes

theorem DatagramHeader.transfer {place : Placement} {initial before after : Machine}
    {sender : Discv5.ENREndpoint.Endpoint} {bytes : List UInt8}
    (old : DatagramHeader place initial before sender bytes)
    (same : ∀ j < 56 + bytes.length,
      after.mem[(place.backing (eventAddress initial j)).toNat]? =
      before.mem[(place.backing (eventAddress initial j)).toNat]?) :
    DatagramHeader place initial after sender bytes :=
  ⟨old.size.transfer (fun j hj => by rw [eventOffset]; exact same _ (by omega)),
    old.kind.transfer (fun j hj => by rw [eventOffset]; exact same _ (by omega)),
    old.count.transfer (fun j hj => by rw [eventOffset]; exact same _ (by omega)),
    old.source.transfer (fun j hj => by rw [eventOffset]; exact same _ (by omega)),
    old.payload.transfer (fun j hj => by rw [eventOffset]; exact same _ (by omega))⟩

theorem DatagramHeader.sameMemory {place : Placement} {initial before after : Machine}
    {sender : Discv5.ENREndpoint.Endpoint} {bytes : List UInt8}
    (old : DatagramHeader place initial before sender bytes) (same : after.mem = before.mem) :
    DatagramHeader place initial after sender bytes :=
  old.transfer (fun _ _ => by rw [same])

def roundedSize (length : Nat) : Address :=
  (BitVec.ofNat 64 length + 63#64) &&& (-8#64)

theorem roundedSize_exact {length : Nat} (fits : length ≤ packetCapacity) :
    roundedSize length = BitVec.ofNat 64 (56 + length + tailPadding length) := by
  have all : ∀ n : Fin 1281, roundedSize n.val =
      BitVec.ofNat 64 (56 + n.val + tailPadding n.val) := by decide +kernel
  exact all ⟨length, by change length ≤ 1280 at fits; omega⟩

structure PadReady (place : Placement) (initial : Machine) (original : Registers)
    (before : RunState) (sender : Discv5.ENREndpoint.Endpoint) (bytes : List UInt8) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 76)
  stack : state.registers .stack = wrapperStack initial
  saved : SavedFrame place initial state.machine original
  header : DatagramHeader place initial state.machine sender bytes
  nextByte : state.registers .t1 = eventAddress initial (56 + bytes.length)
  endByte : state.registers .t2 = eventAddress initial (56 + bytes.length + tailPadding bytes.length)
  traceBound : state.trace.length ≤ before.trace.length + 11
  effects : state.effects = before.effects

theorem afterEndpointBranch {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial trap : Machine} {original : Registers} {before state : RunState}
    {reply : ReceiveCompletion} {packet : Datagram} (entry : Entry place table socket deadline initial)
    (call : EndpointExit place initial original trap before reply packet state) :
    ∃ next,
      Reached place initial next (sitePC (pc initial)
        (if (Discv5.ShellEndpoint.reference packet.sender).1 = 0 then 81 else 67)) ∧
      Arguments initial next.registers ∧ SavedFrame place initial next.machine original ∧
      next.registers .s4 = 97#64 ∧ next.registers .s5 = BitVec.ofNat 64 (min packetCapacity packet.bytes.length) ∧
      next.machine.mem = state.machine.mem ∧ next.effects = state.effects ∧
      next.trace.length ≤ state.trace.length + 2 := by
  let base := pc initial
  have edge65 : nextPC base 65 state.registers = sitePC base 66 := by
    change (base + 184#64) + 4#64 = base + 188#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s66, e66⟩ := continueAt entry 65 call.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge65
  have value : s66.registers .a0 = _ := (congrFun e66.registers .a0).trans call.value
  have edge66 : nextPC base 66 s66.registers = sitePC base
      (if (Discv5.ShellEndpoint.reference packet.sender).1 = 0 then 81 else 67) := by
    change (if ((s66.registers .a0 == s66.registers .zero) == true) = true
      then base + 188#64 + 50#64 else base + 188#64 + 2#64) = _
    rw [value, (Option.some.inj (e66.reached.regs .zero)).symm]
    by_cases h : (Discv5.ShellEndpoint.reference packet.sender).1 = 0
    · rw [if_pos h, h]
      change (base + 188#64) + 50#64 = base + 238#64
      rw [BitVec.add_assoc]
      rfl
    · have different : ((Discv5.ShellEndpoint.reference packet.sender).1 == 0#64) = false :=
        beq_eq_false_iff_ne.mpr h
      rw [if_neg h, different]
      change (base + 188#64) + 2#64 = base + 190#64
      rw [BitVec.add_assoc]
      rfl
  obtain ⟨next, branch⟩ := continueAt entry 66 e66.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge66
  have aux : s66.registers .s4 = 97#64 := by
    rw [e66.registers]
    change state.registers .zero + 97#64 = _
    rw [(Option.some.inj (call.reached.regs .zero)).symm, BitVec.zero_add]
  have memory : next.machine.mem = state.machine.mem := branch.memory.trans e66.memory
  refine ⟨next, branch.reached, ?_, call.saved.sameMemory memory, ?_, ?_, memory,
    branch.effects.trans e66.effects, ?_⟩
  · rw [branch.registers, e66.registers]
    exact argsOfUnchanged call.arguments rfl rfl rfl rfl
  · exact (congrFun branch.registers .s4).trans aux
  · exact (congrFun branch.registers .s5).trans ((congrFun e66.registers .s5).trans call.count)
  · rw [branch.trace, e66.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem datagramHeader {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before : RunState}
    {sender : Discv5.ENREndpoint.Endpoint} {bytes : List UInt8} (entry : Entry place table socket deadline initial)
    (ready : Reached place initial before (sitePC (pc initial) 67))
    (args : Arguments initial before.registers)
    (saved : SavedFrame place initial before.machine original)
    (count : before.registers .s5 = BitVec.ofNat 64 bytes.length)
    (lengthBound : bytes.length ≤ packetCapacity)
    (source : SenderImage place initial before.machine sender)
    (payload : PayloadImage place initial before.machine bytes) :
    ∃ next, PadReady place initial original before sender bytes next := by
  let base := pc initial
  let s67 := before
  have payloadRoom : 56 + bytes.length ≤ eventCapacity := by
    change bytes.length ≤ 1280 at lengthBound
    change 56 + bytes.length ≤ 1336
    omega
  have edge67 : nextPC base 67 s67.registers = sitePC base 68 := by
    change (base + 190#64) + 4#64 = base + 194#64
    rw [BitVec.add_assoc]
    rfl
  have event67 : s67.registers .s3 = (eventStorage initial).base := by
    exact args.event
  have store67 : StoreGranted initial ((operation 67).writeAddress s67.registers) := by
    change StoreGranted initial (some (s67.registers .s3 + 48#64, 8))
    rw [event67]
    exact eventStoreGrant entry (offset := 48) (by simp) (by decide) (by decide)
  obtain ⟨s68, e68⟩ := continueAt entry 67 ready
    (by intro h; cases h) rfl (noLoad initial) store67 True.intro (by intro h; cases h) edge67
  have value67 : s67.registers .s5 = BitVec.ofNat 64 bytes.length := by
    exact count
  have mem68 : s68.machine.mem =
      (writeRAM s67.machine (place.backing (eventAddress initial 48)) 8 (BitVec.ofNat 64 bytes.length)).mem := by
    rw [e68.memory]
    change (writeRAM s67.machine (place.backing (s67.registers .s3 + 48#64)) 8
      (s67.registers .s5)).mem = _
    rw [event67, value67]
    rfl
  have word68 := writeWord entry
    (eventStoreGrant entry (offset := 48) (by simp) (by decide) (by decide)) mem68
  have edge68 : nextPC base 68 s68.registers = sitePC base 69 := by
    change (base + 194#64) + 4#64 = base + 198#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s69, e69⟩ := continueAt entry 68 e68.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge68
  have edge69 : nextPC base 69 s69.registers = sitePC base 70 := by
    change (base + 198#64) + 4#64 = base + 202#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s70, e70⟩ := continueAt entry 69 e69.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge69
  have edge70 : nextPC base 70 s70.registers = sitePC base 71 := by
    change (base + 202#64) + 4#64 = base + 206#64
    rw [BitVec.add_assoc]
    rfl
  have event70 : s70.registers .s3 = (eventStorage initial).base := by
    rw [e70.registers, e69.registers, e68.registers]
    exact args.event
  have store70 : StoreGranted initial ((operation 70).writeAddress s70.registers) := by
    change StoreGranted initial (some (s70.registers .s3 + 0#64, 8))
    rw [event70]
    exact eventStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)
  obtain ⟨s71, e71⟩ := continueAt entry 70 e70.reached
    (by intro h; cases h) rfl (noLoad initial) store70 True.intro (by intro h; cases h) edge70
  have value70 : s70.registers .t0 = roundedSize bytes.length := by
    rw [e70.registers, e69.registers, e68.registers]
    change (s67.registers .s5 + 63#64) &&& (-8#64) = _
    rw [count]
    rfl
  have mem71 : s71.machine.mem =
      (writeRAM s70.machine (place.backing (eventAddress initial 0)) 8 (roundedSize bytes.length)).mem := by
    rw [e71.memory]
    change (writeRAM s70.machine (place.backing (s70.registers .s3 + 0#64)) 8
      (s70.registers .t0)).mem = _
    rw [event70, value70]
    rfl
  have word71 := writeWord entry
    (eventStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) mem71
  have edge71 : nextPC base 71 s71.registers = sitePC base 72 := by
    change (base + 206#64) + 2#64 = base + 208#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s72, e72⟩ := continueAt entry 71 e71.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge71
  have edge72 : nextPC base 72 s72.registers = sitePC base 73 := by
    change (base + 208#64) + 4#64 = base + 212#64
    rw [BitVec.add_assoc]
    rfl
  have event72 : s72.registers .s3 = (eventStorage initial).base := by
    rw [e72.registers, e71.registers, e70.registers, e69.registers, e68.registers]
    exact args.event
  have store72 : StoreGranted initial ((operation 72).writeAddress s72.registers) := by
    change StoreGranted initial (some (s72.registers .s3 + 8#64, 8))
    rw [event72]
    exact eventStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)
  obtain ⟨s73, e73⟩ := continueAt entry 72 e72.reached
    (by intro h; cases h) rfl (noLoad initial) store72 True.intro (by intro h; cases h) edge72
  have value72 : s72.registers .t1 = 1#64 := by
    rw [e72.registers]
    change s71.registers .zero + 1#64 = _
    rw [(Option.some.inj (e71.reached.regs .zero)).symm, BitVec.zero_add]
  have mem73 : s73.machine.mem =
      (writeRAM s72.machine (place.backing (eventAddress initial 8)) 8 (1#64)).mem := by
    rw [e73.memory]
    change (writeRAM s72.machine (place.backing (s72.registers .s3 + 8#64)) 8
      (s72.registers .t1)).mem = _
    rw [event72, value72]
    rfl
  have word73 := writeWord entry
    (eventStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)) mem73
  have edge73 : nextPC base 73 s73.registers = sitePC base 74 := by
    change (base + 212#64) + 4#64 = base + 216#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s74, e74⟩ := continueAt entry 73 e73.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge73
  have edge74 : nextPC base 74 s74.registers = sitePC base 75 := by
    change (base + 216#64) + 2#64 = base + 218#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s75, e75⟩ := continueAt entry 74 e74.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge74
  have edge75 : nextPC base 75 s75.registers = sitePC base 76 := by
    change (base + 218#64) + 4#64 = base + 222#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s76, e76⟩ := continueAt entry 75 e75.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge75
  have midMem : s70.machine.mem = s68.machine.mem := e70.memory.trans e69.memory
  have oneMem : s72.machine.mem = s71.machine.mem := e72.memory
  have endMem : s76.machine.mem = s73.machine.mem := e76.memory.trans (e75.memory.trans e74.memory)
  have saved68 := saved.storeEvent entry (by simp) (by decide) (by decide) mem68
  have saved71 := (saved68.sameMemory midMem).storeEvent entry (by simp) (by decide) (by decide) mem71
  have saved73 := (saved71.sameMemory oneMem).storeEvent entry (by simp) (by decide) (by decide) mem73
  have traceBound : s76.trace.length ≤ before.trace.length + 11 := by
    rw [e76.trace, e75.trace, e74.trace, e73.trace, e72.trace, e71.trace, e70.trace, e69.trace, e68.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    change s67.trace.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ s67.trace.length + 11
    omega
  have header : DatagramHeader place initial s76.machine sender bytes := by
    have count71 := (word68.sameMemory midMem).transfer
      (eventUnchanged entry (left := 48) (wl := 8) (by simp) (by decide) (by decide) (by decide) (by decide) mem71)
    have count73 := (count71.sameMemory oneMem).transfer
      (eventUnchanged entry (left := 48) (wl := 8) (by simp) (by decide) (by decide) (by decide) (by decide) mem73)
    have size73 := (word71.sameMemory oneMem).transfer
      (eventUnchanged entry (left := 0) (wl := 8) (by simp) (by decide) (by decide) (by decide) (by decide) mem73)
    rw [roundedSize_exact lengthBound] at size73
    refine ⟨size73.sameMemory endMem, (word73.sameMemory endMem), count73.sameMemory endMem, ?_, ?_⟩
    · apply source.transfer
      intro j hj
      have first := eventUnchanged entry (left := 16) (wl := 32)
        (by simp) (by decide) (by decide) (by decide) (by decide) mem68 j hj
      have second := eventUnchanged entry (left := 16) (wl := 32)
        (by simp) (by decide) (by decide) (by decide) (by decide) mem71 j hj
      have third := eventUnchanged entry (left := 16) (wl := 32)
        (by simp) (by decide) (by decide) (by decide) (by decide) mem73 j hj
      rw [endMem, third, oneMem, second, midMem, first]
    · apply payload.transfer
      intro j hj
      have first := eventUnchanged entry (left := 56) (wl := bytes.length)
        (by simp) (by decide) payloadRoom (by decide) (Or.inr (by decide)) mem68 j hj
      have second := eventUnchanged entry (left := 56) (wl := bytes.length)
        (by simp) (by decide) payloadRoom (by decide) (Or.inr (by decide)) mem71 j hj
      have third := eventUnchanged entry (left := 56) (wl := bytes.length)
        (by simp) (by decide) payloadRoom (by decide) (Or.inr (by decide)) mem73 j hj
      rw [endMem, third, oneMem, second, midMem, first]
  refine ⟨s76, e76.reached, ?_, saved73.sameMemory endMem, header, ?_, ?_, traceBound, ?_⟩
  · rw [e76.registers, e75.registers, e74.registers, e73.registers, e72.registers, e71.registers, e70.registers,
      e69.registers, e68.registers]
    exact args.stack
  · rw [e76.registers, e75.registers, e74.registers]
    change s73.registers .s3 + 56#64 + s73.registers .s5 = _
    have event : s73.registers .s3 = (eventStorage initial).base := (congrFun e73.registers .s3).trans event72
    have kept : s73.registers .s5 = BitVec.ofNat 64 bytes.length := by
      rw [e73.registers, e72.registers, e71.registers, e70.registers, e69.registers, e68.registers]
      exact count
    rw [event, kept]
    exact eventOffset 56 bytes.length
  · rw [e76.registers]
    change s75.registers .s3 + s75.registers .t0 = _
    have event : s75.registers .s3 = (eventStorage initial).base := by
      rw [e75.registers, e74.registers, e73.registers]
      exact event72
    have len : s75.registers .t0 = roundedSize bytes.length := by
      rw [e75.registers, e74.registers, e73.registers, e72.registers, e71.registers]
      exact value70
    rw [event, len, roundedSize_exact lengthBound]
    rfl
  · rw [e76.effects, e75.effects, e74.effects, e73.effects, e72.effects, e71.effects, e70.effects,
      e69.effects, e68.effects]

end Discv5.ShellReceive.RISCV64.Linux
