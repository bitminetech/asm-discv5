import ImportedProofs.Discv5SendWhoareyouRISCV64.Layout
import Proofs.Discv5CandidateInsertRISCV64Start

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (LinuxMapping mappedBytes)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fromSail {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (state : VirtualState layout m s) {p : Placement} (mapping : ∀ a, p.physical a = layout.backing a)
    (a : Addr) (observed : layout.observed a) :
    (view p m).byteAt a = s.mem.read8 a := by
  change m.mem[(p.physical a).toNat]?.getD 0 = _
  rw [mapping]
  exact state.ram a observed

private theorem virtualWord {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (state : VirtualState layout m s) {p : Placement} (mapping : ∀ a, p.physical a = layout.backing a)
    (a : Addr) (observed : ∀ i < 8, layout.observed (atByte a i)) :
    mappedBytes (view p m) a 8 = s.mem.read64 a := by
  let memory : LinuxMapping := ⟨s.mem.read8, fun _ => False, fun _ => False⟩
  rw [Discv5.CandidateInsert.RISCV64.mappedBytes_congr_at (n := memory) a 8
    (fun i hi => fromSail state mapping _ (observed i hi))]
  simp [mappedBytes, memory, Arm64.Memory.read64, BitVec.add_assoc]

structure PacketReady (s : CPU) (scratchPtr challengePtr : Addr) (challenge : Challenge) : Prop where
  scratch : s.reg 10#5 = scratchPtr
  destination : s.reg 11#5 = challengePtr + 32#64
  udp : challenge.destination.wellFormed
  endpoint : ∀ i : Fin 32, s.mem.read8 (atByte (challengePtr + 32#64) i.val) =
    Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i
  count : s.mem.read64 (scratchPtr + 6776#64 + 16#64) = 63#64
  payload : ∀ i < challenge.wireBytes.size, s.mem.read8 (atByte (scratchPtr + 6776#64 + 24#64) i) =
    challenge.wireBytes[i]!.toBitVec

private theorem wire_header_length (challenge : Challenge) : challenge.maskedHeader.size = 47 := by
  rw [Challenge.maskedHeader, Crypto.Reference.aes128CtrXor_size]
  change challenge.headerBytes.toArray.size = 47
  rw [List.size_toArray, header_size]

theorem packet_payload_of_copies (challenge : Challenge) (s : CPU) (packet : Addr)
    (iv : ∀ i : Fin 16, s.mem.read8 (atByte packet i.val) = challenge.iv[i].toBitVec)
    (masked : ∀ (i : Nat) (hi : i < challenge.maskedHeader.size),
      s.mem.read8 (atByte (packet + 16#64) i) = challenge.maskedHeader[i].toBitVec) :
    ∀ i < challenge.wireBytes.size, s.mem.read8 (atByte packet i) = challenge.wireBytes[i]!.toBitVec := by
  intro i hi
  rw [getElem!_pos challenge.wireBytes i hi]
  have fit : i < (challenge.iv.toList ++ challenge.maskedHeader.data.toList).length := by
    simpa only [Challenge.wireBytes, ByteArray.size, List.size_toArray] using hi
  change s.mem.read8 (atByte packet i) =
    ((challenge.iv.toList ++ challenge.maskedHeader.data.toList).toArray[i]'(by
      rwa [List.size_toArray])).toBitVec
  rw [List.getElem_toArray]
  by_cases head : i < 16
  · rw [List.getElem_append_left (by simpa using head)]
    simpa using iv ⟨i, head⟩
  · have after : i - 16 < challenge.maskedHeader.size := by
      rw [wire_size] at hi
      rw [wire_header_length]
      omega
    have sum : 16 + (i - 16) = i := by omega
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt head)]
    simp only [Vector.length_toList, Array.getElem_toList]
    have output := masked (i - 16) after
    unfold atByte at output ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, sum] at output
    exact output

theorem send_inputs {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {scratchPtr challengePtr : Addr} {challenge : Challenge}
    (state : VirtualState layout m s) {p : Placement}
    (mapping : ∀ a, p.physical a = layout.backing a)
    (ready : PacketReady s scratchPtr challengePtr challenge)
    (endpoint : ∀ i : Fin 32, layout.observed (atByte (challengePtr + 32#64) i.val))
    (count : ∀ i < 8, layout.observed (atByte (scratchPtr + 6776#64 + 16#64) i))
    (payload : ∀ i < challenge.wireBytes.size, layout.observed (atByte (scratchPtr + 6776#64 + 24#64) i)) :
    Discv5.SendPacket.RISCV64.Inputs p m challenge.destination challenge.padding challenge.wireBytes := by
  have a0 := state.regs.gprs 10
  have a1 := state.regs.gprs 11
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id] at a0
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id] at a1
  change m.regs.get? .x10 = some (s.reg 10#5) at a0
  change m.regs.get? .x11 = some (s.reg 11#5) at a1
  rw [ready.scratch] at a0
  rw [ready.destination] at a1
  have endpointBase : Discv5.SendPacket.RISCV64.targetPointer m = challengePtr + 32#64 := by
    simp [Discv5.SendPacket.RISCV64.targetPointer, a1]
  have scratchBase : Discv5.Action.RISCV64.argScratch m = scratchPtr := by
    simp [Discv5.Action.RISCV64.argScratch, a0]
  have header : Discv5.SendPacket.RISCV64.lengthField m = scratchPtr + 6776#64 + 16#64 := by
    simp only [Discv5.SendPacket.RISCV64.lengthField, Discv5.SendPacket.RISCV64.byteList, scratchBase]
  have data : (Discv5.SendPacket.RISCV64.recordLoan p m).base = scratchPtr + 6776#64 + 24#64 := by
    simp only [Discv5.SendPacket.RISCV64.recordLoan, Discv5.SendPacket.RISCV64.byteList, scratchBase]
  refine ⟨ready.udp, ?_, ?_, ?_⟩
  · intro i
    rw [endpointBase]
    exact (fromSail state mapping _ (endpoint i)).trans (ready.endpoint i)
  · rw [Discv5.SendPacket.RISCV64.packetLength, header, virtualWord state mapping _ count, ready.count, wire_size]
    rfl
  · intro i hi
    rw [data]
    exact (fromSail state mapping _ (payload i hi)).trans (ready.payload i hi)

def publication (p : Placement) (before after : RegisterMachine) (challenge : Challenge) : Prop :=
  let cap := Discv5.Action.RISCV64.capacity p before
  let used := Discv5.Action.RISCV64.used p before
  match reference cap used challenge with
  | none => ∀ a, ¬Discv5.SendPacket.RISCV64.privatePhysical p before a →
      after.mem[a.toNat]? = before.mem[a.toNat]?
  | some record => Discv5.SendPacket.RISCV64.Published p before record after ∧
      Discv5.SendPacket.RISCV64.Unwritten p before after

theorem send_matches_reference {binary : Binary} {base : Addr} {layout : TranslatedMemory}
    {s : CPU} {m child : RegisterMachine} {p : Placement} {actual : Nat}
    {scratchPtr challengePtr : Addr} {challenge : Challenge}
    (linked : LinkedCall binary base .sendPacket s layout m child)
    (entry : Discv5.SendPacket.RISCV64.Entry p actual child (Callee.sendPacket.target binary base))
    (mapping : ∀ a, p.physical a = layout.backing a)
    (ready : PacketReady (Callee.sendPacket.enter binary base s) scratchPtr challengePtr challenge)
    (endpoint : ∀ i : Fin 32, layout.observed (atByte (challengePtr + 32#64) i.val))
    (count : ∀ i < 8, layout.observed (atByte (scratchPtr + 6776#64 + 16#64) i))
    (payload : ∀ i < challenge.wireBytes.size, layout.observed (atByte (scratchPtr + 6776#64 + 24#64) i)) :
    ∃ out events, Discv5.SendPacket.RISCV64.Completed (Callee.sendPacket.target binary base) child out events ∧
      events.length ≤ 18000 ∧ out.regs.get? .PC = some (Callee.sendPacket.resume base) ∧
      out.regs.get? .x2 = child.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr out i = Discv5.Bucket.RISCV64.savedGpr child i) ∧
      Discv5.RISCV64.LinuxRAM.RAMFrame p.ordinary child out ∧ publication p child out challenge := by
  have inputs := send_inputs linked.afterView mapping ready endpoint count payload
  obtain ⟨out, events, raw, bound, pc, sp, preserved, frame, _, result⟩ := linked_send linked entry inputs
  refine ⟨out, events, raw, bound, pc, sp, preserved, frame, ?_⟩
  dsimp only [publication]
  rw [reference_agrees]
  exact result

end Discv5.SendWhoareyou.RISCV64
