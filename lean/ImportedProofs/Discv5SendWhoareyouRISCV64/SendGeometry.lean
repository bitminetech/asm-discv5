import ImportedProofs.Discv5SendWhoareyouRISCV64.SendImage

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 550000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer argScratch)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.LogDistance.RISCV64 (link)

structure QueuePointers (s : CPU) (child : RegisterMachine) : Prop where
  sp : stackPointer child = s.reg 2#5 - 112#64
  scratchPtr : argScratch child = s.reg 10#5
  dst : targetPointer child = s.reg 11#5 + 32#64

theorem queue_pointers {layout : TranslatedMemory} {child : RegisterMachine} {s current : CPU}
    {challenge : Challenge} (state : VirtualState layout child current)
    (ready : PacketReady current (s.reg 10#5) (s.reg 11#5) challenge)
    (sp : current.reg 2#5 = s.reg 2#5 - 112#64) :
    QueuePointers s child ∧ child.regs.get? .x2 = some (stackPointer child) ∧
      child.regs.get? .x10 = some (argScratch child) ∧
      child.regs.get? .x11 = some (targetPointer child) := by
  have h2 := state.regs.gprs 2
  have h10 := state.regs.gprs 10
  have h11 := state.regs.gprs 11
  change (child.regs.get? .x2).map id = some (current.reg 2#5) at h2
  change (child.regs.get? .x10).map id = some (current.reg 10#5) at h10
  change (child.regs.get? .x11).map id = some (current.reg 11#5) at h11
  simp only [Option.map_id, id_eq, sp, ready.scratch, ready.destination] at h2 h10 h11
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [stackPointer, argScratch, targetPointer, h2, h10, h11, Option.getD_some]

theorem queue_saved {layout : TranslatedMemory} {child : RegisterMachine} {current : CPU}
    (state : VirtualState layout child current) :
    ∀ i < 13, ∃ value, savedGpr child i = some value := by
  intro i hi
  rcases i with _ | i
  · have reg := state.regs.gprs 1
    change (child.regs.get? .x1).map id = some (current.reg 1#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 8
    change (child.regs.get? .x8).map id = some (current.reg 8#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 9
    change (child.regs.get? .x9).map id = some (current.reg 9#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 18
    change (child.regs.get? .x18).map id = some (current.reg 18#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 19
    change (child.regs.get? .x19).map id = some (current.reg 19#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 20
    change (child.regs.get? .x20).map id = some (current.reg 20#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 21
    change (child.regs.get? .x21).map id = some (current.reg 21#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 22
    change (child.regs.get? .x22).map id = some (current.reg 22#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 23
    change (child.regs.get? .x23).map id = some (current.reg 23#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 24
    change (child.regs.get? .x24).map id = some (current.reg 24#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 25
    change (child.regs.get? .x25).map id = some (current.reg 25#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 26
    change (child.regs.get? .x26).map id = some (current.reg 26#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 27
    change (child.regs.get? .x27).map id = some (current.reg 27#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  omega

theorem QueuePointers.stack_inside {s : CPU} {child : RegisterMachine}
    (q : QueuePointers s child) (lower : 1600 ≤ (s.reg 2#5).toNat)
    {a : Addr} (hit : PrivateStack child a) :
    (privateStack s).Contains a ∧ a.toNat < (callerFrame s).base.toNat := by
  have nat (n : Nat) (small : n ≤ 1600) :
      (s.reg 2#5 - BitVec.ofNat 64 n).toNat = (s.reg 2#5).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    have bound := (s.reg 2#5).isLt
    omega
  simp only [PrivateStack, stack, nestedStack, q.sp, BitVec.sub_sub] at hit
  change ((s.reg 2#5 - 224#64).toNat ≤ a.toNat ∧ a.toNat < (s.reg 2#5 - 224#64).toNat + 112) ∨
    ((s.reg 2#5 - 336#64).toNat ≤ a.toNat ∧ a.toNat < (s.reg 2#5 - 336#64).toNat + 112) at hit
  change ((s.reg 2#5 - 1600#64).toNat ≤ a.toNat ∧ a.toNat < (s.reg 2#5 - 1600#64).toNat + 1600) ∧
    a.toNat < (s.reg 2#5 - 112#64).toNat
  rw [nat 224 (by decide), nat 336 (by decide)] at hit
  rw [nat 1600 (by decide), nat 112 (by decide)]
  omega

theorem QueuePointers.read_inside {s : CPU} {child : RegisterMachine} {p : Placement}
    (q : QueuePointers s child) (ctx : (scratch s).Valid) (record : (challengeSlot s).Valid)
    (bytes : packetLength p child = 63) {a : Addr} (hit : ReadOnly p child a) :
    (scratch s).Contains a ∨ (challengeSlot s).Contains a := by
  simp only [ReadOnly, Discv5.Action.RISCV64.scratchLoan, Discv5.Action.RISCV64.scratchField,
    targetRegion, headerLoan, lengthField, recordLoan, byteList, q.scratchPtr, q.dst, bytes,
    BitVec.add_assoc] at hit
  rcases hit with slot | dest | count | payload
  · exact .inl ((slice_within ctx (offset := 16) (bytes := 8)
      (by change _ ≤ 65536; decide) (by decide)).2 a slot)
  · exact .inr ((slice_within record (offset := 32) (bytes := 32)
      (by change _ ≤ 136; decide) (by decide)).2 a dest)
  · exact .inl ((slice_within ctx (offset := 6792) (bytes := 8)
      (by change _ ≤ 65536; decide) (by decide)).2 a count)
  · exact .inl ((slice_within ctx (offset := 6800) (bytes := 63)
      (by change _ ≤ 65536; decide) (by decide)).2 a payload)

end Discv5.SendWhoareyou.RISCV64
