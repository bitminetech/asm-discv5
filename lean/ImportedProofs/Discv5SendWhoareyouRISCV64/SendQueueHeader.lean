import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPublication

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer)
open Crypto.ChaCha20 (atByte)

def queuePointer (s : CPU) : Addr := s.mem.read64 (s.reg 10#5 + 16#64)
def queueUsed (s : CPU) : Nat := (s.mem.read64 (queuePointer s + 16#64)).toNat
def queueRegion (s : CPU) (actual : Nat) : Region := ⟨queuePointer s, actual⟩
def pointerSlot (s : CPU) : Region := slice (scratch s) 16 8

structure QueueHeader (s : CPU) (actual : Nat) : Prop where
  valid : (queueRegion s actual).Valid
  aligned : (queuePointer s).toNat % 8 = 0
  extent : (s.mem.read64 (queuePointer s)).toNat = actual
  room : Action.bufferHeader + queueUsed s ≤ actual
  multiple : queueUsed s % 8 = 0

def QueueFootprint (s : CPU) (actual : Nat) (a : Addr) : Prop :=
  (pointerSlot s).Contains a ∨ (queueRegion s actual).Contains a

structure QueueStateAtCall (s : CPU) (actual : Nat) (p : Placement) (child : RegisterMachine) : Prop where
  pointer : buffer p child = queuePointer s
  extent : capacity p child = actual
  count : used p child = queueUsed s
  unchanged : ∀ a, (queueRegion s actual).Contains a → (view p child).byteAt a = s.mem.read8 a

theorem QueueStateAtCall.region {s : CPU} {actual : Nat} {p : Placement} {child : RegisterMachine}
    (q : QueueStateAtCall s actual p child) : bufferLoan p child = queueRegion s actual := by
  rw [bufferLoan, q.pointer, q.extent]
  rfl

theorem original_word {p : Placement} {child : RegisterMachine} {s : CPU} {a : Addr}
    (bytes : ∀ i < 8, (view p child).byteAt (atByte a i) = s.mem.read8 (atByte a i)) :
    mappedBytes (view p child) a 8 = s.mem.read64 a := by
  let memory : LinuxMapping := ⟨s.mem.read8, fun _ => False, fun _ => False⟩
  rw [Discv5.CandidateInsert.RISCV64.mappedBytes_congr_at (n := memory) a 8 bytes]
  simp [mappedBytes, memory, Arm64.Memory.read64, BitVec.add_assoc]

theorem queue_at_call {s current : CPU} {actual : Nat} {layout : TranslatedMemory}
    {p : Placement} {child : RegisterMachine}
    (header : QueueHeader s actual) (ctx : (scratch s).Valid)
    (state : VirtualState layout child current)
    (arg : current.reg 10#5 = s.reg 10#5)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (seen : ∀ a, QueueFootprint s actual a → layout.observed a)
    (preserved : ∀ a, QueueFootprint s actual a → current.mem.read8 a = s.mem.read8 a) :
    QueueStateAtCall s actual p child := by
  have bytes (a : Addr) (hit : QueueFootprint s actual a) :
      (view p child).byteAt a = s.mem.read8 a := by
    change child.mem[(p.physical a).toNat]?.getD 0 = _
    rw [mapping, state.ram a (seen a hit), preserved a hit]
  have reg := state.regs.gprs 10
  change (child.regs.get? .x10).map id = some (current.reg 10#5) at reg
  simp only [Option.map_id, id_eq, arg] at reg
  have slot := (slice_within ctx (offset := 16) (bytes := 8)
    (by change _ ≤ 65536; decide) (by decide)).1
  have ptr : buffer p child = queuePointer s := by
    unfold buffer Discv5.Action.RISCV64.readWord Discv5.Action.RISCV64.scratchField
      Discv5.Action.RISCV64.argScratch queuePointer
    rw [reg, Option.getD_some]
    exact original_word fun i hi => bytes _ (.inl (region_byte slot hi))
  have field (off : Nat) (range : off + 8 ≤ actual) :
      mappedBytes (view p child) (queuePointer s + BitVec.ofNat 64 off) 8 =
        s.mem.read64 (queuePointer s + BitVec.ofNat 64 off) := by
    have part := slice_within header.valid (offset := off) (bytes := 8) range (by decide)
    exact original_word fun i hi => bytes _ (.inr (part.2 _ (region_byte part.1 hi)))
  have room : 24 + queueUsed s ≤ actual := header.room
  refine ⟨ptr, ?_, ?_, fun a h => bytes a (.inr h)⟩
  · have cap := field 0 (by omega)
    simp at cap
    rw [capacity, Discv5.Action.RISCV64.readWord, ptr, cap, header.extent]
  · unfold used Discv5.Action.RISCV64.readWord Discv5.Action.RISCV64.countField
    rw [ptr, field 16 (by omega)]
    rfl

end Discv5.SendWhoareyou.RISCV64
