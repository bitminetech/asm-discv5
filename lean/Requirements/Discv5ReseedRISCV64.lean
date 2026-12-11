import ImportedProofs.Discv5ReseedRISCV64.Deterministic
import ImportedProofs.Discv5ReseedRISCV64.WholeEffects

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Requirements Equal)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

structure NativeEntry (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : CopyLayout)
    (which : LinkedImage) (base : Addr) (s : CPU) (m : RegisterMachine) : Prop where
  serial : ReseedEntry layout p which base s m
  exterior : ReseedPeerEntry layout ordinary p which base s m
  footprint : ReseedFootprint layout s

def NativeABI (before after : RegisterMachine) : Prop :=
  after.regs.get? .PC = readGpr before 1 ∧ readGpr after 2 = readGpr before 2 ∧
    ∀ slot ∈ saveLocations, slot.1 ≠ 0 → readGpr after slot.1 = readGpr before slot.1

def requirements : Requirements where
  image := archive
  reference := (∀ s, EthLib.Base.packBytes (reseedReference s) =
      EthLib.Cryptography.Hash.Sha256.Spec.hash (reseedBytes s)) ∧
    ∀ layout ordinary p which base s m final,
      NativeEntry layout ordinary p which base s m → ReseedRun which base m final →
      physicalDigest layout (key s) final = (reseedReference s).map UInt8.toBitVec
  abi := ∀ layout ordinary p which base s m final,
    NativeEntry layout ordinary p which base s m → ReseedRun which base m final → NativeABI m final
  memorySafety := (∀ layout ordinary p which base s m final,
      NativeEntry layout ordinary p which base s m → ReseedRun which base m final →
      RAMFrame (physicalReseedWritable layout s) m final) ∧
    ∀ layout ordinary p which base s m (plan : ReseedSchedule layout ordinary),
      NativeEntry layout ordinary p which base s m →
      ∃ final trace, ScheduledReseedRun layout ordinary p which base plan m trace final ∧ RAMFrame ordinary m final
  termination := (∀ layout ordinary p which base s m,
      NativeEntry layout ordinary p which base s m → ∃ final, ReseedRun which base m final) ∧
    ∀ which base m left right, ReseedRun which base m left → ReseedRun which base m right → left = right
  concurrency := ∀ layout ordinary p which base s m (plan : ReseedSchedule layout ordinary),
    NativeEntry layout ordinary p which base s m →
    ∃ final trace, ScheduledReseedRun layout ordinary p which base plan m trace final ∧
      ReseedTraceShape which base s trace ∧ NativeABI m final ∧
      physicalDigest layout (key s) final = (reseedReference s).map UInt8.toBitVec ∧ RAMFrame ordinary m final
  publicTrace := ∀ layout ordinary p which base s t m n
    (a b : ReseedSchedule layout ordinary),
    NativeEntry layout ordinary p which base s m → NativeEntry layout ordinary p which base t n →
    SameReseedPublic s t →
    ∃ left right traces, ScheduledReseedRun layout ordinary p which base a m traces left ∧
      ScheduledReseedRun layout ordinary p which base b n traces right
  disclosure := ∀ layout ordinary p which base s t m n left right,
    NativeEntry layout ordinary p which base s m → NativeEntry layout ordinary p which base t n →
    reseedMessage s = reseedMessage t → ReseedRun which base m left → ReseedRun which base n right →
    physicalDigest layout (key s) left = physicalDigest layout (key t) right
  timing := ∀ (cost : Access → Nat) layout ordinary p which base s t m n
    (a b : ReseedSchedule layout ordinary),
    NativeEntry layout ordinary p which base s m → NativeEntry layout ordinary p which base t n →
    SameReseedPublic s t →
    ∃ left right first second, ScheduledReseedRun layout ordinary p which base a m first left ∧
      ScheduledReseedRun layout ordinary p which base b n second right ∧ traceCost cost first.events = traceCost cost second.events
  effects := (∀ layout ordinary p which base s m final,
      NativeEntry layout ordinary p which base s m → ReseedRun which base m final → SystemRegistersAgree m final) ∧
    ∀ layout ordinary p which base (plan : ReseedSchedule layout ordinary) m trace final,
      ScheduledReseedRun layout ordinary p which base plan m trace final → NativeEffects m final

end Discv5.Reseed.RISCV64
