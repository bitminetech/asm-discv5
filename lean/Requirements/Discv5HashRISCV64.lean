import ImportedProofs.Discv5HashRISCV64.Native
import Proofs.Baseline
import Proofs.Reference

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Discv5.Baseline (Requirements Equal)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite physicalDigest NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 4500000
set_option maxRecDepth 1000000

def archive : List UInt8 :=
  [0x21,0x71,0x06,0xe0,0x22,0xe4,0x26,0xe8,0x4a,0xec,0x4e,0xf0,0x52,0xf4,0x56,0xf8,
   0x5a,0xfc,0xde,0xe0,0xe2,0xe4,0xe6,0xe8,0xea,0xec,0xee,0xf0,0xb2,0x84,0x36,0x89,
   0x93,0x02,0x80,0x14,0x96,0xf8,0xe1,0x42,0x96,0xfc,0x2e,0xe1,0x2e,0x86,0xaa,0x85,
   0x28,0x01,0x97,0x00,0x00,0x00,0xe7,0x80,0x00,0x00,0x88,0x18,0xa6,0x85,0x63,0x10,
   0x09,0x00,0x97,0x00,0x00,0x00,0xe7,0x80,0x00,0x00,0x01,0xa0,0x97,0x00,0x00,0x00,
   0xe7,0x80,0x00,0x00,0x82,0x60,0x22,0x64,0xc2,0x64,0x62,0x69,0x82,0x79,0x22,0x7a,
   0xc2,0x7a,0x62,0x7b,0x86,0x6b,0x26,0x6c,0xc6,0x6c,0x66,0x6d,0x86,0x7d,0x39,0x61,
   0x82,0x80]

def SerialRun (layout : TranslatedMemory) (linked : LinkedImage) (s : CPU)
    (m : RegisterMachine) (events : List Access) (final : RegisterMachine) : Prop :=
  HashNativeRun layout layout.owned linked s (noPeers layout layout.owned linked s) m events final

def NativeDigest (layout : TranslatedMemory) (s : CPU) (final : RegisterMachine) : Prop :=
  physicalDigest layout (s.reg 12) final = (hashReference s).2.map UInt8.toBitVec

theorem serial_hash {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage} {s : CPU}
    {m final : RegisterMachine} {events : List Access}
    (entry : NativeEntry layout layout.owned p linked s m)
    (ran : SerialRun layout linked s m events final) :
    NativeABI m final (hashReference s).1 ∧ NativeDigest layout s final ∧
      RAMFrame (physicalWritable layout s) m final ∧ SystemRegistersAgree m final := by
  obtain ⟨expected,trace,checked,abi,digest,sys,frame⟩ :=
    native_hash entry (noPeers layout layout.owned linked s)
  have same := HashNativeRun.deterministic ran checked
  cases same
  exact ⟨abi,digest,fun p outside => frame p (fun owned => outside (entry.owned p owned)),sys⟩

def requirements : Requirements where
  image := archive
  reference := (∀ s (length : (hashMessage s).bytes.size < 2 ^ 61),
    Crypto.Reference.MatchesFIPS (hashMessage s) (Crypto.Reference.sha256 (hashMessage s)).2 length) ∧
    ∀ layout p linked s m final events, NativeEntry layout layout.owned p linked s m →
    SerialRun layout linked s m events final → NativeDigest layout s final
  abi := ∀ layout p linked s m final events, NativeEntry layout layout.owned p linked s m →
    SerialRun layout linked s m events final → NativeABI m final (hashReference s).1
  memorySafety := (∀ layout p linked s m final events, NativeEntry layout layout.owned p linked s m →
    SerialRun layout linked s m events final → RAMFrame (physicalWritable layout s) m final) ∧
    ∀ layout ordinary p linked s m (schedule : HashSchedule layout ordinary linked s),
      NativeEntry layout ordinary p linked s m →
      ∃ final events, HashNativeRun layout ordinary linked s schedule m events final ∧ RAMFrame ordinary m final
  termination := (∀ layout p linked s m, NativeEntry layout layout.owned p linked s m →
    ∃ final events, SerialRun layout linked s m events final) ∧
    ∀ layout linked s m left right a b, SerialRun layout linked s m a left →
      SerialRun layout linked s m b right → left = right ∧ a = b
  concurrency := ∀ layout ordinary p linked s m (schedule : HashSchedule layout ordinary linked s),
    NativeEntry layout ordinary p linked s m →
    ∃ final events, HashNativeRun layout ordinary linked s schedule m events final ∧
      NativeABI m final (hashReference s).1 ∧ NativeDigest layout s final ∧ RAMFrame ordinary m final
  publicTrace := ∀ layout ordinary linked s t m n (a : HashSchedule layout ordinary linked s)
    (b : HashSchedule layout ordinary linked t) left right first second,
    SameHashPublic s t →
    HashNativeRun layout ordinary linked s a m first left →
    HashNativeRun layout ordinary linked t b n second right → first = second
  disclosure := ∀ layout p linked s t m n left right first second,
    NativeEntry layout layout.owned p linked s m → NativeEntry layout layout.owned p linked t n →
    hashMessage s = hashMessage t → (s.reg 13 = 0 ↔ t.reg 13 = 0) →
    SerialRun layout linked s m first left → SerialRun layout linked t n second right →
    physicalDigest layout (s.reg 12) left = physicalDigest layout (t.reg 12) right
  timing := ∀ (cost : Access → Nat) layout ordinary linked s t m n (a : HashSchedule layout ordinary linked s)
    (b : HashSchedule layout ordinary linked t) left right first second,
    SameHashPublic s t →
    HashNativeRun layout ordinary linked s a m first left →
    HashNativeRun layout ordinary linked t b n second right →
    (first.map cost).sum = (second.map cost).sum
  effects := (∀ layout p linked s m final events, NativeEntry layout layout.owned p linked s m →
    SerialRun layout linked s m events final → SystemRegistersAgree m final) ∧
    ∀ layout ordinary linked s m final (schedule : HashSchedule layout ordinary linked s) events,
    HashNativeRun layout ordinary linked s schedule m events final → NativeEffects m final

end Discv5.Hash.RISCV64
