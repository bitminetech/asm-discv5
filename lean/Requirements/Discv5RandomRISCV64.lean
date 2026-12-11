import ImportedProofs.Discv5RandomRISCV64.Footprint
import Requirements.Discv5ReseedRISCV64

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite NativeEffects NativeABI traceCost)

def initialKey (s : CPU) : Reference.Key :=
  fun j => s.mem.read8 (s.reg 10 + BitVec.ofNat 64 (112 + j.val))

def initialCounter (s : CPU) : Addr := s.mem.read64 (s.reg 10 + 144#64)

def nativeByte (layout : TranslatedMemory) (m : RegisterMachine) (a : Addr) : BitVec 8 :=
  (m.mem[(layout.backing a).toNat]?).getD 0

def callerBacking (layout : TranslatedMemory) (linked : LinkedImage) (s : CPU) (a : Addr) : Prop :=
  ∃ v, ((wholeFrame (entered linked s)).Contains v ∨ (counterRegion (entered linked s)).Contains v ∨
    (outputRegion (entered linked s)).Contains v) ∧ layout.backing v = a

def scheduledBacking {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkedImage) (s : CPU) (history : List (Option (PeerWrite layout ordinary))) (a : Addr) : Prop :=
  callerBacking layout linked s a ∨ ∃ peer, some peer ∈ history ∧ peer.physical = a

structure Boundary (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) (m : RegisterMachine) : Prop where
  entry : EntryGrant layout ordinary p linked s m
  counter : ∀ i : Fin 8, layout.observed (s.reg 10 + 144#64 + BitVec.ofNat 64 i.val)
  output : ∀ i < (s.reg 12).toNat, layout.observed (s.reg 11 + BitVec.ofNat 64 i)
  footprint : ∀ a, layout.owned a → callerBacking layout linked s a

structure NativeResult (layout : TranslatedMemory) (s : CPU) (out : RegisterMachine) : Prop where
  counter : ∀ i : Fin 8, nativeByte layout out (s.reg 10 + 144#64 + BitVec.ofNat 64 i.val) =
    (Reference.finalCounter (initialCounter s) (s.reg 12).toNat).extractLsb' (8 * i.val) 8
  output : ∀ i < (s.reg 12).toNat, nativeByte layout out (s.reg 11 + BitVec.ofNat 64 i) =
    (Reference.outputByte (initialKey s) (initialCounter s) i).toBitVec

structure ExactRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) (m : RegisterMachine) (history : List (Option (PeerWrite layout ordinary)))
    (events : List Access) (final : RegisterMachine) : Prop where
  native : WrapperRun layout ordinary p linked s m history events final
  out : ∃ out, WrapperEffect linked s out ∧ VirtualState layout final out

def requirements : Discv5.Baseline.Requirements where
  image := archive
  reference := ∀ layout ordinary p linked s m history events final,
    Boundary layout ordinary p linked s m → ExactRun layout ordinary p linked s m history events final →
    NativeResult layout s final
  abi := ∀ layout ordinary p linked s m history events final,
    Boundary layout ordinary p linked s m → ExactRun layout ordinary p linked s m history events final →
    NativeABI m final
  memorySafety := ∀ layout ordinary p linked s m history events final,
    Boundary layout ordinary p linked s m → ExactRun layout ordinary p linked s m history events final →
    RAMFrame (scheduledBacking linked s history) m final ∧
    ∀ a, layout.observed a →
      ¬ (wholeFrame (entered linked s)).Contains a → ¬ (counterRegion (entered linked s)).Contains a →
      ¬ (outputRegion (entered linked s)).Contains a → nativeByte layout final a = nativeByte layout m a
  termination := ∀ layout ordinary p linked s m,
    Boundary layout ordinary p linked s m →
    ∃ final events, ExactRun layout ordinary p linked s m (List.replicate (ticks linked s) none) events final
  concurrency := ∀ layout ordinary p linked s m (history : List (Option (PeerWrite layout ordinary))),
    Boundary layout ordinary p linked s m → history.length = ticks linked s →
    ∃ final events, ExactRun layout ordinary p linked s m history events final ∧
      NativeResult layout s final ∧ NativeABI m final ∧ RAMFrame ordinary m final
  publicTrace := ∀ layout₁ ordinary₁ p₁ layout₂ ordinary₂ p₂ linked s t m n history₁ history₂ a b l r,
    SamePublic s t → WrapperRun layout₁ ordinary₁ p₁ linked s m history₁ a l →
    WrapperRun layout₂ ordinary₂ p₂ linked t n history₂ b r → a = b
  disclosure := ∀ layout₁ ordinary₁ p₁ layout₂ ordinary₂ p₂ linked s t m n history₁ history₂ a b l r,
    Boundary layout₁ ordinary₁ p₁ linked s m → Boundary layout₂ ordinary₂ p₂ linked t n →
    ExactRun layout₁ ordinary₁ p₁ linked s m history₁ a l → ExactRun layout₂ ordinary₂ p₂ linked t n history₂ b r →
    initialKey s = initialKey t → initialCounter s = initialCounter t → s.reg 12 = t.reg 12 →
      (∀ i : Fin 8, nativeByte layout₁ l (s.reg 10 + 144#64 + BitVec.ofNat 64 i.val) =
        nativeByte layout₂ r (t.reg 10 + 144#64 + BitVec.ofNat 64 i.val)) ∧
      ∀ i < (s.reg 12).toNat, nativeByte layout₁ l (s.reg 11 + BitVec.ofNat 64 i) =
        nativeByte layout₂ r (t.reg 11 + BitVec.ofNat 64 i)
  timing := ∀ (cost : Access → Nat) layout₁ ordinary₁ p₁ layout₂ ordinary₂ p₂ linked s t m n history₁ history₂ a b l r,
    SamePublic s t → WrapperRun layout₁ ordinary₁ p₁ linked s m history₁ a l →
    WrapperRun layout₂ ordinary₂ p₂ linked t n history₂ b r → traceCost cost a = traceCost cost b
  effects := ∀ layout ordinary p linked s m (history : List (Option (PeerWrite layout ordinary))),
    Boundary layout ordinary p linked s m → history.length = ticks linked s →
    ∃ final events, ExactRun layout ordinary p linked s m history events final ∧
      SystemRegistersAgree m final ∧ NativeEffects m final

end Discv5.Random.RISCV64
