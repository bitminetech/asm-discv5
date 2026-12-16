import ImportedProofs.Discv5PacketEncode.RISCV64Bridge

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

open EthLibPacket.Networking.Discv5

open Crypto.HMACSHA256 (EncodedByteList)

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)

/-- The primary linked view. Both relaxed images and their common
    relocatable source are checked by the image binder. -/
def runnerImage : List UInt8 := (image .runner).map UInt8.ofBitVec
def nodeImage : List UInt8 := (image .node).map UInt8.ofBitVec

def protocolImage : Nat × List UInt8 :=
  (protocolOffset,protocolBytes.map UInt8.ofBitVec)

/-- The layout, linked placement, frame, flag, and message length are
    public. Caller memory and peer actions are otherwise independent. -/
def PairedRuns (post : Observation → Observation → Prop) : Prop :=
  ∀ (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i i' : Input) (text : Address → Prop)
    (peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick tick' : Nat) (s u : Machine),
    Entry linked p base l f i text s → Entry linked p base l f i' text u →
    link s = link u → i.flag = i'.flag → i.message.size = i'.message.size →
    ∀ tr tr' t v, Execution linked p base l f i text peer tick s tr t →
      Execution linked p base l f i' text peer' tick' u tr' v →
      post (tr.observe (checkTrace linked p base l s i)) (tr'.observe (checkTrace linked p base l u i'))

def requirements : Requirements where
  image := runnerImage
  reference := ∀ (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) (s : Machine),
    Entry linked p base l f i text s → ∀ tr t,
    Execution linked p base l f i text peer tick s tr t →
      Outcome p l f i text s t
  abi := ∀ (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) (s : Machine),
    Entry linked p base l f i text s → ∀ tr t,
    Execution linked p base l f i text peer tick s tr t →
      Restored s t
  memorySafety := Copy.RISCV64.requirements.memorySafety ∧ StoreBE.RISCV64.requirements.memorySafety ∧
    (∀ (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) (s : Machine),
    Entry linked p base l f i text s → ∀ tr t,
    Execution linked p base l f i text peer tick s tr t →
      Touch.Covered l f text (tr.operands (checkTrace linked p base l s i)) ∧ tr.Loans l f text)
  termination := ∀ (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) (s : Machine),
    Entry linked p base l f i text s →
      (∃ tr t, Execution linked p base l f i text peer tick s tr t) ∧
      f.depth + f.linkSize = 4064 ∧
      ∀ tr t, Execution linked p base l f i text peer tick s tr t →
        tr.steps (checkTrace linked p base l s i).length ≤ instructionBound i
  concurrency := Copy.RISCV64.requirements.concurrency ∧ StoreBE.RISCV64.requirements.concurrency ∧
    (∀ (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) (s : Machine),
    Entry linked p base l f i text s → ∀ tr t,
    Execution linked p base l f i text peer tick s tr t →
      tr.RaceFree l f text (checkTrace linked p base l s i))
  publicTrace := MaskSetup ∧ SealSetup ∧ PairedRuns Eq
  disclosure := ∀ (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i i' : Input) (text : Address → Prop)
    (peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick tick' : Nat) (s u : Machine),
    Entry linked p base l f i text s → Entry linked p base l f i' text u →
    link s = link u → i.flag = i'.flag → i.message.size = i'.message.size →
    ∀ tr tr' t v, Execution linked p base l f i text peer tick s tr t →
      Execution linked p base l f i' text peer' tick' u tr' v →
      t.regs.get? .x10 = v.regs.get? .x10 ∧ l.statusChoice i = l.statusChoice i'
  timing := (∀ linked, (sites linked).all fixedLatency = true) ∧
    Copy.RISCV64.requirements.timing ∧ StoreBE.RISCV64.requirements.timing ∧
    (∀ cost : Observation → Nat, PairedRuns (fun a b => cost a = cost b))
  effects := ∀ (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) (s : Machine),
    Entry linked p base l f i text s → ∀ tr t,
    Execution linked p base l f i text peer tick s tr t →
      (∀ q, (packetScope l f text).shared q → (ramView p t).read8 q = (ramView p s).read8 q) ∧
      SameBytes (ramView p s) (ramView p t) l.inputArea ∧
      ((l.statusChoice i).status ≠ 0 →
        SameBytes (ramView p s) (ramView p t) l.header ∧ SameBytes (ramView p s) (ramView p t) l.packet)

end Discv5.PacketEncode.RISCV64
