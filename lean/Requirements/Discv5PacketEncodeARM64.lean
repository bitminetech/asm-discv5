import ImportedProofs.Discv5PacketEncode.ARM64Bridge

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

open EthLibPacket.Networking.Discv5

open Crypto.HMACSHA256 (EncodedByteList)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)

def objectCalls : CallWords :=
  ⟨0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000,0x94000000⟩

def protocolImage : Nat × List UInt8 :=
  (protocolOffset.toNat,protocolBytes.map UInt8.ofBitVec)

/-- The layout, linked placement, frame, flag, and message length are
    public. Caller memory and peer actions are otherwise independent. -/
def PairedRuns (post : Observation → Observation → Prop) : Prop :=
  ∀ (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i i' : Input) (text : Address → Prop)
    (peer peer' : Peer (packetScope l f text)) (tick tick' : Nat) (s u : State),
    Entry p calls l f i text s → Entry p calls l f i' text u →
    s.pc = u.pc → i.flag = i'.flag → i.message.size = i'.message.size →
    ∀ tr tr' t v, Execution p calls l f i text peer tick s tr t →
      Execution p calls l f i' text peer' tick' u tr' v →
      post (tr.observe (checkTrace p l s i)) (tr'.observe (checkTrace p l u i'))

def requirements : Requirements where
  image := arm64Image (words objectCalls)
  reference := ∀ (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : State),
    Entry p calls l f i text s → ∀ tr t,
    Execution p calls l f i text peer tick s tr t →
      Outcome l f i text s t
  abi := ∀ (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : State),
    Entry p calls l f i text s → ∀ tr t,
    Execution p calls l f i text peer tick s tr t →
      Restored s t
  memorySafety := Copy.ARM64.requirements.memorySafety ∧ StoreBE.ARM64.requirements.memorySafety ∧
    MaskContract ∧ SealContract ∧
    (∀ (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : State),
    Entry p calls l f i text s → ∀ tr t,
    Execution p calls l f i text peer tick s tr t →
      Touch.Covered l f text (tr.operands (checkTrace p l s i)) ∧ tr.Loans l f text)
  termination := ∀ (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : State),
    Entry p calls l f i text s →
      (∃ tr t, Execution p calls l f i text peer tick s tr t) ∧
      f.depth + f.linkSize = 3984 ∧
      ∀ tr t, Execution p calls l f i text peer tick s tr t →
        tr.steps (checkTrace p l s i).length ≤ instructionBound i
  concurrency := Copy.ARM64.requirements.concurrency ∧ StoreBE.ARM64.requirements.concurrency ∧
    (∀ (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : State),
    Entry p calls l f i text s → ∀ tr t,
    Execution p calls l f i text peer tick s tr t →
      tr.RaceFree l f text (checkTrace p l s i))
  publicTrace := MaskSetup ∧ SealSetup ∧ PairedRuns Eq
  disclosure := ∀ (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i i' : Input) (text : Address → Prop)
    (peer peer' : Peer (packetScope l f text)) (tick tick' : Nat) (s u : State),
    Entry p calls l f i text s → Entry p calls l f i' text u →
    s.pc = u.pc → i.flag = i'.flag → i.message.size = i'.message.size →
    ∀ tr tr' t v, Execution p calls l f i text peer tick s tr t →
      Execution p calls l f i' text peer' tick' u tr' v →
      t.readReg64 .x0 = v.readReg64 .x0 ∧ l.statusChoice i = l.statusChoice i'
  timing := (∀ base p, (instructions base p).all fixedLatency = true) ∧
    Copy.ARM64.requirements.timing ∧ StoreBE.ARM64.requirements.timing ∧
    MaskTiming ∧ SealTiming ∧
    (∀ cost : Observation → Nat, PairedRuns (fun a b => cost a = cost b))
  effects := ∀ (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : State),
    Entry p calls l f i text s → ∀ tr t,
    Execution p calls l f i text peer tick s tr t →
      (∀ q, (packetScope l f text).shared q → t.mem.read8 q = s.mem.read8 q) ∧
      SameBytes s.mem t.mem l.inputArea ∧
      ((l.statusChoice i).status ≠ 0 →
        SameBytes s.mem t.mem l.header ∧ SameBytes s.mem t.mem l.packet)

end Discv5.PacketEncode.ARM64
