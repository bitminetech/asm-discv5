import ImportedProofs.Discv5PacketEncode.X86_64Bridge

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

open Crypto.X86_64 (byteView)

open EthLibPacket.Networking.Discv5

open Crypto.HMACSHA256 (EncodedByteList)

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

def objectCalls : CallWords :=
  ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def protocolImage : Nat × List UInt8 :=
  (protocolOffset,protocolBytes.map UInt8.ofBitVec)

/-- The layout, linked placement, frame, flag, and message length are
    public. Caller memory and peer actions are otherwise independent. -/
def PairedRuns (post : Observation → Observation → Prop) : Prop :=
  ∀ (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i i' : Input) (text : Address → Prop)
    (peer peer' : Peer (packetScope l f text)) (tick tick' : Nat) (s u : Cpu),
    Entry p calls g auth l f i text s → Entry p calls g auth l f i' text u →
    s.rip = u.rip → i.flag = i'.flag → i.message.size = i'.message.size →
    ∀ tr tr' t v, Execution p calls g auth l f i text peer tick s tr t →
      Execution p calls g auth l f i' text peer' tick' u tr' v →
      post (tr.observe f (checkTrace l s i)) (tr'.observe f (checkTrace l u i'))

def requirements : Requirements where
  image := image objectCalls
  reference := ∀ (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : Cpu),
    Entry p calls g auth l f i text s → ∀ tr t,
    Execution p calls g auth l f i text peer tick s tr t →
      Outcome l f i text s t
  abi := ∀ (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : Cpu),
    Entry p calls g auth l f i text s → ∀ tr t,
    Execution p calls g auth l f i text peer tick s tr t →
      Restored s t
  memorySafety := Copy.X86_64.requirements.memorySafety ∧ StoreBE.X86_64.requirements.memorySafety ∧
    MaskContract ∧ SealContract ∧
    (∀ (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : Cpu),
    Entry p calls g auth l f i text s → ∀ tr t,
    Execution p calls g auth l f i text peer tick s tr t →
      Touch.Covered l f text (tr.operands f (checkTrace l s i)) ∧ tr.Loans l f text)
  termination := ∀ (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : Cpu),
    Entry p calls g auth l f i text s →
      (∃ tr t, Execution p calls g auth l f i text peer tick s tr t) ∧
      f.depth + f.linkSize = 3976 ∧
      ∀ tr t, Execution p calls g auth l f i text peer tick s tr t →
        tr.steps (checkTrace l s i).length ≤ instructionBound i
  concurrency := Copy.X86_64.requirements.concurrency ∧ StoreBE.X86_64.requirements.concurrency ∧
    (∀ (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : Cpu),
    Entry p calls g auth l f i text s → ∀ tr t,
    Execution p calls g auth l f i text peer tick s tr t →
      tr.RaceFree l f text (checkTrace l s i))
  publicTrace := MaskSetup ∧ SealSetup ∧ PairedRuns Eq
  disclosure := ∀ (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i i' : Input) (text : Address → Prop)
    (peer peer' : Peer (packetScope l f text)) (tick tick' : Nat) (s u : Cpu),
    Entry p calls g auth l f i text s → Entry p calls g auth l f i' text u →
    s.rip = u.rip → i.flag = i'.flag → i.message.size = i'.message.size →
    ∀ tr tr' t v, Execution p calls g auth l f i text peer tick s tr t →
      Execution p calls g auth l f i' text peer' tick' u tr' v →
      t.regs.rax = v.regs.rax ∧ l.statusChoice i = l.statusChoice i'
  timing := (∀ base p, (instructions base p).all fixedLatency = true) ∧
    Copy.X86_64.requirements.timing ∧ StoreBE.X86_64.requirements.timing ∧
    MaskTiming ∧ SealTiming ∧
    (∀ cost : Observation → Nat, PairedRuns (fun a b => cost a = cost b))
  effects := ∀ (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat) (s : Cpu),
    Entry p calls g auth l f i text s → ∀ tr t,
    Execution p calls g auth l f i text peer tick s tr t →
      (∀ q, (packetScope l f text).shared q → (byteView t.mem).read8 q = (byteView s.mem).read8 q) ∧
      SameBytes (byteView s.mem) (byteView t.mem) l.inputArea ∧
      ((l.statusChoice i).status ≠ 0 →
        SameBytes (byteView s.mem) (byteView t.mem) l.header ∧ SameBytes (byteView s.mem) (byteView t.mem) l.packet)

end Discv5.PacketEncode.X86_64
