import ImportedProofs.Discv5PacketEncode.ARM64SuccessRun
import ImportedProofs.Discv5PacketEncode.Result

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)

structure Entry (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s : State) : Prop where
  w : Workspace l f i text
  arch : f.isa = .arm64
  ptr : f.sp = s.sp
  entry : SaveEntry p calls s
  data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)
  abi : s.readReg64 .x0 = l.head ∧ s.readReg64 .x1 = l.dest ∧ s.readReg64 .x2 = l.key ∧
      s.readReg64 .x3 = l.message.base ∧ s.readReg64 .x4 = l.packet.base
  input : Arguments s.mem l i
  host : (l.statusChoice i).status = 0 → HeaderHost s.pc p l f text (checkedState l s i)
  cipher : (l.statusChoice i).status = 0 → CipherHost p l f text (checkedState l s i)
  read : ∀ k < 12, s.mem.canRead (slot (privateSP s) k) 8 = true

inductive History where
  | failed (ops : LocalTrace)
  | written (tr : SuccessTrace)

def Execution (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : State) (history : History) (out : State) : Prop :=
  match history with
  | .failed ops => (l.statusChoice i).status ≠ 0 ∧
      ops = finishTrace s (checkedState l s i) p ∧
      Path s.pc calls s (checkTrace p l s i ++ ops) out
  | .written tr => ∃ a, prepare i = .ok a ∧
      l.statusChoice i = .write (clear i a).size (resultBytes i a).size ∧
      SuccessRun p calls l f i a text peer tick s tr out

def Restored (s out : State) : Prop :=
  out.pc = continuation s ∧ out.sp = s.sp ∧ out.status = .Running ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
        out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
    fixedRegs out = fixedRegs s

def Outcome (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s out : State) : Prop :=
  ∃ status, out.readReg64 .x0 = status ∧
    Result l f i text s.mem out.mem status

end Discv5.PacketEncode.ARM64
