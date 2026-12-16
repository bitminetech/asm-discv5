import ImportedProofs.Discv5PacketEncode.X86_64SuccessRun
import ImportedProofs.Discv5PacketEncode.Result

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}

structure Entry (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s : Cpu) : Prop where
  w : Workspace l f i text
  arch : f.isa = .x86_64
  ptr : f.sp = s.regs.rsp
  entry : SaveEntry p calls s
  data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)
  abi : s.regs.rdi = l.head ∧ s.regs.rsi = l.dest ∧ s.regs.rdx = l.key ∧
      s.regs.rcx = l.message.base ∧ s.regs.r8 = l.packet.base
  input : Arguments (byteView s.mem) l i
  host : (l.statusChoice i).status = 0 → HeaderHost s.rip p g l f text (checkedState l s i)
  cipher : (l.statusChoice i).status = 0 → CipherHost p auth l f text (checkedState l s i)
  canon : canonical (continuation s) = true

inductive History where
  | failed (ops : LocalTrace)
  | written (tr : SuccessTrace)

def Execution (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : Cpu) (history : History) (out : Cpu) : Prop :=
  match history with
  | .failed ops => (l.statusChoice i).status ≠ 0 ∧
      ops = rejectionOps s (checkedState l s i) (l.statusChoice i) ∧
      Path s.rip s (checkTrace l s i ++ ops) out
  | .written tr => ∃ a, prepare i = .ok a ∧
      l.statusChoice i = .write (clear i a).size (resultBytes i a).size ∧
      SuccessRun p calls g auth l f i a text peer tick s tr out

def Restored (s out : Cpu) : Prop :=
  out.rip = continuation s ∧ out.regs.rsp = s.regs.rsp + 8#64 ∧ out.ms = none ∧
      Nonvolatile s out ∧
    fixedRegs out = fixedRegs s

def Outcome (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s out : Cpu) : Prop :=
  ∃ status, out.regs.rax = status ∧
    Result l f i text (byteView s.mem) (byteView out.mem) status

end Discv5.PacketEncode.X86_64
