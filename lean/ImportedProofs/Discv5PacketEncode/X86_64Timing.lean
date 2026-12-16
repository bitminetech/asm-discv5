import ImportedProofs.Discv5PacketEncode.X86_64Observation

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


/-- The scalar timing profile permits integer moves and arithmetic,
    immediate shifts, ordinary loads and stores, and control transfers.
    Addresses and control flow are charged through the public observation. -/
def fixedLatency (i : Instr) : Bool :=
  match i.op with
  | .push .. | .pop .. | .bin .add .. | .bin .sub .. | .bin .xor .. | .bin .cmp ..
  | .call (.rel _) | .jmp (.rel _) | .jcc .. | .mov .. | .lea .. | .ret
  | .shift .shr _ _ (.imm8 _) => true
  | _ => false

theorem code_timing : (instructions base p).all fixedLatency = true := by
  rfl

variable {peer peer' : Peer (packetScope l f text)} {tick tick' : Nat}
    {t u v : Cpu} {i' : Input}

theorem Execution.cost_eq (cost : Observation → Nat) {tr tr' : History}
    (copy : Equal Copy.X86_64.requirements) (store : Equal StoreBE.X86_64.requirements)
    (entry : Entry p calls g auth l f i text s) (entry' : Entry p calls g auth l f i' text u)
    (place : s.rip = u.rip)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution p calls g auth l f i text peer tick s tr t)
    (right : Execution p calls g auth l f i' text peer' tick' u tr' v) :
    cost (tr.observe f (checkTrace l s i)) =
      cost (tr'.observe f (checkTrace l u i')) :=
  congrArg cost (left.observe_eq copy store entry entry' place flag message right)

end Discv5.PacketEncode.X86_64
