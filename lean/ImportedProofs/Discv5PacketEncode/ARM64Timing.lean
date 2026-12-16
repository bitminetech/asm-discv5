import ImportedProofs.Discv5PacketEncode.ARM64Observation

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


/-- The scalar timing profile permits integer moves and arithmetic,
    immediate shifts, ordinary loads and stores, and control transfers.
    Addresses and control flow are charged through the public observation. -/
def fixedLatency : Instr → Bool
  | .addSubImm .. | .addSubShift .. | .adr .. | .b .. | .bCond .. | .bitfield ..
  | .bl .. | .ldp .. | .ldr .. | .logicalShift .. | .moveWide .. | .ret ..
  | .stp .. | .str .. => true
  | _ => false

theorem code_timing : (instructions base p).all fixedLatency = true := by
  rfl

variable {peer peer' : Peer (packetScope l f text)} {tick tick' : Nat}
    {t u v : State} {i' : Input}

theorem Execution.cost_eq (cost : Observation → Nat) {tr tr' : History}
    (copy : Equal Copy.ARM64.requirements) (store : Equal StoreBE.ARM64.requirements)
    (entry : Entry p calls l f i text s) (entry' : Entry p calls l f i' text u)
    (place : s.pc = u.pc)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution p calls l f i text peer tick s tr t)
    (right : Execution p calls l f i' text peer' tick' u tr' v) :
    cost (tr.observe (checkTrace p l s i)) =
      cost (tr'.observe (checkTrace p l u i')) :=
  congrArg cost (left.observe_eq copy store entry entry' place flag message right)

end Discv5.PacketEncode.ARM64
