import Proofs.X86_64.Observations
import ImportedProofs.Discv5PacketEncode.X86_64HeaderBlock
import ImportedProofs.Discv5PacketEncode.Touch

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

def touches (inst : Cpu × Instr) : List Touch :=
  match inst.2.op with
  | .call (.rel _) => [.data true (inst.1.regs.rsp - 8#64) 8]
  | _ =>
    match Crypto.X86_64.dataAccesses inst.2 inst.1 with
    | some accesses => accesses.map (fun a => .data a.write a.address a.bytes)
    | none => [.unavailable]

def localData (ops : LocalTrace) : List Touch := ops.flatMap touches

theorem localData_append (xs ys : LocalTrace) :
    localData (xs ++ ys) = localData xs ++ localData ys :=
  List.flatMap_append

end Discv5.PacketEncode.X86_64
