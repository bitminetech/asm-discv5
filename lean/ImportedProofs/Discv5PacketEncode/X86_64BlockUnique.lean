import Proofs.Discv5CopyX86_64
import Proofs.Discv5StoreBEX86_64Contract
import ImportedProofs.Discv5PacketEncode.X86_64PathUnique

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


theorem BlockReplay.unique {t u : Cpu} {e d : BlockTrace}
    (one : BlockReplay base p g s e t)
    (two : BlockReplay base p g s d u)
    (size : e.localOps.length = d.localOps.length)
    (site : e.childKey = d.childKey) : t = u := by
  cases one with
  | straight path =>
    cases two with
    | straight path' => exact (path.same_length path' size).1
    | _ => cases site
  | copy path left =>
    cases two with
    | copy path' right =>
      cases (path.same_length path' size).1
      exact (Copy.X86_64.Retires.unique left.run.1 right.run.1 left.run.2 right.run.2).1
    | _ => cases site
  | sequence path left =>
    cases two with
    | sequence path' right =>
      cases (path.same_length path' size).1
      exact (StoreBE.X86_64.retires_first_unique left.run.retires right.run.retires
      left.run.returns right.run.returns left.run.first right.run.first).1
    | _ => cases site

end Discv5.PacketEncode.X86_64
