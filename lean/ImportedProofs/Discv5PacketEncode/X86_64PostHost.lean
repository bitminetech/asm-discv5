import ImportedProofs.Discv5PacketEncode.X86_64AfterSeal
import ImportedProofs.Discv5PacketEncode.X86_64CipherParent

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

variable {t : Cpu}

theorem cipher_direction {held stack dest}
    (effect : CipherReturn held stack dest s t) : t.flags.df = s.flags.df :=
  congrArg (fun z => z.2.2.2.2.2) effect.reserved

end Discv5.PacketEncode.X86_64
