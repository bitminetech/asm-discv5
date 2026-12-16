import ImportedProofs.Discv5PacketEncode.X86_64CipherState
import ImportedProofs.Discv5PacketEncode.X86_64MaskLoader
import ImportedProofs.Discv5PacketEncode.X86_64SealLoader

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

open Crypto.Poly1305.X86_64 (Readable Writable)

/-- Immutable mappings and raw access grants. They apply independently
    of the data in the header, stack, message and output buffers. -/
structure CipherHost (p : Children) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop)
    (origin : Cpu) : Prop where
  maskText : ∀ q, maskImage p.ctr q → text q
  sealText : ∀ q, sealImage p.gcm q → text q
  rights : DataRights l f (Readable auth) (Writable auth)
  maskEntry : canonical p.ctr = true
  sealEntry : canonical p.gcm = true
  maskLoad : ∀ t, CipherState text origin t → MaskLoader p.ctr auth t
  sealLoad : ∀ t, CipherState text origin t → SealLoader p.gcm auth t

variable {origin : Cpu} {auth : Crypto.Baseline.Authority}

theorem CipherHost.initial (_host : CipherHost p auth l f text origin) :
    CipherState text origin origin :=
  .start origin

end Discv5.PacketEncode.X86_64
