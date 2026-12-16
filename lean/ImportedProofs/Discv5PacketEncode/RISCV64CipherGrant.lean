import ImportedProofs.Discv5PacketEncode.LinuxSeal.MaskRun

namespace Discv5.PacketEncode.RISCV64

open Crypto.RISCV64 (Addr Access)
open Discv5.PacketSeal.RISCV64 (MaskTrace SealTrace)
open Discv5.Reseed.RISCV64 (nativeObservation)
open EthLibPacket.Networking.Discv5

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {i j : Input} {a b : Authdata}
    {base link : Addr} {left right : List (List Access)}

/-- Public native observations include both fetch granules of an unaligned
    four-byte instruction. -/
def cipherObservations (groups : List (List Access)) : List (List Access) :=
  groups.map (fun group => group.flatMap nativeObservation)

theorem mask_observations (one : MaskTrace base link l f i a left)
    (two : MaskTrace base link l f j b right)
    (header : (clear i a).size = (clear j b).size)
    (x : Buffers l i a) (y : Buffers l j b) :
    cipherObservations left = cipherObservations right := by
  rw [x.clearLen,y.clearLen] at header
  rw [one.public_events two (Nat.add_left_cancel header)]

theorem seal_observations (one : SealTrace base link l f i a left)
    (two : SealTrace base link l f j b right)
    (header : (clear i a).size = (clear j b).size)
    (payload : i.message.size = j.message.size) :
    cipherObservations left = cipherObservations right := by
  rw [one.public_events two payload header]

end Discv5.PacketEncode.RISCV64
