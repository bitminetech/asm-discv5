import ImportedProofs.Discv5PacketEncode.RISCV64CheckFetch

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


variable {t u v : Machine} {i' : Input}

private theorem same_exit {choice : Choice}
    : fetches (rejectionOps linked base s t choice) =
      fetches (rejectionOps linked base u v choice) := by
  unfold rejectionOps
  split <;> simp only [fetches,exitTrace,restoreTrace,releaseTrace,List.map_append,List.map_map,
    Function.comp_def,List.map_cons,List.map_nil]

theorem rejection_fetches
    (choice : l.statusChoice i = l.statusChoice i') :
    fetches (rejectionOps linked base s (checkedState linked p base l s i) (l.statusChoice i)) =
      fetches (rejectionOps linked base u (checkedState linked p base l u i') (l.statusChoice i')) := by
  rw [choice]
  exact same_exit

end Discv5.PacketEncode.RISCV64
