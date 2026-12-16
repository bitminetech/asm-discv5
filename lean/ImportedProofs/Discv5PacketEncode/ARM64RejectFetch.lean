import ImportedProofs.Discv5PacketEncode.ARM64CheckFetch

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


variable {t u v : State} {i' : Input}

private theorem same_exit
    (place : s.pc = u.pc)
    (start : t.pc = v.pc)
    : fetches (finishTrace s t p) =
      fetches (finishTrace u v p) := by
  cases s; cases u; dsimp only at place; cases place
  cases t; cases v; dsimp only at start; cases start
  rfl

theorem rejection_fetches
    (entry : Entry p calls l f i text s) (entry' : Entry p calls l f i' text u)
    (place : s.pc = u.pc)
    (choice : l.statusChoice i = l.statusChoice i') :
    fetches (finishTrace s (checkedState l s i) p) =
      fetches (finishTrace u (checkedState l u i') p) := by
  have first := (entry_contract entry.w.valid entry.entry entry.data).2.1.pc
  have second := (entry_contract entry'.w.valid entry'.entry entry'.data).2.1.pc
  rw [place,choice] at first
  exact same_exit place (first.trans second.symm)

end Discv5.PacketEncode.ARM64
