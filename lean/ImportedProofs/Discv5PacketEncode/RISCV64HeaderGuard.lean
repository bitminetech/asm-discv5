import ImportedProofs.Discv5PacketEncode.RISCV64HeaderData
import ImportedProofs.Discv5PacketEncode.StackTouch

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


theorem header_safe (w : Workspace l f i text) (j : HeaderPoint) :
    Touch.Covered l f text (headerData l j) := by
  cases j with
  | version => exact .cons (.header (off := 574) (n := 1) w (by decide)) (.cons (.header (off := 575) (n := 1) w (by decide)) (.cons (.header (off := 576) (n := 1) w (by decide)) .nil))
  | width => exact .cons (.header (off := 589) (n := 1) w (by decide)) (.cons (.header (off := 590) (n := 1) w (by decide)) .nil)
  | authWidths => exact .cons (.header (off := 623) (n := 1) w (by decide)) (.cons (.header (off := 624) (n := 1) w (by decide)) .nil)
  | record => exact .cons (.header (off := 208) (n := 8) w (by decide)) (.cons (.header (off := 216) (n := 8) w (by decide)) .nil)
  | sequence => exact .cons (.header (off := 88) (n := 8) w (by decide)) .nil
  | _ => exact .nil

def headerOperands (events : List BlockTrace) : List Touch :=
  events.flatMap (fun e => localData e.localOps)

theorem header_operands {ps ops} {t : Machine}
    (run : HeaderRun (HeaderBlock linked p base stop l f i a text) ps s ops t) :
    headerOperands ops = ps.flatMap (headerData l) := by
  induction run with
  | done => rfl
  | step first _ ih =>
    unfold headerOperands at *
    rw [List.flatMap_cons,List.flatMap_cons,first.data,ih]

theorem header_covered {ps ops} {t : Machine}
    (w : Workspace l f i text)
    (run : HeaderRun (HeaderBlock linked p base stop l f i a text) ps s ops t) :
    Touch.Covered l f text (headerOperands ops) := by
  rw [header_operands run]
  intro e mem
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp mem
  exact header_safe w j e hit

end Discv5.PacketEncode.RISCV64
