import ImportedProofs.Discv5PacketEncode.ARM64HeaderData
import ImportedProofs.Discv5PacketEncode.StackTouch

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

theorem header_operands {ps ops} {t : State}
    (run : HeaderRun (HeaderBlock base p calls l f i a text) ps s ops t) :
    headerOperands ops = ps.flatMap (headerData l) := by
  induction run with
  | done => rfl
  | step first _ ih =>
    unfold headerOperands at *
    rw [List.flatMap_cons,List.flatMap_cons,first.data,ih]

theorem header_covered {ps ops} {t : State}
    (w : Workspace l f i text)
    (run : HeaderRun (HeaderBlock base p calls l f i a text) ps s ops t) :
    Touch.Covered l f text (headerOperands ops) := by
  rw [header_operands run]
  intro e mem
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp mem
  exact header_safe w j e hit

end Discv5.PacketEncode.ARM64
