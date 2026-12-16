import ImportedProofs.Discv5PacketEncode.X86_64HeaderData
import ImportedProofs.Discv5PacketEncode.StackTouch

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


theorem header_safe (w : Workspace l f i text) (arch : f.isa = .x86_64) (j : HeaderPoint) :
    Touch.Covered l f text (headerData l f j) := by
  cases j with
  | version => exact .cons (.header (off := 574) (n := 1) w (by decide)) (.cons (.header (off := 575) (n := 1) w (by decide)) (.cons (.header (off := 576) (n := 1) w (by decide)) .nil))
  | width => exact .cons (.work (off := 2344) w (by rw [Frame.privateSize,arch]; decide) (by decide)) (.cons (.header (off := 589) (n := 1) w (by decide)) (.cons (.header (off := 590) (n := 1) w (by decide)) .nil))
  | authWidths => exact .cons (.header (off := 623) (n := 1) w (by decide)) (.cons (.header (off := 624) (n := 1) w (by decide)) .nil)
  | record => exact .cons (.header (off := 208) (n := 8) w (by decide)) (.cons (.header (off := 216) (n := 8) w (by decide)) (.cons (.calleeLink w arch) .nil))
  | sequence => exact .cons (.header (off := 88) (n := 8) w (by decide)) (.cons (.calleeLink w arch) .nil)
  | iv | protocol | nonce | sender | signature | ephemeral | idNonce =>
    exact .cons (.calleeLink w arch) .nil
  | _ => exact .nil

def headerOperands (events : List BlockTrace) : List Touch :=
  events.flatMap (fun e => localData e.localOps)

theorem header_operands {ps ops} {t : Cpu}
    (rel : Relocations base p calls)
    (run : HeaderRun (HeaderBlock base p calls g l f i a text) ps s ops t) :
    headerOperands ops = ps.flatMap (headerData l f) := by
  induction run with
  | done => rfl
  | step first _ ih =>
    unfold headerOperands at *
    rw [List.flatMap_cons,List.flatMap_cons,first.data rel,ih]

theorem header_covered {ps ops} {t : Cpu}
    (w : Workspace l f i text) (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (run : HeaderRun (HeaderBlock base p calls g l f i a text) ps s ops t) :
    Touch.Covered l f text (headerOperands ops) := by
  rw [header_operands rel run]
  intro e mem
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp mem
  exact header_safe w arch j e hit

end Discv5.PacketEncode.X86_64
