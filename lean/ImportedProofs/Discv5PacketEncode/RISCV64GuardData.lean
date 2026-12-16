import ImportedProofs.Discv5PacketEncode.RISCV64StackData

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


def sizingOperands (l : Layout) (flag len message : Address) : List Touch :=
  let first : List Touch := [] ++
    ((if flag = 1#64 then [] else [.data false (l.message.base + 16#64) 8]) ++
      [])
  if 1280#64 < wireTotal flag (len+39#64) message then first
  else first ++ [.data false (l.packet.base + 0#64) 8]

def guardOperands (l : Layout) (flag message : Address) : List Touch :=
  let first := if flag = 2#64 then [Touch.data false (l.head + 216#64) 8] else []
  match authWord flag l.recordCount with
  | none => first
  | some len => first ++ sizingOperands l flag len message

private theorem flag_data {flag : Address} :
    localData (flagTrace linked base s flag) = [] := by
  unfold flagTrace
  repeat' first | rfl | split

private theorem handshake_data {n : Address}
    (head : s.regs.get? .x9 = some l.head) :
    localData (handshakeTrace linked s base n) =
      [.data false (l.head + 216#64) 8] := by
  unfold handshakeTrace
  split
  all_goals
    change [atBase false (s.regs.get? .x9) 216#64 8] = _
    rw [head]; rfl

theorem auth_data (region : RouteReady linked p s base stop) {flag : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 23))
    (code : s.regs.get? .x22 = some flag)
    (head : s.regs.get? .x9 = some l.head) :
    localData (authTrace linked base s flag l.recordCount) =
      if flag = 2#64 then [.data false (l.head + 216#64) 8] else [] := by
  have prior := (flag_path region pc code).2.2
  have kept := (prior.keeps .x9 (by decide)).trans head
  simp only [authTrace]
  split
  · rw [localData_append,flag_data,List.nil_append]
    apply handshake_data kept
  · exact flag_data

theorem capacity_data {cap : Address} (out : s.regs.get? .x21 = some l.packet.base) :
    localData (capacityTrace linked base s cap) = [.data false (l.packet.base + 0#64) 8] := by
  unfold capacityTrace
  split
  all_goals
    change [atBase false ((smallStatus s base).regs.get? .x21) 0#64 8] = _
    simp [smallStatus,advanceData,read_put_other,out,atBase]

theorem total_data (base flag : Address) {message : Address}
    (msg : s.regs.get? .x20 = some l.message.base) :
    localData (totalTrace linked s base flag message) =
      if flag = 1#64 then [] else [.data false (l.message.base + 16#64) 8] := by
  unfold totalTrace
  split
  · rfl
  · change [atBase false (s.regs.get? .x20) 16#64 8] = _
    rw [msg]; rfl

end Discv5.PacketEncode.RISCV64
