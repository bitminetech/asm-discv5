import ImportedProofs.Discv5PacketEncode.RISCV64StackGuard
import ImportedProofs.Discv5PacketEncode.RISCV64SizeData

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

private theorem preflight_data {flag message cap : Address}
    (region : RouteReady linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 23))
    (data : Preflight p s l.head l.message.base l.packet.base flag l.recordCount message cap) :
    localData (preflightTrace linked base s flag l.recordCount message cap) =
      guardOperands l flag message := by
  have first := auth_data (l := l) region pc data.code data.header
  obtain ⟨_,cursor,prior⟩ := auth_path region pc data.code data.header data.readCount data.loadCount
  cases accepted : authWord flag l.recordCount with
  | none => simp only [preflightTrace,guardOperands,accepted,first]
  | some len =>
    rw [accepted] at cursor
    have size := auth_value linked base s flag l.recordCount data.initial accepted
    simp only [preflightTrace,guardOperands,accepted,localData_append,first]
    rw [sizing_data region prior cursor size data]

def checkOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) : List Touch :=
  (spillOperands f ++ [.data false (l.head + 32#64) 8]) ++
    guardOperands l i.flag.toBitVec (BitVec.ofNat 64 i.message.size)

theorem check_data (entry : Entry linked p base l f i text s) :
    localData (checkTrace linked p base l s i) = checkOperands l f i := by
  rw [checkTrace,localData_append,entry_data entry,checkOperands]
  apply congrArg (List.append _)
  obtain ⟨_,pc,frame,inputsReady⟩ := entry_path entry.entry entry.data
  exact preflight_data (l := l) (entry.region _ frame) pc inputsReady

end Discv5.PacketEncode.RISCV64
