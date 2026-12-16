import ImportedProofs.Discv5PacketEncode.RISCV64GuardData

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


theorem sizing_data {t : Machine} {flag len message cap : Address}
    (region : RouteReady linked p s base stop) (prior : Routing s t)
    (pc : t.regs.get? .PC = some (sitePC linked base 33))
    (auth : t.regs.get? .x5 = some len)
    (data : Preflight p s l.head l.message.base l.packet.base flag l.recordCount message cap) :
    localData (sizingTrace linked base t flag len message cap) =
      sizingOperands l flag len message := by
  let a := headerState linked base t len flag
  let b := totalState a base flag (len+39#64) message
  let total := bytesNeeded flag len message
  let c := limitState linked base b total
  obtain ⟨_,ca,pa⟩ := header_path region prior pc data.code auth
  have size : a.regs.get? .x24 = some (len+39#64) := (header_result linked base t len flag).2.1
  have load : flag ≠ 1#64 → mappedBytes (view p a) (l.message.base+16#64) 8 = message := by
    rw [pa.view_eq]; exact data.loadMsg
  obtain ⟨_,cb,pb⟩ := total_path region pa ca data.source size data.readMsg load
  have needed : b.regs.get? .x24 = some total := (total_result a base flag _ message size).1
  obtain ⟨_,_,pc'⟩ := limit_path region pb cb needed
  have hm : a.regs.get? .x20 = some l.message.base :=
    (pa.keeps .x20 (by decide)).trans data.source
  have ho : c.regs.get? .x21 = some l.packet.base :=
    (pc'.keeps .x21 (by decide)).trans data.output
  have hs : localData (headerTrace linked base t len) = [] := rfl
  have ls : localData (limitTrace linked base b) = [] := rfl
  unfold sizingTrace sizingOperands
  dsimp only
  simp only [bytesNeeded]
  split <;> simp only [localData_append]
  · rw [hs,ls,total_data (l := l) base flag hm]
  · rw [hs,ls,total_data (l := l) base flag hm]
    exact congrArg (List.append _) (capacity_data (l := l) (linked := linked) (base := base) (cap := cap) ho)

end Discv5.PacketEncode.RISCV64
