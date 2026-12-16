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


theorem entry_data (entry : Entry linked p base l f i text s) :
    localData (entryTrace linked p s base l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec) = spillOperands f ++ [.data false (l.head + 32#64) 8] := by
  rw [entryTrace,localData_append,spill_data entry]
  apply congrArg (List.append (spillOperands f))
  let u := input20 (pushState p s base 13) base l.head l.dest l.key l.message.base l.packet.base
  change [atBase false (u.regs.get? .x9) 32#64 8] = _
  simp [u,input20,input19,input18,input17,input16,advanceData,read_put_other,read_put,atBase]

theorem SuccessExit.data {ops} {t out : Machine} (entry : Entry linked p base l f i text s)
    (run : SuccessExit linked base f s t ops out) : localData ops = returnOperands f := by
  rw [run.trace]
  let u := branchState (advanceData t (base+494#64) .x10 0#64) (sitePC linked base 159)
  change localData (exitTrace linked s u base) = _
  apply restore_data linked base s u _ entry.arch
  simp [u,branchState,advanceData,read_put_other,run.stack]

theorem rejection_data (entry : Entry linked p base l f i text s) :
    localData (rejectionOps linked base s (checkedState linked p base l s i) (l.statusChoice i)) = returnOperands f := by
  obtain ⟨_,_,route,_⟩ := entry_contract entry.w.valid entry.entry entry.region entry.data
  have sp := (checked_stack entry.w entry.arch entry.ptr entry.entry entry.unique route).1
  let u := checkedState linked p base l s i
  unfold rejectionOps
  split
  · change localData (exitTrace linked s (invalidStatus u base) base) = _
    apply restore_data linked base s _ _ entry.arch
    simp [invalidStatus,advanceData,read_put_other,u,sp]
  · exact restore_data linked base s u sp entry.arch

theorem spill_safe (w : Workspace l f i text) (arch : f.isa = .riscv64) :
    Touch.Covered l f text (spillOperands f) := by
  have fits (n : Nat) (h : n + 8 ≤ 4064) : n + 8 ≤ f.depth + f.linkSize := by
    rw [Frame.depth,Frame.linkSize,arch]
    exact h
  exact .cons (.stack (off := 1600) (n := 8) w (fits 1600 (by decide)))
    (.cons (.stack (off := 1608) (n := 8) w (fits 1608 (by decide)))
    (.cons (.stack (off := 1616) (n := 8) w (fits 1616 (by decide)))
    (.cons (.stack (off := 1624) (n := 8) w (fits 1624 (by decide)))
    (.cons (.stack (off := 1632) (n := 8) w (fits 1632 (by decide)))
    (.cons (.stack (off := 1640) (n := 8) w (fits 1640 (by decide)))
    (.cons (.stack (off := 1648) (n := 8) w (fits 1648 (by decide)))
    (.cons (.stack (off := 1656) (n := 8) w (fits 1656 (by decide)))
    (.cons (.stack (off := 1664) (n := 8) w (fits 1664 (by decide)))
    (.cons (.stack (off := 1672) (n := 8) w (fits 1672 (by decide)))
    (.cons (.stack (off := 1680) (n := 8) w (fits 1680 (by decide)))
    (.cons (.stack (off := 1688) (n := 8) w (fits 1688 (by decide)))
    (.cons (.stack (off := 1696) (n := 8) w (fits 1696 (by decide)))
    .nil))))))))))))

theorem return_safe (w : Workspace l f i text) (arch : f.isa = .riscv64) :
    Touch.Covered l f text (returnOperands f) := by
  have fits (n : Nat) (h : n + 8 ≤ 4064) : n + 8 ≤ f.depth + f.linkSize := by
    rw [Frame.depth,Frame.linkSize,arch]
    exact h
  exact .cons (.stack (off := 1600) (n := 8) w (fits 1600 (by decide)))
    (.cons (.stack (off := 1608) (n := 8) w (fits 1608 (by decide)))
    (.cons (.stack (off := 1616) (n := 8) w (fits 1616 (by decide)))
    (.cons (.stack (off := 1624) (n := 8) w (fits 1624 (by decide)))
    (.cons (.stack (off := 1632) (n := 8) w (fits 1632 (by decide)))
    (.cons (.stack (off := 1640) (n := 8) w (fits 1640 (by decide)))
    (.cons (.stack (off := 1648) (n := 8) w (fits 1648 (by decide)))
    (.cons (.stack (off := 1656) (n := 8) w (fits 1656 (by decide)))
    (.cons (.stack (off := 1664) (n := 8) w (fits 1664 (by decide)))
    (.cons (.stack (off := 1672) (n := 8) w (fits 1672 (by decide)))
    (.cons (.stack (off := 1680) (n := 8) w (fits 1680 (by decide)))
    (.cons (.stack (off := 1688) (n := 8) w (fits 1688 (by decide)))
    (.cons (.stack (off := 1696) (n := 8) w (fits 1696 (by decide)))
    .nil))))))))))))

end Discv5.PacketEncode.RISCV64
