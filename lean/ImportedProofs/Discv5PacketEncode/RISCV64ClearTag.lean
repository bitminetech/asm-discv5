import ImportedProofs.Discv5PacketEncode.RISCV64PutOctet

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

variable {xs : List UInt8} {off : Nat}

theorem clear_version (base : Address) (s : Machine)
    (w : Workspace l f i text) (unique : UniqueBacking p l f text)
    (pos : 552 + xs.length = 574) (prior : ClearPrefix (ramView p s) l i xs) :
    let t := versionWritten p s base (l.head + 574#64) i.flag.toBitVec
    BodyFrame l f text (ramView p s) (ramView p t) ∧
    ClearPrefix (ramView p t) l i (xs ++ [0,1,UInt8.ofNat i.flag.toNat]) := by
  have b1 := put_octet (off := 574) s (base + 162#64) ((l.head + 574#64) + 0#64) 0#8
    w unique prior pos (by decide) 0
    (by rw [BitVec.add_assoc]; rfl) rfl
  have b2 := put_octet (off := 575) (version2 p s base (l.head + 574#64)) (base + 168#64) ((l.head + 574#64) + 1#64) 1#8
    w unique b1.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) 1
    (by rw [BitVec.add_assoc]; rfl) rfl
  have b3 := put_octet (off := 576) (version3 p s base (l.head + 574#64)) (base + 172#64) ((l.head + 574#64) + 2#64) (i.flag.toBitVec.truncate 8)
    w unique b2.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) (UInt8.ofNat i.flag.toNat)
    (by rw [BitVec.add_assoc]; rfl) (low_flag i)
  refine ⟨(b1.1.join b2.1).join b3.1,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using b3.2

theorem clear_authWidths (base : Address) (s : Machine)
    (w : Workspace l f i text) (unique : UniqueBacking p l f text)
    (pos : 552 + xs.length = 623) (prior : ClearPrefix (ramView p s) l i xs) :
    let t := authWidthsWritten p s base (l.head + 623#64)
    BodyFrame l f text (ramView p s) (ramView p t) ∧
    ClearPrefix (ramView p t) l i (xs ++ [64,33]) := by
  have b1 := put_octet (off := 623) (authWidths1 p s base (l.head + 623#64)) (base + 234#64) ((l.head + 623#64) + 0#64) 64#8
    w unique prior pos (by decide) 64
    (by rw [BitVec.add_assoc]; rfl) rfl
  have b2 := put_octet (off := 624) (authWidths3 p s base (l.head + 623#64)) (base + 242#64) ((l.head + 623#64) + 1#64) 33#8
    w unique b1.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) 33
    (by rw [BitVec.add_assoc]; rfl) rfl
  refine ⟨b1.1.join b2.1,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using b2.2

end Discv5.PacketEncode.RISCV64
