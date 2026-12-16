import ImportedProofs.Discv5PacketEncode.ARM64PutOctet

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

variable {xs : List UInt8} {off : Nat}

theorem clear_version (s : State)
    (w : Workspace l f i text)
    (dst : s.readReg64 .x0 = (l.head + 574#64)) (flag : s.readReg64 (.gpr 24) = i.flag.toBitVec)
    (pos : 552 + xs.length = 574) (prior : ClearPrefix s.mem l i xs) :
    let t := versionWritten s
    BodyFrame l f text s.mem t.mem ∧
    ClearPrefix t.mem l i (xs ++ [0,1,UInt8.ofNat i.flag.toNat]) := by
  have b1 := put_octet (off := 574) (version1 s) 0#8
    w prior pos (by decide) 0
    dst rfl
  have b2 := put_octet (off := 575) (version3 s) 1#8
    w b1.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) 1
    (by change s.readReg64 .x0 + 1#64 = _; rw [dst,BitVec.add_assoc]; rfl) rfl
  have b3 := put_octet (off := 576) (version4 s) ((s.readReg64 (.gpr 24)).truncate 8)
    w b2.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) (UInt8.ofNat i.flag.toNat)
    (by change s.readReg64 .x0 + 1#64 + 1#64 = _; rw [dst,BitVec.add_assoc,BitVec.add_assoc]; rfl) (by rw [flag]; exact low_flag i)
  refine ⟨(b1.1.join b2.1).join b3.1,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using b3.2

theorem clear_authWidths (s : State)
    (w : Workspace l f i text)
    (dst : s.readReg64 .x0 = (l.head + 623#64))
    (pos : 552 + xs.length = 623) (prior : ClearPrefix s.mem l i xs) :
    let t := authWidthsWritten s
    BodyFrame l f text s.mem t.mem ∧
    ClearPrefix t.mem l i (xs ++ [64,33]) := by
  have b1 := put_octet (off := 623) (authWidths1 s) 64#8
    w prior pos (by decide) 64
    dst rfl
  have b2 := put_octet (off := 624) (authWidths3 s) 33#8
    w b1.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) 33
    (by change s.readReg64 .x0 + 1#64 = _; rw [dst,BitVec.add_assoc]; rfl) rfl
  refine ⟨b1.1.join b2.1,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using b2.2

end Discv5.PacketEncode.ARM64
