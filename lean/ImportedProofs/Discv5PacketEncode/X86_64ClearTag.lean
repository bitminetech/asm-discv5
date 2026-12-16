import ImportedProofs.Discv5PacketEncode.X86_64PutOctet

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

variable {xs : List UInt8} {off : Nat}

theorem clear_version (base : Val) (s : Cpu)
    (w : Workspace l f i text)
    (dst : s.regs.rax = (l.head + 574#64)) (flag : s.regs.r15 = i.flag.toBitVec)
    (pos : 552 + xs.length = 574) (prior : ClearPrefix (byteView s.mem) l i xs) :
    let t := versionWritten s base
    BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
    ClearPrefix (byteView t.mem) l i (xs ++ [0,1,UInt8.ofNat i.flag.toNat]) := by
  have b1 := put_octet (off := 574) s (sitePC base 50) (s.regs.rax + 0#64) 0#64
    w prior pos (by decide) 0
    (by rw [dst,BitVec.add_assoc]; rfl) rfl
  have b2 := put_octet (off := 575) (version1 s base) (sitePC base 51) (s.regs.rax + 1#64) 1#64
    w b1.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) 1
    (by rw [dst,BitVec.add_assoc]; rfl) rfl
  have b3 := put_octet (off := 576) (version2 s base) (sitePC base 52) (s.regs.rax + 2#64) (s.regs.r15 &&& 255#64)
    w b2.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) (UInt8.ofNat i.flag.toNat)
    (by rw [dst,BitVec.add_assoc]; rfl) (by
      rw [flag]
      change (i.flag.toBitVec &&& 255#64).setWidth 8 = _
      rw [BitVec.setWidth_and,show (255#64).setWidth 8 = BitVec.allOnes 8 by rfl,BitVec.and_allOnes]
      exact low_flag i)
  refine ⟨(b1.1.join b2.1).join b3.1,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using b3.2

theorem clear_authWidths (base : Val) (s : Cpu)
    (w : Workspace l f i text)
    (dst : s.regs.rax = (l.head + 623#64))
    (pos : 552 + xs.length = 623) (prior : ClearPrefix (byteView s.mem) l i xs) :
    let t := authWidthsWritten s base
    BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
    ClearPrefix (byteView t.mem) l i (xs ++ [64,33]) := by
  have b1 := put_octet (off := 623) s (sitePC base 72) (s.regs.rax + 0#64) 64#64
    w prior pos (by decide) 64
    (by rw [dst,BitVec.add_assoc]; rfl) rfl
  have b2 := put_octet (off := 624) (authWidths1 s base) (sitePC base 73) (s.regs.rax + 1#64) 33#64
    w b1.2 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) 33
    (by rw [dst,BitVec.add_assoc]; rfl) rfl
  refine ⟨b1.1.join b2.1,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using b2.2

end Discv5.PacketEncode.X86_64
