import ImportedProofs.Discv5PacketEncode.X86_64HeaderField
import Proofs.Discv5PacketEncodeX86_64Fork
import Proofs.Discv5PacketEncodeX86_64Jump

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

theorem header_regular (start : HeaderAt base calls l f i a .identity xs s)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64) (canon : ∀ k, canonical (sitePC base k) = true)
    (use : i.flag ≠ 1) :
    HeaderMove base p calls g l f i a text .identity s .sender xs := by
  have decision : s.regs.r15 ≠ 1#64 := by
    rw [start.regs.flag]
    exact fun h => use (UInt64.toBitVec_inj.mp h)
  have branch := identity_path rel start.pc canon
  simp only [if_neg decision] at branch
  obtain ⟨path,resume⟩ := branch
  let t := selected s (s.regs.r15) 1 (sitePC base 66)
  have kept : Preserved s t := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ptr : headerPointer l t .sender := by
    exact start.ptr
  exact ⟨_,t,start.advance arch (.straight path) resume rfl kept
    rfl (BodyFrame.refl w _) ptr start.bytes .identity⟩

theorem header_challenge (start : HeaderAt base calls l f i a .identity xs s)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64) (canon : ∀ k, canonical (sitePC base k) = true)
    (use : i.flag = 1) :
    HeaderMove base p calls g l f i a text .identity s .idNonce xs := by
  have decision : s.regs.r15 = 1#64 := by
    rw [start.regs.flag]
    exact UInt64.toBitVec_inj.mpr use
  have branch := identity_path rel start.pc canon
  simp only [if_pos decision] at branch
  obtain ⟨path,resume⟩ := branch
  let t := selected s (s.regs.r15) 1 (sitePC base 87)
  have kept : Preserved s t := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ptr : headerPointer l t .idNonce := by
    exact start.ptr
  exact ⟨_,t,start.advance arch (.straight path) resume rfl kept
    rfl (BodyFrame.refl w _) ptr start.bytes .identity⟩

theorem header_message (start : HeaderAt base calls l f i a .afterSender xs s)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64) (canon : ∀ k, canonical (sitePC base k) = true)
    (use : i.flag ≠ 2) :
    HeaderMove base p calls g l f i a text .afterSender s .publish xs := by
  have decision : s.regs.r15 ≠ 2#64 := by
    rw [start.regs.flag]
    exact fun h => use (UInt64.toBitVec_inj.mp h)
  have branch := afterSender_path rel start.pc canon
  simp only [if_pos decision] at branch
  obtain ⟨path,resume⟩ := branch
  let t := selected s (s.regs.r15) 2 (sitePC base 94)
  have kept : Preserved s t := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ptr : headerPointer l t .publish := by
    trivial
  exact ⟨_,t,start.advance arch (.straight path) resume rfl kept
    rfl (BodyFrame.refl w _) ptr start.bytes .afterSender⟩

theorem header_handshake (start : HeaderAt base calls l f i a .afterSender xs s)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64) (canon : ∀ k, canonical (sitePC base k) = true)
    (use : i.flag = 2) :
    HeaderMove base p calls g l f i a text .afterSender s .authWidths xs := by
  have decision : s.regs.r15 = 2#64 := by
    rw [start.regs.flag]
    exact UInt64.toBitVec_inj.mpr use
  have branch := afterSender_path rel start.pc canon
  simp only [if_neg (not_not.mpr decision)] at branch
  obtain ⟨path,resume⟩ := branch
  let t := selected s (s.regs.r15) 2 (sitePC base 71)
  have kept : Preserved s t := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ptr : headerPointer l t .authWidths := by
    exact start.ptr
  exact ⟨_,t,start.advance arch (.straight path) resume rfl kept
    rfl (BodyFrame.refl w _) ptr start.bytes .afterSender⟩

theorem header_skip (start : HeaderAt base calls l f i a .skip xs s)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64) (canon : ∀ k, canonical (sitePC base k) = true) :
    HeaderMove base p calls g l f i a text .skip s .publish xs := by
  have branch := skip_challenge rel start.pc (canon _)
  obtain ⟨path,resume⟩ := branch
  let t := s.setRip (sitePC base 94)
  have kept : Preserved s t := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ptr : headerPointer l t .publish := by
    trivial
  exact ⟨_,t,start.advance arch (.straight path) resume rfl kept
    rfl (BodyFrame.refl w _) ptr start.bytes .skip⟩

end Discv5.PacketEncode.X86_64
