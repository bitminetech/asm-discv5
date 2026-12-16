import ImportedProofs.Discv5PacketEncode.ARM64InlineSite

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

theorem header_version (start : HeaderAt base calls l f i a .version xs s)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (site : InlineSite base l f text s)
    (pos : 552 + xs.length = 574) :
    HeaderMove base p calls l f i a text .version s .nonce (xs ++ [0,1,UInt8.ofNat i.flag.toNat]) := by
  have dst : s.readReg64 .x0 = (l.head + 574#64) := start.ptr
  obtain ⟨grant,apart⟩ := site.store (off := 574) (n := 3) w dst (by decide)
  obtain ⟨path,resume,endPtr,_⟩ :=
    version_path rel start.pc site.valid grant apart
  obtain ⟨frame,data⟩ :=
    clear_version s w dst start.regs.flag pos start.bytes
  let t := versionWritten s
  have ptr : headerPointer l t .nonce := by
    refine endPtr.trans ?_
    rw [dst,BitVec.add_assoc]
    rfl
  have kept : Preserved s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,t,start.advance (.straight path)
    resume rfl kept
    ⟨rfl,rfl,((AccessKept.byte s.mem _ _).trans (.byte _ _ _)).trans (.byte _ _ _)⟩ frame ptr data .version⟩

theorem header_width (start : HeaderAt base calls l f i a .width xs s)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (site : InlineSite base l f text s)
    (ok : prepare i = .ok a)
    (pos : 552 + xs.length = 589) :
    HeaderMove base p calls l f i a text .width s .identity (xs ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList) := by
  have dst : s.readReg64 .x0 = (l.head + 589#64) := start.ptr
  obtain ⟨grant,apart⟩ := site.store (off := 589) (n := 2) w dst (by decide)
  let v := widthReady s
  obtain ⟨first,mid,low,high,equal,_⟩ := width_path rel start.pc
  rw [start.regs.header] at low high
  have target := equal.trans dst
  rw [← equal] at apart grant
  obtain ⟨path,resume,endPtr,_⟩ :=
    sizeBytes_path rel mid site.valid grant apart
  obtain ⟨frame,data⟩ :=
    clear_size v w target high low ok pos start.bytes
  let t := sizeBytesWritten v
  have ptr : headerPointer l t .identity := by
    refine endPtr.trans ?_
    rw [target,BitVec.add_assoc]
    rfl
  have kept : Preserved s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,t,start.advance (.straight (first.append path))
    resume rfl kept
    ⟨rfl,rfl,(AccessKept.byte s.mem _ _).trans (.byte _ _ _)⟩ frame ptr data .width⟩

theorem header_authWidths (start : HeaderAt base calls l f i a .authWidths xs s)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (site : InlineSite base l f text s)
    (pos : 552 + xs.length = 623) :
    HeaderMove base p calls l f i a text .authWidths s .signature (xs ++ [64,33]) := by
  have dst : s.readReg64 .x0 = (l.head + 623#64) := start.ptr
  obtain ⟨grant,apart⟩ := site.store (off := 623) (n := 2) w dst (by decide)
  obtain ⟨path,resume,endPtr,_⟩ :=
    authWidths_path rel start.pc site.valid grant apart
  obtain ⟨frame,data⟩ :=
    clear_authWidths s w dst pos start.bytes
  let t := authWidthsWritten s
  have ptr : headerPointer l t .signature := by
    refine endPtr.trans ?_
    rw [dst,BitVec.add_assoc]
    rfl
  have kept : Preserved s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,t,start.advance (.straight path)
    resume rfl kept
    ⟨rfl,rfl,(AccessKept.byte s.mem _ _).trans (.byte _ _ _)⟩ frame ptr data .authWidths⟩

end Discv5.PacketEncode.ARM64
