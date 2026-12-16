import ImportedProofs.Discv5PacketEncode.X86_64InlineSite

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

theorem header_version (start : HeaderAt base calls l f i a .version xs s)
    (w : Workspace l f i text)
    (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (site : InlineSite base g l f text)
    (pos : 552 + xs.length = 574) :
    HeaderMove base p calls g l f i a text .version s .nonce (xs ++ [0,1,UInt8.ofNat i.flag.toNat]) := by
  have dst : s.regs.rax = (l.head + 574#64) := start.ptr
  obtain ⟨_,apart⟩ := site.store (off := 574) (n := 3) w dst (by decide)
  obtain ⟨path,resume,_⟩ :=
    version_path rel start.pc site.valid apart
  obtain ⟨frame,data⟩ :=
    clear_version base s w dst start.regs.flag pos start.bytes
  let t := versionWritten s base
  have ptr : headerPointer l t .nonce := by
    exact dst
  have kept : Preserved s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,t,start.advance arch (.straight path)
    resume rfl kept rfl frame ptr data .version⟩

private theorem extract_keeps (h : Val) (live : s.ms = none) :
    Preserved s (widthReady s h) ∧ (widthReady s h).regs.rsp = s.regs.rsp ∧ Ambient s (widthReady s h) := by
  have low : (widthLow s h).ms = none := by
    unfold widthLow
    rw [step_mov_reg_reg .d .rax .rcx (show (widthSub s h).ms = none from live)]
    exact live
  unfold widthReady
  rw [step_shift_reg_nonzero _ _ _ _ low (by decide)]
  unfold widthLow
  rw [step_mov_reg_reg .d .rax .rcx (show (widthSub s h).ms = none from live)]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem header_width (start : HeaderAt base calls l f i a .width xs s)
    (w : Workspace l f i text)
    (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (site : InlineSite base g l f text)
    (ok : prepare i = .ok a)
    (pos : 552 + xs.length = 589) :
    HeaderMove base p calls g l f i a text .width s .identity (xs ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList) := by
  have dst : s.regs.rax = (l.head + 589#64) := start.ptr
  obtain ⟨_,apart⟩ := site.store (off := 589) (n := 2) w dst (by decide)
  let v := widthReady s (BitVec.ofNat 64 (clear i a).size)
  obtain ⟨first,mid,low,high,equal,same⟩ := width_path rel start.pc start.lengths.1
  have target := equal.trans dst
  rw [← equal] at apart
  obtain ⟨path,resume,_⟩ :=
    sizeBytes_path rel mid site.valid apart
  obtain ⟨frame,data⟩ :=
    clear_size base v w target high low ok pos (by rw [show v.mem = _ from same]; exact start.bytes)
  rw [show v.mem = _ from same] at frame
  obtain ⟨last,nextPC,endPtr,_⟩ := bump_path rel resume
  let t := bumpSize (sizeBytesWritten v base)
  have ptr : t.regs.rdi = l.head + 591#64 := by
    refine endPtr.trans ?_
    change v.regs.rdi + 2#64 = _
    rw [show v.regs.rdi = _ from target,BitVec.add_assoc]
    rfl
  obtain ⟨kept,stack,ambient⟩ := extract_keeps (BitVec.ofNat 64 (clear i a).size) start.pc.live
  have fixed : Preserved v t := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,t,start.advance arch (.straight ((first.append path).append last))
    nextPC stack (kept.trans fixed) (ambient.trans (show Ambient v t from rfl)) frame ptr data .width⟩

theorem header_authWidths (start : HeaderAt base calls l f i a .authWidths xs s)
    (w : Workspace l f i text)
    (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (site : InlineSite base g l f text)
    (pos : 552 + xs.length = 623) :
    HeaderMove base p calls g l f i a text .authWidths s .signature (xs ++ [64,33]) := by
  have dst : s.regs.rax = (l.head + 623#64) := start.ptr
  obtain ⟨_,apart⟩ := site.store (off := 623) (n := 2) w dst (by decide)
  obtain ⟨path,resume,_⟩ :=
    authWidths_path rel start.pc site.valid apart
  obtain ⟨frame,data⟩ :=
    clear_authWidths base s w dst pos start.bytes
  let t := authWidthsWritten s base
  have ptr : headerPointer l t .signature := by
    exact dst
  have kept : Preserved s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,t,start.advance arch (.straight path)
    resume rfl kept rfl frame ptr data .authWidths⟩

end Discv5.PacketEncode.X86_64
