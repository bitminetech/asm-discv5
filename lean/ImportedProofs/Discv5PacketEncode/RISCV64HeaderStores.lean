import ImportedProofs.Discv5PacketEncode.RISCV64InlineSite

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

theorem header_version (start : HeaderAt linked p base l f i a .version xs s)
    (w : Workspace l f i text)
    (site : InlineSite linked p base stop l f text s)
    (pos : 552 + xs.length = 574) :
    HeaderMove linked p base stop l f i a text .version s .nonce (xs ++ [0,1,UInt8.ofNat i.flag.toNat]) := by
  have dst : s.regs.get? .x10 = some (l.head + 574#64) := start.ptr
  let addr := (l.head + 574#64)
  let edited := Editing p (packetScope l f text).exclusive s
  have e0 : edited s := .beginEdit
  have own0 := octet_at (off := 574) (n := 0) w (by decide)
  have own1 := octet_at (off := 574) (n := 1) w (by decide)
  have own2 := octet_at (off := 574) (n := 2) w (by decide)
  have e1 : edited (version1 p s base addr) :=
    .store e0 _ _ _ own0
  have e2 : edited (version2 p s base addr) :=
    .data e1 _ .x5 _ (by decide)
  have e3 : edited (version3 p s base addr) :=
    .store e2 _ _ _ own1
  have e4 : edited (versionWritten p s base addr i.flag.toBitVec) :=
    .store e3 _ _ _ own2
  obtain ⟨path,resume,ptr⟩ :=
    version_path start.pc.1 dst start.regs.flag
      (site.ready _ e0) (site.write _ e0 _ _ own0)
      (site.ready _ e1)
      (site.ready _ e2) (site.write _ e2 _ _ own1)
      (site.ready _ e3) (site.write _ e3 _ _ own2)
  let t := versionWritten p s base addr i.flag.toBitVec
  have done : edited t := e4
  obtain ⟨frame,data⟩ := clear_version base s w site.unique pos start.bytes
  obtain ⟨stack,kept⟩ := Editing.preserves done
  exact ⟨_,t,start.advance (.straight path)
    ⟨resume,(site.ready _ done).loaded⟩ stack kept (Editing.ambient done site.ordinary) frame ptr data .version⟩

theorem header_width (start : HeaderAt linked p base l f i a .width xs s)
    (w : Workspace l f i text)
    (site : InlineSite linked p base stop l f text s)
    (ok : prepare i = .ok a)
    (pos : 552 + xs.length = 589) :
    HeaderMove linked p base stop l f i a text .width s .identity (xs ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList) := by
  have dst : s.regs.get? .x10 = some (l.head + 589#64) := start.ptr
  let addr := (l.head + 589#64)
  let edited := Editing p (packetScope l f text).exclusive s
  have e0 : edited s := .beginEdit
  have own0 := octet_at (off := 589) (n := 0) w (by decide)
  have own1 := octet_at (off := 589) (n := 1) w (by decide)
  let h := (BitVec.ofNat 64 (clear i a).size)
  let n := h - 39#64
  let v := widthReady s base h
  have e1 : edited (widthSub s base h) := .data e0 _ .x5 _ (by decide)
  have e2 : edited v := .data e1 _ .x6 _ (by decide)
  obtain ⟨first,mid,low,high,equal,_⟩ :=
    width_path (site.ready _ e0) (site.ready _ e1) start.pc.1 start.regs.header
  have e3 : edited (sizeBytes1 p v base addr n) := .store e2 _ _ _ own0
  have e4 : edited (sizeBytesWritten p v base addr n) := .store e3 _ _ _ own1
  obtain ⟨path,after,point⟩ :=
    sizeBytes_path mid (equal.trans dst) high low (site.ready _ e2)
      (site.write _ e2 _ _ own0) (site.ready _ e3) (site.write _ e3 _ _ own1)
  obtain ⟨last,resume,endPtr,_⟩ := bump_path (site.ready _ e4) after point
  let t := bumpSize (sizeBytesWritten p v base addr n) base addr
  have done : edited t := .data e4 _ .x10 _ (by decide)
  have ptr : headerPointer l t .identity := by
    refine endPtr.trans ?_
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨frame,data⟩ := clear_size base v w site.unique ok pos start.bytes
  obtain ⟨stack,kept⟩ := Editing.preserves done
  exact ⟨_,t,start.advance (.straight ((first.append path).append last))
    ⟨resume,(site.ready _ done).loaded⟩ stack kept (Editing.ambient done site.ordinary) frame ptr data .width⟩

theorem header_authWidths (start : HeaderAt linked p base l f i a .authWidths xs s)
    (w : Workspace l f i text)
    (site : InlineSite linked p base stop l f text s)
    (pos : 552 + xs.length = 623) :
    HeaderMove linked p base stop l f i a text .authWidths s .signature (xs ++ [64,33]) := by
  have dst : s.regs.get? .x10 = some (l.head + 623#64) := start.ptr
  let addr := (l.head + 623#64)
  let edited := Editing p (packetScope l f text).exclusive s
  have e0 : edited s := .beginEdit
  have own0 := octet_at (off := 623) (n := 0) w (by decide)
  have own1 := octet_at (off := 623) (n := 1) w (by decide)
  have e1 : edited (authWidths1 p s base addr) :=
    .data e0 _ .x5 _ (by decide)
  have e2 : edited (authWidths2 p s base addr) :=
    .store e1 _ _ _ own0
  have e3 : edited (authWidths3 p s base addr) :=
    .data e2 _ .x5 _ (by decide)
  have e4 : edited (authWidthsWritten p s base addr) :=
    .store e3 _ _ _ own1
  obtain ⟨path,resume,ptr⟩ :=
    authWidths_path start.pc.1 dst
      (site.ready _ e0)
      (site.ready _ e1) (site.write _ e1 _ _ own0)
      (site.ready _ e2)
      (site.ready _ e3) (site.write _ e3 _ _ own1)
  let t := authWidthsWritten p s base addr
  have done : edited t := e4
  obtain ⟨frame,data⟩ := clear_authWidths base s w site.unique pos start.bytes
  obtain ⟨stack,kept⟩ := Editing.preserves done
  exact ⟨_,t,start.advance (.straight path)
    ⟨resume,(site.ready _ done).loaded⟩ stack kept (Editing.ambient done site.ordinary) frame ptr data .authWidths⟩

end Discv5.PacketEncode.RISCV64
