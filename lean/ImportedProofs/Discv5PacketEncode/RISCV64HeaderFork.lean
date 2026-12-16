import ImportedProofs.Discv5PacketEncode.RISCV64HeaderField
import Proofs.Discv5PacketEncodeRISCV64Fork
import Proofs.Discv5PacketEncodeRISCV64Jump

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

theorem header_regular (start : HeaderAt linked p base l f i a .identity xs s)
    (w : Workspace l f i text)
    (region : RouteReady linked p s base stop)
    (use : i.flag ≠ 1) :
    HeaderMove linked p base stop l f i a text .identity s .sender xs := by
  have decision : i.flag.toBitVec ≠ 1#64 := by
    exact fun h => use (UInt64.toBitVec_inj.mp h)
  have branch := identity_path region start.pc.1 start.regs.flag
  simp only [if_neg decision] at branch
  obtain ⟨path,resume,_⟩ := branch
  let t := branchState (advanceData s (base+204#64) .x17 1#64) (sitePC linked base 71)
  have kept : Preserved s t := by
    constructor <;> simp [t,branchState,advanceData,read_put_other]
  have stack : t.regs.get? .x2 = s.regs.get? .x2 := by
    simp [t,branchState,advanceData,read_put_other]
  have ptr : headerPointer l t .sender := by
    have h := start.ptr
    simpa [headerPointer,t,branchState,advanceData,read_put_other] using h
  exact ⟨_,t,start.advance (.straight path) ⟨resume,start.pc.2⟩ stack kept
    (((Ambient.refl p s).data _ .x17 _ (by decide)).branch _) (BodyFrame.refl w _) ptr start.bytes .identity⟩

theorem header_challenge (start : HeaderAt linked p base l f i a .identity xs s)
    (w : Workspace l f i text)
    (region : RouteReady linked p s base stop)
    (use : i.flag = 1) :
    HeaderMove linked p base stop l f i a text .identity s .idNonce xs := by
  have decision : i.flag.toBitVec = 1#64 := by
    exact UInt64.toBitVec_inj.mpr use
  have branch := identity_path region start.pc.1 start.regs.flag
  simp only [if_pos decision] at branch
  obtain ⟨path,resume,_⟩ := branch
  let t := branchState (advanceData s (base+204#64) .x17 1#64) (sitePC linked base 93)
  have kept : Preserved s t := by
    constructor <;> simp [t,branchState,advanceData,read_put_other]
  have stack : t.regs.get? .x2 = s.regs.get? .x2 := by
    simp [t,branchState,advanceData,read_put_other]
  have ptr : headerPointer l t .idNonce := by
    have h := start.ptr
    simpa [headerPointer,t,branchState,advanceData,read_put_other] using h
  exact ⟨_,t,start.advance (.straight path) ⟨resume,start.pc.2⟩ stack kept
    (((Ambient.refl p s).data _ .x17 _ (by decide)).branch _) (BodyFrame.refl w _) ptr start.bytes .identity⟩

theorem header_message (start : HeaderAt linked p base l f i a .afterSender xs s)
    (w : Workspace l f i text)
    (region : RouteReady linked p s base stop)
    (use : i.flag ≠ 2) :
    HeaderMove linked p base stop l f i a text .afterSender s .publish xs := by
  have decision : i.flag.toBitVec ≠ 2#64 := by
    exact fun h => use (UInt64.toBitVec_inj.mp h)
  have branch := afterSender_path region start.pc.1 start.regs.flag
  simp only [if_pos decision] at branch
  obtain ⟨path,resume,_⟩ := branch
  let t := branchState (advanceData s (base+222#64) .x17 2#64) (sitePC linked base 99)
  have kept : Preserved s t := by
    constructor <;> simp [t,branchState,advanceData,read_put_other]
  have stack : t.regs.get? .x2 = s.regs.get? .x2 := by
    simp [t,branchState,advanceData,read_put_other]
  have ptr : headerPointer l t .publish := by
    trivial
  exact ⟨_,t,start.advance (.straight path) ⟨resume,start.pc.2⟩ stack kept
    (((Ambient.refl p s).data _ .x17 _ (by decide)).branch _) (BodyFrame.refl w _) ptr start.bytes .afterSender⟩

theorem header_handshake (start : HeaderAt linked p base l f i a .afterSender xs s)
    (w : Workspace l f i text)
    (region : RouteReady linked p s base stop)
    (use : i.flag = 2) :
    HeaderMove linked p base stop l f i a text .afterSender s .authWidths xs := by
  have decision : i.flag.toBitVec = 2#64 := by
    exact UInt64.toBitVec_inj.mpr use
  have branch := afterSender_path region start.pc.1 start.regs.flag
  simp only [if_neg (not_not.mpr decision)] at branch
  obtain ⟨path,resume,_⟩ := branch
  let t := branchState (advanceData s (base+222#64) .x17 2#64) (sitePC linked base 76)
  have kept : Preserved s t := by
    constructor <;> simp [t,branchState,advanceData,read_put_other]
  have stack : t.regs.get? .x2 = s.regs.get? .x2 := by
    simp [t,branchState,advanceData,read_put_other]
  have ptr : headerPointer l t .authWidths := by
    have h := start.ptr
    simpa [headerPointer,t,branchState,advanceData,read_put_other] using h
  exact ⟨_,t,start.advance (.straight path) ⟨resume,start.pc.2⟩ stack kept
    (((Ambient.refl p s).data _ .x17 _ (by decide)).branch _) (BodyFrame.refl w _) ptr start.bytes .afterSender⟩

theorem header_skip (start : HeaderAt linked p base l f i a .skip xs s)
    (w : Workspace l f i text)
    (region : RouteReady linked p s base stop) :
    HeaderMove linked p base stop l f i a text .skip s .publish xs := by
  have branch := skip_challenge region start.pc.1
  obtain ⟨path,resume,_⟩ := branch
  let t := branchState s (sitePC linked base 99)
  have kept : Preserved s t := by
    constructor <;> simp [t,branchState,read_put_other]
  have stack : t.regs.get? .x2 = s.regs.get? .x2 := by
    simp [t,branchState,read_put_other]
  have ptr : headerPointer l t .publish := by
    trivial
  exact ⟨_,t,start.advance (.straight path) ⟨resume,start.pc.2⟩ stack kept
    ((Ambient.refl p s).branch _) (BodyFrame.refl w _) ptr start.bytes .skip⟩

end Discv5.PacketEncode.RISCV64
