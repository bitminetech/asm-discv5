import ImportedProofs.Discv5PacketEncode.RISCV64Operands
import Proofs.Discv5PacketEncodeRISCV64Resume
import ImportedProofs.Discv5PacketEncode.Field

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Stable view savedGpr)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Machine} {linked : LinkedImage} {base : Address} {p : Placement}

def fieldSite : Field → SiteIndex
  | .clearIV => 48
  | .nonce => 60
  | .sender => 71
  | .signature => 80
  | .ephemeral => 84
  | .idNonce => 93
  | .wireIV => 129

def fieldTransfer : Field → Transfer
  | .clearIV => .copyIv
  | .nonce => .copyNonce
  | .sender => .copySource
  | .signature => .copySignature
  | .ephemeral => .copyKey
  | .idNonce => .copyIdNonce
  | .wireIV => .copyIvOut

def previous (l : Layout) (s : Machine) : Field → Prop
  | .clearIV => True
  | .nonce => s.regs.get? .x10 = some (l.head + 574#64)
  | .sender => s.regs.get? .x10 = some (l.head + 591#64)
  | .signature => s.regs.get? .x10 = some (l.head + 623#64)
  | .ephemeral => s.regs.get? .x10 = some (l.head + 689#64)
  | .idNonce => s.regs.get? .x10 = some (l.head + 591#64)
  | .wireIV => True

def setupField (l : Layout) (base : Address) (s : Machine) : Field → Machine
  | .clearIV => clearIVArgs s base l.head
  | .nonce => nonceArgs s base (l.head + 574#64) l.head
  | .sender => senderArgs s base l.head
  | .signature => signatureArgs s base (l.head + 623#64) l.head
  | .ephemeral => ephemeralArgs s base l.head
  | .idNonce => idNonceArgs s base l.head
  | .wireIV => wireIVArgs s base l.packet.base l.head

def fieldSetupTrace (linked : LinkedImage) (l : Layout) (base : Address) (s : Machine) : Field → List (Machine × Site)
  | .clearIV => clearIVTrace linked s base l.head
  | .nonce => nonceTrace linked s base (l.head + 574#64) l.head
  | .sender => senderTrace linked s base l.head
  | .signature => signatureTrace linked s base (l.head + 623#64) l.head
  | .ephemeral => ephemeralTrace linked s base l.head
  | .idNonce => idNonceTrace linked s base l.head
  | .wireIV => wireIVTrace linked s base l.packet.base l.head

theorem field_path {stop : Address} (f : Field)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (start : s.regs.get? .PC = some (sitePC linked base (fieldSite f)))
    (head : s.regs.get? .x9 = some l.head) (out : s.regs.get? .x21 = some l.packet.base)
    (before : previous l s f) :
    let t := setupField l base s f
    let tr := fieldSetupTrace linked l base s f
    BodyReplay linked base stop s tr t ∧
      t.regs.get? .PC = some (sitePC linked base (fieldTransfer f).site) ∧
      t.regs.get? .x10 = some (f.dst l) ∧ t.regs.get? .x11 = some (f.src l) ∧
      t.regs.get? .x12 = some f.count ∧ Filling s t := by
  cases f with
  | clearIV =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := clearIV_path region start head
    exact ⟨run,pc,dst,
      by simpa [Field.src,Field.offset] using src,len,keep⟩
  | nonce =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := nonce_path region start before head
    exact ⟨run,pc,by rw [BitVec.add_assoc] at dst; exact dst,
      src,len,keep⟩
  | sender =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := sender_path region start head
    exact ⟨run,pc,dst.trans before,
      src,len,keep⟩
  | signature =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := signature_path region start before head
    exact ⟨run,pc,by rw [BitVec.add_assoc] at dst; exact dst,
      src,len,keep⟩
  | ephemeral =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := ephemeral_path region start head
    exact ⟨run,pc,dst.trans before,
      src,len,keep⟩
  | idNonce =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := idNonce_path region start head
    exact ⟨run,pc,dst.trans before,
      src,len,keep⟩
  | wireIV =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := wireIV_path region start out head
    exact ⟨run,pc,dst,
      by simpa [Field.src,Field.offset] using src,len,keep⟩

end Discv5.PacketEncode.RISCV64
