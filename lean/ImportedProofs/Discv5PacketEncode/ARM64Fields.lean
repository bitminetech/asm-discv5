import ImportedProofs.Discv5PacketEncode.ARM64Operands
import Proofs.Discv5PacketEncodeARM64Resume
import ImportedProofs.Discv5PacketEncode.Field

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Bucket.ARM64 (pushed continuation slot stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : State} {targets : Children} {calls : CallWords}

def fieldSite : Field → Site
  | .clearIV => 43
  | .nonce => 56
  | .sender => 65
  | .signature => 74
  | .ephemeral => 77
  | .idNonce => 86
  | .wireIV => 120

def fieldTransfer : Field → Transfer
  | .clearIV => .copyIv
  | .nonce => .copyNonce
  | .sender => .copySource
  | .signature => .copySignature
  | .ephemeral => .copyKey
  | .idNonce => .copyIdNonce
  | .wireIV => .copyIvOut

def previous (l : Layout) (s : State) : Field → Prop
  | .clearIV => True
  | .nonce => s.readReg64 .x0 = l.head + 577#64
  | .sender => s.readReg64 .x0 = l.head + 591#64
  | .signature => s.readReg64 .x0 = l.head + 625#64
  | .ephemeral => s.readReg64 .x0 = l.head + 689#64
  | .idNonce => s.readReg64 .x0 = l.head + 591#64
  | .wireIV => True

def setupField (s : State) : Field → State
  | .clearIV => clearIVArgs s
  | .nonce => nonceArgs s
  | .sender => senderArgs s
  | .signature => signatureArgs s
  | .ephemeral => ephemeralArgs s
  | .idNonce => idNonceArgs s
  | .wireIV => wireIVArgs s

def fieldSetupTrace (s : State) : Field → List (State × Instr)
  | .clearIV => clearIVTrace s
  | .nonce => nonceTrace s
  | .sender => senderTrace s
  | .signature => signatureTrace s
  | .ephemeral => ephemeralTrace s
  | .idNonce => idNonceTrace s
  | .wireIV => wireIVTrace s

theorem field_path {base : Addr} (f : Field)
    (rel : Relocations base targets calls) (start : Cursor base calls (fieldSite f) s)
    (head : s.readReg64 (.gpr 19) = l.head) (out : s.readReg64 (.gpr 23) = l.packet.base)
    (before : previous l s f) :
    let t := setupField s f
    let tr := fieldSetupTrace s f
    Path base calls s tr t ∧ Cursor base calls (fieldTransfer f).site t ∧
      t.readReg64 .x0 = f.dst l ∧ t.readReg64 .x1 = f.src l ∧
      t.readReg64 .x2 = f.count ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  cases f with
  | clearIV =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := clearIV_path rel start
    exact ⟨run,pc,by rw [head] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | nonce =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := nonce_path rel start
    exact ⟨run,pc,by unfold previous at before; rw [before] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | sender =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := sender_path rel start
    exact ⟨run,pc,by unfold previous at before; rw [before] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | signature =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := signature_path rel start
    exact ⟨run,pc,by unfold previous at before; rw [before] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | ephemeral =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := ephemeral_path rel start
    exact ⟨run,pc,by unfold previous at before; rw [before] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | idNonce =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := idNonce_path rel start
    exact ⟨run,pc,by unfold previous at before; rw [before] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | wireIV =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := wireIV_path rel start
    exact ⟨run,pc,by rw [out] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩

end Discv5.PacketEncode.ARM64
