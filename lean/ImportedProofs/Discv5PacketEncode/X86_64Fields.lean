import ImportedProofs.Discv5PacketEncode.X86_64Operands
import Proofs.Discv5PacketEncodeX86_64Resume
import ImportedProofs.Discv5PacketEncode.Field

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Cpu} {targets : Children} {calls : CallWords}

def fieldSite : Field → Site
  | .clearIV => 41
  | .nonce => 52
  | .sender => 66
  | .signature => 73
  | .ephemeral => 77
  | .idNonce => 87
  | .wireIV => 118

def fieldTransfer : Field → Transfer
  | .clearIV => .copyIv
  | .nonce => .copyNonce
  | .sender => .copySource
  | .signature => .copySignature
  | .ephemeral => .copyKey
  | .idNonce => .copyIdNonce
  | .wireIV => .copyIvOut

def previous (l : Layout) (s : Cpu) : Field → Prop
  | .clearIV => True
  | .nonce => s.regs.rax = l.head + 574#64
  | .sender => s.regs.rdi = l.head + 591#64
  | .signature => s.regs.rax = l.head + 623#64
  | .ephemeral => s.regs.rax = l.head + 689#64
  | .idNonce => s.regs.rdi = l.head + 591#64
  | .wireIV => True

def setupField (s : Cpu) : Field → Cpu
  | .clearIV => clearIVArgs s
  | .nonce => nonceArgs s
  | .sender => senderArgs s
  | .signature => signatureArgs s
  | .ephemeral => ephemeralArgs s
  | .idNonce => idNonceArgs s
  | .wireIV => wireIVArgs s

def fieldSetupTrace (s : Cpu) : Field → List (Cpu × Instr)
  | .clearIV => clearIVTrace s
  | .nonce => nonceTrace s
  | .sender => senderTrace s
  | .signature => signatureTrace s
  | .ephemeral => ephemeralTrace s
  | .idNonce => idNonceTrace s
  | .wireIV => wireIVTrace s

theorem field_path {base : Val} (f : Field)
    (rel : Relocations base targets calls) (start : Cursor base calls (fieldSite f) s)
    (head : s.regs.rbx = l.head) (out : s.regs.r14 = l.packet.base)
    (before : previous l s f) :
    let t := setupField s f
    let tr := fieldSetupTrace s f
    Path base s tr t ∧ Cursor base calls (fieldTransfer f).site t ∧
      t.regs.rdi = f.dst l ∧ t.regs.rsi = f.src l ∧
      t.regs.rdx = f.count ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  cases f with
  | clearIV =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := clearIV_path rel start
    exact ⟨run,pc,by rw [head] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | nonce =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := nonce_path rel start
    exact ⟨run,pc,by unfold previous at before; rw [before,BitVec.add_assoc] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | sender =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := sender_path rel start
    exact ⟨run,pc,by unfold previous at before; rw [before] at dst; exact dst,
      by rw [head] at src; exact src,len,keep⟩
  | signature =>
    obtain ⟨run,pc,dst,src,len,keep⟩ := signature_path rel start
    exact ⟨run,pc,by unfold previous at before; rw [before,BitVec.add_assoc] at dst; exact dst,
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

end Discv5.PacketEncode.X86_64
