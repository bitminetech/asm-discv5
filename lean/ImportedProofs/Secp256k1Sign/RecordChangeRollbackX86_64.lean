import ImportedProofs.Secp256k1Sign.RecordChangeTransaction
import ImportedProofs.Secp256k1Sign.RecordChangeCopyX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.Copy.X86_64
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {g h : Grants} {s t u : Cpu} {tr : List Observation} {root : Address}

def Copied (s t : Cpu) (tr : List Observation) : Prop :=
  Completed s t tr ∧ tr.length = 1548 ∧
    Transfer id s.mem.read t.mem.read s.regs.rdi s.regs.rsi

theorem copy_run (entry : Entry g s) (length : s.regs.rdx.toNat = 1544) :
    ∃ t tr, Copied s t tr := by
  obtain ⟨t,tr,run,_,len⟩ := (_root_.X86_64.discv5_copy.equal.termination g s entry).1
  rw [length] at len
  exact ⟨t,tr,run,len,copy_completed entry run length⟩

theorem copy_pair (left : Entry g s) (right : Entry h u)
    (same : PublicEq s u) (length : s.regs.rdx.toNat = 1544)
    (other : u.regs.rdx.toNat = 1544) :
    ∃ t v tr, Copied s t tr ∧ Copied u v tr := by
  obtain ⟨t,one,first⟩ := copy_run left length
  obtain ⟨v,two,second⟩ := copy_run right other
  have eq := (_root_.X86_64.discv5_copy.equal.publicTrace g h s u t v one two
    left right same first.1 second.1).1
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

theorem Copied.rollback {x : Input} {req : Request} {sk : Vector UInt8 32}
    {key : Fn} {before : StateBytes} (used : Nat)
    (copy : Copied s t tr)
    (dst : s.regs.rdi = root + 496)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (reject : Rejection x req sk before (window s.mem.read s.regs.rsi)
      (window s.mem.read root)) :
    Outcome x req sk key before (window t.mem.read root) used none := by
  have transfer := copy.2.2
  rw [dst] at transfer
  exact reject.finish ordered val (transfer.restore (direct_unique root))

end Discv5.RecordChange.X86_64
