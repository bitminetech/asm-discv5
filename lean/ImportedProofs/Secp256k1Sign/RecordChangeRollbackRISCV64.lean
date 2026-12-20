import ImportedProofs.Secp256k1Sign.RecordChangeTransaction
import ImportedProofs.Secp256k1Sign.RecordChangeCopyRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Baseline (Address)
open Discv5.Copy.RISCV64
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {p : Placement} {base : Address} {s t u : Machine} {tr : List Access} {root : Address}

def Copied (p : Placement) (base : Address) (s t : Machine) (tr : List Access) : Prop :=
  Discv5.Copy.RISCV64.Call base s t tr ∧ tr.length = 10810 ∧
    Transfer p.physical (virtualMemory p s) (virtualMemory p t) (pointer s) (sourcePointer s)

theorem copy_run (entry : Entry p base s) (length : (count s).toNat = 1544) :
    ∃ t tr, Copied p base s t tr := by
  obtain ⟨t,tr,run,len⟩ := (_root_.RISCV64.discv5_copy.equal.termination p base s entry).1
  change tr.length = 7 * (count s).toNat + 2 at len
  rw [length] at len
  exact ⟨t,tr,run,len,copy_completed entry run length⟩

theorem copy_pair (left : Entry p base s) (right : Entry p base u)
    (same : SamePublic s u) (length : (count s).toNat = 1544)
    (other : (count u).toNat = 1544) :
    ∃ t v tr, Copied p base s t tr ∧ Copied p base u v tr := by
  obtain ⟨t,one,first⟩ := copy_run left length
  obtain ⟨v,two,second⟩ := copy_run right other
  have eq := (_root_.RISCV64.discv5_copy.equal.publicTrace p base s u t v one two
    left right same first.1 second.1).1
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

theorem Copied.rollback {x : Input} {req : Request} {sk : Vector UInt8 32}
    {key : Fn} {before : StateBytes} (used : Nat)
    (copy : Copied p base s t tr)
    (dst : (pointer s) = root + 496)
    (unique : ∀ i < 2096, ∀ j < 2096,
      p.physical (root + BitVec.ofNat 64 i) = p.physical (root + BitVec.ofNat 64 j) → i = j)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (reject : Rejection x req sk before (window (virtualMemory p s) (sourcePointer s))
      (window (virtualMemory p s) root)) :
    Outcome x req sk key before (window (virtualMemory p t) root) used none := by
  have transfer := copy.2.2
  rw [dst] at transfer
  exact reject.finish ordered val (transfer.restore unique)

end Discv5.RecordChange.RISCV64
