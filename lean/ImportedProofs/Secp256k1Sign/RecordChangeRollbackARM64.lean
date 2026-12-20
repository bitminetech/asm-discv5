import ImportedProofs.Secp256k1Sign.RecordChangeTransaction
import ImportedProofs.Secp256k1Sign.RecordChangeCopyARM64

namespace Discv5.RecordChange.ARM64

open Arm64
open Discv5.Baseline (Address)
open Discv5.Copy.ARM64
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u : State} {tr : List Observation} {root : Address}

def Copied (s t : State) (tr : List Observation) : Prop :=
  Completed s t tr ∧ tr.length = 1162 ∧
    Transfer id s.mem.read8 t.mem.read8 (destination s) (source s)

theorem copy_run (entry : Entry s) (length : size s = 1544) :
    ∃ t tr, Copied s t tr := by
  obtain ⟨t,tr,run,_,len,_⟩ := (_root_.ARM64.discv5_copy.equal.termination s entry)
  rw [length] at len
  exact ⟨t,tr,run,len,copy_completed entry run length⟩

theorem copy_pair (left : Entry s) (right : Entry u)
    (same : PublicEq s u) (length : size s = 1544)
    (other : size u = 1544) :
    ∃ t v tr, Copied s t tr ∧ Copied u v tr := by
  obtain ⟨t,one,first⟩ := copy_run left length
  obtain ⟨v,two,second⟩ := copy_run right other
  have eq := (_root_.ARM64.discv5_copy.equal.publicTrace s u t v one two
    left right same first.1 second.1).1
  exact ⟨t,v,one,first,eq.symm ▸ second⟩

theorem Copied.rollback {x : Input} {req : Request} {sk : Vector UInt8 32}
    {key : Fn} {before : StateBytes} (used : Nat)
    (copy : Copied s t tr)
    (dst : (destination s) = root + 496)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (reject : Rejection x req sk before (window s.mem.read8 (source s))
      (window s.mem.read8 root)) :
    Outcome x req sk key before (window t.mem.read8 root) used none := by
  have transfer := copy.2.2
  rw [dst] at transfer
  exact reject.finish ordered val (transfer.restore (direct_unique root))

end Discv5.RecordChange.ARM64
