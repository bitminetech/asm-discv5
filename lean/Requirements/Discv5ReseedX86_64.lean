import ImportedProofs.Discv5ReseedX86_64.Spec
import Proofs.Baseline

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (memoryBytes32)

/-- The linked SysV register convention is the same inside all three native
targets, including calls from the Windows platform adapter. The 664-byte
private stack includes the child's return slot. -/
def requirements : Discv5.Baseline.Requirements where
  image := archive.toList
  reference := (∀ s, EthLib.Base.packBytes (Crypto.Reference.sha256 (message s)).2 =
    EthLib.Cryptography.Hash.Sha256.Spec.hash ⟨keyBytes s ++ entropyBytes s⟩) ∧
    ∀ base target branch s out authority before call sha after,
      Entry base target branch s authority → Completed base target branch s out before call sha after → keyOutput s out
  abi := ∀ base target branch s out authority before call sha after,
    Entry base target branch s authority → Completed base target branch s out before call sha after → abi s out
  memorySafety := ∀ base target branch s out authority before call sha after,
    Entry base target branch s authority → Completed base target branch s out before call sha after →
    PreservedOutside s.mem.read out.mem.read (keyRegion s) (privateStack s) ∧
      (∀ e ∈ before ++ call ++ sha ++ after, Authorized authority e)
  termination := (∀ base target branch s authority, Entry base target branch s authority →
      ∃ out before call sha after, Completed base target branch s out before call sha after ∧ abi s out) ∧
    ∀ base target branch s left right lb lc ls la rb rc rs ra,
      Completed base target branch s left lb lc ls la →
      Completed base target branch s right rb rc rs ra →
      (left,lb,lc,ls,la) = (right,rb,rc,rs,ra)
  concurrency := ∀ base target branch s out authority before call sha after,
    Entry base target branch s authority → Completed base target branch s out before call sha after →
    ∀ (env : Environment (scope base target s)) tick initial,
      KeepsBorrowed (scope base target s) s.mem.read initial.read →
      ∃ m, WholeSchedule base target branch s {s with mem := initial} {out with mem := m}
          env tick before call sha after ∧
        KeepsBorrowed (scope base target s) out.mem.read m.read ∧ abi s {out with mem := m} ∧
        keyOutput s {out with mem := m}
  publicTrace := ∀ base target branch s t l r leftAuth rightAuth lb lc ls la rb rc rs ra,
    Entry base target branch s leftAuth → Entry base target branch t rightAuth → PublicInputs s t →
    Completed base target branch s l lb lc ls la → Completed base target branch t r rb rc rs ra →
    lb = rb ∧ lc = rc ∧ ls = rs ∧ la = ra ∧ l.rip = r.rip ∧ l.regs.get .rsp = r.regs.get .rsp
  disclosure := ∀ base target branch s t l r leftAuth rightAuth lb lc ls la rb rc rs ra,
    Entry base target branch s leftAuth → Entry base target branch t rightAuth →
    keyBytes s = keyBytes t → entropyBytes s = entropyBytes t →
    Completed base target branch s l lb lc ls la → Completed base target branch t r rb rc rs ra →
    memoryBytes32 (byteView l.mem) (stateKey s) = memoryBytes32 (byteView r.mem) (stateKey t)
  timing := ∀ (cost : Event → Nat) base target branch s t l r leftAuth rightAuth lb lc ls la rb rc rs ra,
    Entry base target branch s leftAuth → Entry base target branch t rightAuth → PublicInputs s t →
    Completed base target branch s l lb lc ls la → Completed base target branch t r rb rc rs ra →
    modeledTime cost lb lc ls la = modeledTime cost rb rc rs ra
  effects := ∀ base target branch s out authority before call sha after,
    Entry base target branch s authority → Completed base target branch s out before call sha after →
    SerialExecution base target branch s out authority before call sha after ∧ platformState out = platformState s

end Discv5.Reseed.X86_64
