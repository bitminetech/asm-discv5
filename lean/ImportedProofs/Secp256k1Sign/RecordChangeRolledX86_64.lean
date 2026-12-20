import ImportedProofs.Secp256k1Sign.RecordChangeExitX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute

open Discv5.RecordBuild.Change

variable {s t v : Cpu} {live : Address → Prop}


open Discv5.RecordBuild (Input)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)


open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {key : Fn} {r : Cpu}
    {g : Grants}

structure RolledBack (s t v : Cpu) (live : Address → Prop)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn) (used : Nat) : Prop where
  exit : SafeExit s v
  kept : Retained live t.mem.read (returnedState v).mem.read
  post : Outcome x req sk key (window s.mem.read (rootPtr s))
    (window (returnedState v).mem.read (rootPtr s)) used none

theorem Recovery.Restored.rollback {snapshot tr} (used : Nat)
    (loan : StackLoan g s live)
    (save : Saved s t snapshot)
    (prior : Retained live t.mem.read r.mem.read)
    (bad : Recovery.Failed s r x req sk)
    (grant : Recovery.Grant g s.rip r)
    (run : Recovery.Restored s.rip r v tr)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t v live x req sk key used := by
  obtain ⟨last,frame⟩ := run.retains bad grant loan.off loan.push
  have kept := prior.trans frame
  have endState := last.returned loan save kept
  have post := run.finish (used := used) ordered val (fun _ _ => rfl) bad.bad
  rw [bad.state] at post
  refine ⟨endState,?_,?_⟩
  · rw [endState.memory];exact kept
  · rw [endState.memory]
    exact post

end Discv5.RecordChange.X86_64
