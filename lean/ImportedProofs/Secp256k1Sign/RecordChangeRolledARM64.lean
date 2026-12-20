import ImportedProofs.Secp256k1Sign.RecordChangeExitARM64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveARM64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishARM64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded

open Discv5.RecordBuild.Change

variable {s t v : State} {live : Address → Prop}


open Discv5.RecordBuild (Input)



open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {key : Fn} {r : State}


structure RolledBack (s t v : State) (live : Address → Prop)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn) (used : Nat) : Prop where
  exit : SafeExit s v x req sk
  kept : Retained live t.mem.read8 (returnedState v).mem.read8
  post : Outcome x req sk key (window s.mem.read8 (rootPtr s))
    (window (returnedState v).mem.read8 (rootPtr s)) used none

theorem Recovery.Restored.rollback {snapshot tr} (used : Nat)
    (loan : StackLoan s live)
    (save : Saved s t snapshot)
    (prior : Retained live t.mem.read8 r.mem.read8)
    (bad : Recovery.Failed s r x req sk)
    (grant : Recovery.Grant s.pc r)
    (run : Recovery.Restored s.pc r v tr)
    (reads : CanLeave s r)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t v live x req sk key used := by
  obtain ⟨last,frame⟩ := run.retains bad grant loan.off
  have kept := prior.trans frame
  have entry := ready grant
  have read := copy_reads (entry.entry grant) run.1.1
  rw [entry.memory] at read
  have endState := last.returned (x := x) (req := req) (sk := sk) loan save (fun i => read _ _ (reads i)) kept
  have post := run.finish (used := used) ordered val (fun _ _ => rfl) bad.bad
  rw [bad.state] at post
  refine ⟨endState,?_,?_⟩
  · rw [endState.memory];exact kept
  · rw [endState.memory]
    exact post

end Discv5.RecordChange.ARM64
