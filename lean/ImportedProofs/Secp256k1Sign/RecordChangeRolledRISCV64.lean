import ImportedProofs.Secp256k1Sign.RecordChangeExitRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild.Change

variable {s t v : CPU} {live : Addr → Prop}


open Discv5.RecordBuild (Input)



open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {key : Fn} {r : CPU}
    {layout : TranslatedMemory} {p : Placement} {m n k out : RegisterMachine}

structure RolledBack (s t v : CPU) (live : Addr → Prop)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn) (used : Nat) : Prop where
  exit : SafeExit s v
  kept : Retained live t.mem.read8 (returnedState v).mem.read8
  post : Outcome x req sk key (window s.mem.read8 (rootPtr s))
    (window (returnedState v).mem.read8 (rootPtr s)) used none

theorem Recovery.Restored.rollback {snapshot tr} (used : Nat)
    (loan : StackLoan layout p s m live)
    (save : Saved p s m n snapshot)
    (prior : Retained live t.mem.read8 r.mem.read8)
    (bad : Recovery.Failed s r x req sk)
    (grant : Recovery.Grant layout p s.pc r k)
    (run : Recovery.Restored p s.pc r k out tr)
    (start : VirtualState layout n t) (mapped : VirtualState layout out v)
    (gp : v.reg 3 = s.reg 3) (tp : v.reg 4 = s.reg 4)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t v live x req sk key used := by
  obtain ⟨last,frame⟩ := run.retains bad grant mapped loan.visible loan.off
  have kept := prior.trans frame
  have endState := last.returned loan save start gp tp kept
  have post := run.finish (used := used) ordered val (fun _ _ => rfl) bad.bad
  rw [bad.state] at post
  refine ⟨endState,?_,?_⟩
  · rw [endState.memory];exact kept
  · rw [endState.memory]
    apply post.move
    intro i hi
    unfold window virtualMemory
    rw [grant.physical]
    exact (mapped.ram _ (loan.save.visible i hi)).symm

end Discv5.RecordChange.RISCV64
