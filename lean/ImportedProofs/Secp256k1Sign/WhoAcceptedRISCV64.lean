import ImportedProofs.Secp256k1Sign.WhoBadPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoQuietRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (NativeEffects projectedCPU projectedMemory projected_permissions_rwx
    projected_read projected_reg)
open Discv5.Random.RISCV64 (ExactRun Boundary ticks run_wrapper_fixed)
open Discv5.SendMessage.RISCV64 (Scheduled scheduled_steps)
open Discv5.PacketEncode.RISCV64 (translation)

open Discv5.Init.RISCV64.KeyCall (CallIn Environment Return fullStack outputArea)
open Discv5.PacketEncode (SameBytes)

variable {j : Nat} {a : DrawSpace} {link : Hash.RISCV64.LinkedImage} {tr : List Access}
    {y v w : RegisterMachine}
attribute [local irreducible] keyContext publicKey ephemeral

open Discv5.RecordChange.RISCV64 (StackSaved)
variable {pt : Vector UInt8 33}

structure Accepted (r : Runtime layout ordinary) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (m : RegisterMachine) (s : CPU) : Prop where
  key : publicKey (ephemeral i) = some pt
  active : Active r.initial i j s
  pos : s.pc = r.initial.pc + 110
  valid : i.layout.Valid i.send
  wait : waiting i = some j
  inputs : Ready i j pt s.mem
  used : Consumed i s.mem
  queue : SameBytes i.mem s.mem i.layout.actions
  saved : StackSaved r.initial s
  running : Running r m s

def testedKey (s t : CPU) := {t with pc := s.pc + 110}

theorem KeyRun.accept {ev out last} (h : KeyRun r p a link i j ev out last)
    (o : AnswerEntry r p a link i j) (ok : publicKey (ephemeral i) = some pt) :
    Accepted r i j pt last (testedKey r.initial out.1) := by
  have checked := h.result.1
  have endState : afterKeyTest r i out.1 = testedKey r.initial out.1 := by
    rw [afterKeyTest,ok];rfl
  have saved := h.saved
  have running := checked.running
  rw [endState] at saved running
  have valid : i.layout.Valid i.send := by
    cases h with
    | done ready _ _ _ => exact ready.draw.start.valid
  have active := checked.active
  exact ⟨ok,⟨active.stack,active.slot,active.state,active.challenge,active.work⟩,
    rfl,valid,o.wait,(checked.selected.2.1 pt ok).2,checked.selected.1,checked.actions,saved,running⟩

end Discv5.OnWhoareyou.RISCV64
