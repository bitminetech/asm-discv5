import ImportedProofs.Secp256k1Sign.WhoInvalidRISCV64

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

variable {other : TranslatedMemory} {memory : Addr → Prop} {d : Runtime other memory}
    {q : Placement} {b : DrawSpace} {m' n' z' y' v' w' : RegisterMachine}

theorem AnswerEntry.invalid_pair (left : AnswerEntry r p a link i j) (right : AnswerEntry d q b link k j)
    (same : Common r d) (pub : ControlPublic i k) (bad : publicKey (ephemeral i) = none) :
    ∃ trace out last final out' last' final', KeyRun r p a link i j trace out last ∧
      KeyRun d q b link k j trace out' last' ∧
      Invalid r i out last final ∧ Invalid d k out' last' final' ∧
      badEvents r trace out.1 = badEvents d trace out'.1 := by
  obtain ⟨trace,out,last,out',last',h,g,_,_⟩ := left.pair right same pub
  have bad' : publicKey (ephemeral k) = none := by
    have eq := pub.drawn j left.wait
    rw [bad] at eq
    cases r : publicKey (ephemeral k) with
    | none => rfl
    | some _ => rw [r] at eq; contradiction
  obtain ⟨final,one⟩ := h.invalid left bad
  obtain ⟨final',two⟩ := g.invalid right bad'
  exact ⟨trace,out,last,final,out',last',final',h,g,one,two,h.bad_same g same⟩

end Discv5.OnWhoareyou.RISCV64
