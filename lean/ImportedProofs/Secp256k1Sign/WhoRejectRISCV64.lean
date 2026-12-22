import ImportedProofs.Secp256k1Sign.WhoKdfRISCV64
import ImportedProofs.Secp256k1Sign.WhoInvalidRISCV64
import ImportedProofs.Secp256k1Sign.WhoStop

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

open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI finish_frame)

variable {ev : KeyTrace} {out : CPU × RegisterMachine} {last final : RegisterMachine}


attribute [local irreducible] DeriveKeys.reference IDSign.reference
variable {pt : Vector UInt8 33} {path : Route} {tick : Nat}

structure Stopped (r : Runtime layout ordinary) (tick : Nat) (i : Input) (path : Route) (t : CPU) (m n : RegisterMachine) : Prop where
  position : t.pc = r.initial.pc + 510
  branch : route i = path
  correct : ∀ code, Correct i code (exitState t).mem
  abi : WrapperReturnABI r.initial (exitState t)
  executed : r.localRun tick m t .exit n
  done : Running r n (exitState t)

theorem Intact.reject (h : Intact r.initial i t) (active : Active r.initial i j t)
    (ip : t.pc = r.initial.pc + 510) (used : Consumed i t.mem)
    (wait : waiting i = some j) (bad : Rejected i ⟨j,waiting_bound wait⟩ path)
    (live : Running r m t) (ret : ExitAccess r)
    (even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1) :
    ∃ n, Stopped r tick i path t m n := by
  obtain ⟨branch,ref⟩ := bad.effects wait
  have saved : RecordChange.RISCV64.StackSaved r.initial t :=
    ⟨fun b hb => h.saved _ ⟨b,hb,rfl⟩,live.gp,live.tp⟩
  obtain ⟨abi,mem⟩ := finish_frame saved active.stack even
  obtain ⟨n,run,done⟩ := live.finish tick ip active.stack ret
  refine ⟨n,ip,branch,?_,abi,run,done⟩
  intro code
  rw [mem]
  exact used.correct (j := ⟨j,waiting_bound wait⟩) h.valid wait h.queue ref

theorem AfterDerive.reject (h : AfterDerive r.initial i j pt t)
    (bad : DeriveKeys.reference (derivation i j) = none)
    (live : Running r m t) (ret : ExitAccess r)
    (even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1) :
    ∃ n, Stopped r 60 i .badDerivation t m n := by
  have ip := h.pc
  rw [bad] at ip
  exact h.kept.reject h.active ip h.used h.wait (.derivationFailed h.key bad) live ret even

end Discv5.OnWhoareyou.RISCV64
