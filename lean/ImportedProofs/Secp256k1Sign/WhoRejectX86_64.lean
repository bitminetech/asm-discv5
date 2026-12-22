import ImportedProofs.Secp256k1Sign.WhoKdfX86_64
import ImportedProofs.Secp256k1Sign.WhoInvalidX86_64
import ImportedProofs.Secp256k1Sign.WhoStop

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read Event Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.SendMessage (Within)
open Discv5.Init.X86_64.KeyCall (Entry CallResources Return budget)

set_option maxHeartbeats 2900000
set_option maxRecDepth 39000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : Cpu} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha : Val} {d : UInt32} {g f auth owner : Authority} {a b : BorrowScope} {tr xs : List Event}


variable {p q : RequestFind.X86_64.Authority} {env : Environment a} {other : Environment b} {tick start : Nat}
variable {ts : List RequestFind.X86_64.Access}


open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.HMACSHA256.X86_64 (returnSlots)
open Discv5.RecordBuild.X86_64 (popTrace)
open Discv5.RecordChange.X86_64 (finish_frame leave_view)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

theorem derived_events (l : LinkLayout) (s : Cpu) (live : s.ms = none) :
    parentTrace (block l (.test .derived)) s =
      [(s.rip,checkStatus,[]),(s.rip + 3,⟨.jcc .ne 404,6⟩,[])] := by
  change parentTrace [checkStatus,⟨.jcc .ne 404,6⟩] s = _
  rw [parentTrace,checkStatus,step_test_reg_reg .q .rax .rax live]
  rfl

theorem signed_events (l : LinkLayout) (s : Cpu) (live : s.ms = none) :
    parentTrace (block l (.test .signed)) s =
      [(s.rip,checkStatus,[]),(s.rip + 3,⟨.jcc .ne 362,6⟩,[])] := by
  change parentTrace [checkStatus,⟨.jcc .ne 362,6⟩] s = _
  rw [parentTrace,checkStatus,step_test_reg_reg .q .rax .rax live]
  rfl


attribute [local irreducible] DeriveKeys.reference IDSign.reference
variable {pt : Vector UInt8 33} {path : Route}

structure Stopped (l : LinkLayout) (s : Cpu) (i : Input) (path : Route) (t : Cpu) : Prop where
  position : t.rip = s.rip + 593
  branch : route i = path
  correct : ∀ code, Correct i code (byteView (execute (block l .exit) t).mem)
  abi : Returned s t (execute (block l .exit) t)
  trace : parentTrace (block l .exit) t = badExit s

theorem Intact.reject (h : Intact s i t) (active : Active s i j t)
    (ip : t.rip = s.rip + 593) (used : Consumed i (byteView t.mem))
    (wait : waiting i = some j) (bad : Rejected i ⟨j,waiting_bound wait⟩ path)
    (start : s.ms = none) (ret : canonical (returnPC s) = true) :
    Stopped l s i path t := by
  obtain ⟨branch,ref⟩ := bad.effects wait
  obtain ⟨abi,mem⟩ := finish_frame h.saved start active.live ret active.stack
  refine ⟨ip,branch,?_,abi,?_⟩
  · intro code
    rw [exit_decoded,mem]
    exact used.correct (j := ⟨j,waiting_bound wait⟩) h.valid wait h.queue ref
  · rw [exit_decoded,leave_view t active.live,ip,active.stack]
    rfl

theorem AfterDerive.reject (h : AfterDerive s i j pt t)
    (bad : DeriveKeys.reference (derivation i j) = none)
    (start : s.ms = none) (ret : canonical (returnPC s) = true) :
    Stopped l s i .badDerivation t := by
  have ip := h.pc
  rw [bad] at ip
  exact h.kept.reject h.active ip h.used h.wait (.derivationFailed h.key bad) start ret

end Discv5.OnWhoareyou.X86_64
