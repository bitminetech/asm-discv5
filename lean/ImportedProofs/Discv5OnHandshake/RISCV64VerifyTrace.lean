import ImportedProofs.Discv5OnHandshake.RISCV64SignatureReports
import ImportedProofs.Discv5OnHandshake.RISCV64Comparability

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {e f : Event}


open Discv5.IDVerify.RISCV64 (ObservedInvocation ReportedInvocation)

/-- A second annotation of the very same physical signature invocation. -/
def Reports (k : IDVerify.RISCV64.LinkLayout) (s t : Machine) (e : Event)
    (trace : List Crypto.RISCV64.Access) (steps : Nat) : Prop :=
  ∃ (x : IDVerify.RISCV64.Invocation k) (z : CPU)
    (run : ObservedInvocation x.layout x.ordinary k (fun _ => none) 0 x.entered t x.cpu z)
    (xs : List Crypto.RISCV64.Access) (n : Nat),
    x.entered = s ∧ e = .verify xs n ∧ ReportedInvocation run xs n ∧
    ReportedInvocation run trace steps ∧ x.Scheduled (fun _ => none) 0 trace steps t z

theorem verify_trace (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .verify) s s')
    (first : Audit c i (.child .verify) s e t) (second : Audit c' j (.child .verify) s' f t') :
    ∃ trace steps, Reports c.signature s t e trace steps ∧ Reports c'.signature s' t' f trace steps := by
  cases first with
  | verify x call _ _ _ _ reached args input start _ path _ _ =>
  cases second with
  | verify y call' _ _ _ _ reached' args' input' start' _ path' _ _ =>
    have da := Classical.choice a.decoded
    have db := Classical.choice b.decoded
    have v := same.visible
    clear * - x y call call' reached args args' input input' start start' path path' da db v same reached'
    revert y args' input' start' path'
    rw [← same.deployment.signature]
    intro y args' input' start' path'
    cases Option.some.inj (reached.found.symm.trans (v.selected.trans reached'.found))
    cases Option.some.inj (reached.resolved.symm.trans ((v.resolve_eq da db).trans reached'.resolved))
    obtain ⟨left,lr⟩ := path.1
    obtain ⟨right,rr⟩ := path'.1
    obtain ⟨tr,n,p1,p2,one,two,_⟩ := IDVerify.RISCV64.same_run_reports x y start.symm start'.symm
      call call' args args' input input' (v.peer _ _ reached) (v.challenge _ reached.found)
      (v.ephemeral_bytes da db _ _) (v.signature da db _ _) v.recipient
      left right
    exact ⟨tr,n,⟨x,_,left,_,_,start,rfl,lr,p1,one⟩,⟨y,_,right,_,_,start',rfl,rr,p2,two⟩⟩

end Discv5.OnHandshake.RISCV64
