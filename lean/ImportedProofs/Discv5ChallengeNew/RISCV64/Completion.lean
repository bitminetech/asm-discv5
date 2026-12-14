import ImportedProofs.Discv5ChallengeNew.RISCV64.Safety
import ImportedProofs.Discv5ChallengeNew.RISCV64.NativeOutput

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Random.RISCV64 (entered entry_registers outputRegion wrapperRegion shaAddress)
open Discv5.MessageDecrypt.RISCV64 (childView restoreRights)

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}


variable {plan' : Timeline layout ordinary} {initial' out' : RegisterMachine}
  {final final' : CPU} {code' : List instruction}

/-- Only Sail retirements and the first arrival at the caller's return PC
define a completed native invocation. No functional or trace postcondition
is part of this predicate. -/
structure CompletedCall (plan : Timeline layout ordinary) (s : CPU)
    (initial out : RegisterMachine) (code : List instruction) : Prop where
  actual : Actual plan (s.reg 1) 0 initial code out
  returned : out.regs.get? .PC = some (s.reg 1)

theorem FullRun.complete (r : FullRun plan p copy store linked s initial out code t) :
    CompletedCall plan s initial out code :=
  ⟨r.execution.native, r.halt⟩

theorem CompletedCall.recovers (ctx : Context layout ordinary p copy store linked s initial)
    (run : CompletedCall plan s initial out code) :
    ∃ t, FullRun plan p copy store linked s initial out code t := by
  obtain ⟨n, trace, t, full⟩ := full_run ctx plan
  obtain ⟨rfl, rfl⟩ := full_unique full run.actual run.returned
  exact ⟨_, full⟩

theorem CompletedCall.bounded (ctx : Context layout ordinary p copy store linked s initial)
    (run : Actual plan (s.reg 1) 0 initial code out) : code.length ≤ budget := by
  obtain ⟨n, trace, t, full⟩ := full_run ctx plan
  rcases Nat.le_total code.length trace.length with le | le
  · exact le.trans full.bound
  · have eq := (Actual.maximal (plan := plan) (start := 0) full.execution.native full.halt run le).1
    rw [← eq]
    exact full.bound

def Observed (plan : Timeline layout ordinary) (p : Placement) (copy : CopyMap)
    (store : Discv5.StoreBE.RISCV64.Placement) (linked : LinkedImage) (s : CPU)
    (initial out : RegisterMachine) (code : List instruction) (obs : Observation) : Prop :=
  ∃ t, ∃ r : Recording plan p copy store linked s initial out code t, obs = r.observation

theorem CompletedCall.observed (ctx : Context layout ordinary p copy store linked s initial)
    (run : CompletedCall plan s initial out code) :
    ∃ obs, Observed plan p copy store linked s initial out code obs := by
  obtain ⟨t, full⟩ := run.recovers ctx
  obtain ⟨r⟩ := full.record
  exact ⟨_, _, r, rfl⟩

theorem observed_public {u v : Observation}
    (ctx : Context layout ordinary p copy store linked s initial)
    (ctx' : Context layout ordinary p copy store linked t initial')
    (same : SamePublic s t)
    (left : Observed plan p copy store linked s initial out code u)
    (right : Observed plan' p copy store linked t initial' out' code' v) :
    u = v ∧ code.length = code'.length := by
  obtain ⟨_, a, rfl⟩ := left
  obtain ⟨_, b, rfl⟩ := right
  have eq := a.public ctx.entry ctx'.entry same b
  exact ⟨eq, by rw [a.length, b.length, eq]⟩

open Discv5.RISCV64.LinuxRAM (mappedBytes)

def Disclosed (p : Placement) (m n a b : RegisterMachine) : Prop :=
  (∀ i : Fin 32, (view p a).byteAt (challenge m + BitVec.ofNat 64 i.val) =
    (view p b).byteAt (challenge n + BitVec.ofNat 64 i.val)) ∧
  (∀ i : Fin 32, (view p a).byteAt (challenge m + 32#64 + BitVec.ofNat 64 i.val) =
    (view p b).byteAt (challenge n + 32#64 + BitVec.ofNat 64 i.val)) ∧
  mappedBytes (view p a) (sentAddress m) 8 = mappedBytes (view p b) (sentAddress n) 8 ∧
  (∀ i < 63, (view p a).byteAt (clearAddress m + BitVec.ofNat 64 i) =
    (view p b).byteAt (clearAddress n + BitVec.ofNat 64 i)) ∧
  mappedBytes (view p a) (counterAddress p m) 8 = mappedBytes (view p b) (counterAddress p n) 8

theorem outputs_agree (same : SameDisclosedFields (input p initial) (input p initial'))
    (left : functional p initial out) (right : functional p initial' out') :
    Disclosed p initial initial' out out' := by
  unfold functional at left right
  dsimp only at left right
  rw [reference_disclosure same] at left
  have len : (reference (input p initial')).clear.length = 63 := clearBytes_length _ _ _ _
  obtain ⟨sender, endpoint, sent, clear, count⟩ := left
  obtain ⟨sender', endpoint', sent', clear', count'⟩ := right
  exact ⟨fun i => (sender i).trans (sender' i).symm,
    fun i => (endpoint i).trans (endpoint' i).symm, sent.trans sent'.symm,
    fun i hi => (clear i (by rw [len]; exact hi)).trans (clear' i (by rw [len]; exact hi)).symm,
    count.trans count'.symm⟩

end Discv5.ChallengeNew.RISCV64
