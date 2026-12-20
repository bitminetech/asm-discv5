import ImportedProofs.Secp256k1Sign.RecordHashRunRISCV64
import ImportedProofs.Secp256k1Sign.HashCallRISCV64
import Proofs.Discv5IDVerifyRISCV64HashPermissions

namespace Discv5.RecordBuild.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView hashPeer peerWindow peerWindow_length
  hashSetupSteps hashScheduleAt peerWindow_one)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite nativeObservation)
open Discv5.Hash.RISCV64 (LinkedImage HashNativeRun HashSchedule SameHashPublic hashMessage restoreBlock
  hash_observations_public keccak_public wrappedAddress KeccakVirtualCall destination)
open Discv5.IDSign.RISCV64 (hashImage)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

theorem hash_target (l : LinkLayout) :
    linkedAddress l + relative l .digest = wrappedAddress (hashImage l) := by
  cases l <;> rfl

def keccakSteps (s : CPU) :=
  (Crypto.Keccak256.RISCV64.callCode Crypto.Keccak256.RISCV64.body (hashMessage s).bytes).length

theorem keccakSteps_actual {linked : LinkedImage} {s : CPU} {k : KeccakVirtualCall (destination linked .keccak)}
    (msg : k.message = hashMessage s) : k.code.length = keccakSteps s := by
  rw [KeccakVirtualCall.code,msg];rfl

theorem keccakSteps_public {s t : CPU} (same : SameHashPublic s t) : keccakSteps s = keccakSteps t := by
  simp only [keccakSteps,Crypto.Keccak256.RISCV64.callCode,same.size]

def hashTicks (linked : LinkedImage) (s : CPU) :=
  hashSetupSteps linked s + keccakSteps s + (restoreBlock linked).length + 1

variable {layout : TranslatedMemory} {ordinary : Addr → Prop}

/-- Keccak returns directly into the restore block. The SHA-only jump does
    not consume a peer slot on the record path. -/
def keccakSchedule (linked : LinkedImage) (s : CPU)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) : HashSchedule layout ordinary linked s :=
  let resume := tick + hashSetupSteps linked s + keccakSteps s
  {hashScheduleAt linked s env tick with finish := {
    resume := none
    restore := peerWindow env resume (restoreBlock linked).length
    restoreLength := peerWindow_length ..
    ret := env (resume + (restoreBlock linked).length) }}

private theorem shifted {α : Type} (env : Nat → α) (start n : Nat) :
    peerWindow (fun i => env (start + i)) 0 n = peerWindow env start n := by
  unfold peerWindow
  rw [List.range'_eq_map_range,List.range'_eq_map_range]
  simp [List.map_map,Function.comp_def]

private theorem joinWindows {α : Type} {env : Nat → α} {tick first next second : Nat}
    (follows : next = tick + first) :
    peerWindow env tick first ++ peerWindow env next second = peerWindow env tick (first + second) :=
  follows ▸ Discv5.IDVerify.RISCV64.peerWindow_append env tick first second

theorem keccak_contiguous (linked : LinkedImage) (s : CPU)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    let plan := keccakSchedule linked s env tick
    plan.setup.prologue ++ [plan.setup.enterCopy] ++ plan.setup.copy ++ plan.setup.args ++
      [plan.setup.selector] ++ [plan.setup.enterDigest] ++ peerWindow plan.keccak 0 (keccakSteps s) ++
      plan.finish.restore ++ [plan.finish.ret] = peerWindow env tick (hashTicks linked s) := by
  simp only [keccakSchedule,hashScheduleAt,hashTicks,hashSetupSteps,shifted,← peerWindow_one env]
  repeat rw [joinWindows]
  all_goals first | congr 1; omega | omega

noncomputable def scopedKeccak (linked : LinkedImage) (child : CPU)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :=
  keccakSchedule linked (hashCallView layout child child)
    (fun i => (env i).map (hashPeer child)) tick

theorem keccak_public_runs {other : TranslatedMemory} {ordinary' : Addr → Prop}
    {linked : LinkedImage} {s t : CPU}
    {one : HashSchedule layout ordinary linked s} {two : HashSchedule other ordinary' linked t}
    {m n first second : RegisterMachine} {xs ys : List Access}
    (same : SameHashPublic s t) (keccak : s.reg 13 = 1)
    (a : HashNativeRun layout ordinary linked s one m xs first)
    (b : HashNativeRun other ordinary' linked t two n ys second) : xs = ys := by
  cases a with
  | performed _ digest ready _ =>
    cases b with
    | performed _ otherRun right _ =>
      apply hash_observations_public same
      cases digest with
      | sha sel => rw [keccak] at sel;contradiction
      | keccak k rejected message _ _ event _ =>
        cases otherRun with
        | sha sel => exact False.elim (rejected (same.select.mpr sel))
        | keccak other _ otherMessage _ _ otherEvent _ =>
          rw [event,otherEvent]
          exact congrArg (fun trace => trace.flatMap nativeObservation)
            (keccak_public same ready right rfl rfl message otherMessage)

end Discv5.RecordBuild.RISCV64
