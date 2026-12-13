import Proofs.Discv5IDVerifyRISCV64CopiesRun
import Proofs.Discv5IDVerifyRISCV64Hash

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)
open Discv5.Hash.RISCV64
  (HashSchedule LinkedImage hashMessage prefixBlock digestArgsBlock restoreBlock)

def peerWindow {α : Type} (env : Nat → α) (tick count : Nat) : List α :=
  (List.range' tick count).map env

@[simp] theorem peerWindow_length {α : Type} (env : Nat → α) (tick count : Nat) :
    (peerWindow env tick count).length = count := by
  simp [peerWindow]

theorem peerWindow_append {α : Type} (env : Nat → α) (tick first second : Nat) :
    peerWindow env tick first ++ peerWindow env (tick + first) second =
      peerWindow env tick (first + second) := by
  rw [peerWindow, peerWindow, ← List.map_append, List.range'_append_1]
  rfl

private theorem peerWindow_join {α : Type} {env : Nat → α} {tick first next second : Nat}
    (follows : next = tick + first) :
    peerWindow env tick first ++ peerWindow env next second = peerWindow env tick (first + second) :=
  follows ▸ peerWindow_append env tick first second

@[simp] theorem peerWindow_one {α : Type} (env : Nat → α) (tick : Nat) :
    peerWindow env tick 1 = [env tick] := rfl

def CopyEdge.steps (copy : CopyEdge) (linked : LinkLayout) : Nat :=
  (copy.edge.arguments linked).length + 1 + (7 * copy.size + 2)

def CopyEdge.scheduleOffset (copy : CopyEdge) (linked : LinkLayout) : Nat :=
  (entryPrefix linked).length + match copy with
    | .domain => 0
    | .challenge => (CopyEdge.domain).steps linked
    | .ephemeral => (CopyEdge.domain).steps linked + (CopyEdge.challenge).steps linked
    | .destination => (CopyEdge.domain).steps linked + (CopyEdge.challenge).steps linked + (CopyEdge.ephemeral).steps linked

def CopyEdge.peersAt {layout : TranslatedMemory} {ordinary : Addr → Prop} (copy : CopyEdge)
    (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    CopyPeers layout ordinary linked copy :=
  let start := tick + copy.scheduleOffset linked
  let branch := start + (copy.edge.arguments linked).length
  ⟨peerWindow env start (copy.edge.arguments linked).length, peerWindow_length ..,
    env branch, peerWindow env (branch + 1) (7 * copy.size + 2), peerWindow_length ..⟩

theorem CopyEdge.peersAt_contiguous {layout : TranslatedMemory} {ordinary : Addr → Prop} (copy : CopyEdge)
    (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    let peers := copy.peersAt linked env tick
    peers.arguments ++ [peers.branch] ++ peers.body =
      peerWindow env (tick + copy.scheduleOffset linked) (copy.steps linked) := by
  simp only [CopyEdge.peersAt, CopyEdge.steps]
  rw [← peerWindow_one env, peerWindow_append]
  apply peerWindow_join
  omega

def digestArgumentsTick (linked : LinkLayout) (tick : Nat) : Nat :=
  tick + (CopyEdge.destination).scheduleOffset linked + (CopyEdge.destination).steps linked

theorem copy_schedules_contiguous {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    let slots (copy : CopyEdge) := let peers := copy.peersAt linked env tick
      peers.arguments ++ [peers.branch] ++ peers.body
    (((peerWindow env tick (entryPrefix linked).length ++ slots .domain) ++ slots .challenge) ++ slots .ephemeral) ++
      slots .destination = peerWindow env tick (digestArgumentsTick linked tick - tick) := by
  dsimp only
  simp only [CopyEdge.peersAt_contiguous]
  unfold digestArgumentsTick
  simp only [CopyEdge.scheduleOffset, Nat.add_zero]
  repeat rw [peerWindow_join] <;> try omega
  congr 1; omega

def hashSetupSteps (linked : LinkedImage) (s : CPU) : Nat :=
  (prefixBlock linked).length + 1 + (7 * (s.reg 11).toNat + 2) + (digestArgsBlock linked).length + 2

def hashSHASteps (linked : LinkedImage) (s : CPU) : Nat :=
  hashSetupSteps linked s + callSteps (hashMessage s).bytes.size + 1 + (restoreBlock linked).length + 1

def hashScheduleAt {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkedImage) (s : CPU) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    HashSchedule layout ordinary linked s :=
  let copy := tick + (prefixBlock linked).length
  let args := copy + 1 + (7 * (s.reg 11).toNat + 2)
  let select := args + (digestArgsBlock linked).length
  let digest := tick + hashSetupSteps linked s
  let resume := digest + callSteps (hashMessage s).bytes.size
  { setup :=
      { prologue := peerWindow env tick (prefixBlock linked).length
        prefixLength := peerWindow_length ..
        enterCopy := env copy
        copy := peerWindow env (copy + 1) (7 * (s.reg 11).toNat + 2)
        copyLength := peerWindow_length ..
        args := peerWindow env args (digestArgsBlock linked).length
        argsLength := peerWindow_length ..
        selector := env select
        enterDigest := env (select + 1) }
    sha := peerWindow env digest (callSteps (hashMessage s).bytes.size)
    shaLength := peerWindow_length ..
    keccak := fun i => env (digest + i)
    finish :=
      { resume := env resume
        restore := peerWindow env (resume + 1) (restoreBlock linked).length
        restoreLength := peerWindow_length ..
        ret := env (resume + 1 + (restoreBlock linked).length) } }

theorem hashScheduleAt_contiguous {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkedImage) (s : CPU) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    let schedule := hashScheduleAt linked s env tick
    schedule.setup.prologue ++ [schedule.setup.enterCopy] ++ schedule.setup.copy ++ schedule.setup.args ++
      [schedule.setup.selector] ++ [schedule.setup.enterDigest] ++ schedule.sha ++ [schedule.finish.resume] ++
      schedule.finish.restore ++ [schedule.finish.ret] = peerWindow env tick (hashSHASteps linked s) := by
  simp only [hashScheduleAt, hashSHASteps, hashSetupSteps, ← peerWindow_one env]
  repeat rw [peerWindow_join] <;> try omega

end Discv5.IDVerify.RISCV64
