import Proofs.Discv5IDVerifyRISCV64ThroughVerifier

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)

theorem verify_schedule_contiguous {α : Type} (env : Nat → α) (tick args native tail : Nat) :
    peerWindow env tick args ++ [env (tick + args)] ++
      (List.range native).map (fun i => env (tick + args + 1 + i)) ++
      peerWindow env (tick + args + 1 + native) tail =
          peerWindow env tick (args + 1 + native + tail) := by
  have body : (List.range native).map (fun i => env (tick + args + 1 + i)) =
      peerWindow env (tick + args + 1) native := by
    rw [peerWindow, List.range'_eq_map_range, List.map_map]
    rfl
  rw [body, ← peerWindow_one env, peerWindow_append, Nat.add_assoc tick args 1, peerWindow_append]
  rw [Nat.add_assoc tick (args + 1) native, peerWindow_append]

theorem hash_outer_schedule_contiguous {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkLayout) (child : CPU) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    let schedule := scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick)
    schedule.setup.prologue ++ [schedule.setup.enterCopy] ++ schedule.setup.copy ++ schedule.setup.args ++
      [schedule.setup.selector] ++ [schedule.setup.enterDigest] ++ schedule.sha ++ [schedule.finish.resume] ++
      schedule.finish.restore ++ [schedule.finish.ret] =
        (peerWindow env (hashBodyTick linked tick) (hashSHASteps (hashImage linked) child)).map
          (fun peer => peer.map (hashPeer child)) := by
  dsimp only [scopedHashSchedule]
  have count : hashSHASteps (hashImage linked) (hashCallView layout child child) =
      hashSHASteps (hashImage linked) child := by
    unfold hashSHASteps
    rw [hashCallView_message]
    rfl
  rw [hashScheduleAt_contiguous, count, peerWindow, peerWindow, List.map_map]
  rfl

theorem wrapper_peer_window_contiguous {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkLayout) (child : CPU) (env : Nat → Option (PeerWrite layout ordinary))
    (tick native tail : Nat) :
    let slots (copy : CopyEdge) := let peers := copy.peersAt linked env tick
      peers.arguments ++ [peers.branch] ++ peers.body
    let digestTick := digestArgumentsTick linked tick
    let digestArgs := (Edge.digest.arguments linked).length
    let verifyTick := verifyArgumentsTick linked child tick
    let verifyArgs := (Edge.verify.arguments linked).length
    (((peerWindow env tick (entryPrefix linked).length ++ slots .domain) ++ slots .challenge) ++ slots .ephemeral) ++
      slots .destination ++ peerWindow env digestTick digestArgs ++ [env (digestTick + digestArgs)] ++
      peerWindow env (hashBodyTick linked tick) (hashSHASteps (hashImage linked) child) ++
      (peerWindow env verifyTick verifyArgs ++ [env (verifyTick + verifyArgs)] ++
        (List.range native).map (fun i => env (verifyBodyTick linked child tick + i)) ++
        peerWindow env (verifyBodyTick linked child tick + native) tail) =
      peerWindow env tick
        (verifyBodyTick linked child tick - tick + native + tail) := by
  dsimp only
  rw [copy_schedules_contiguous, show verifyBodyTick linked child tick =
      verifyArgumentsTick linked child tick + (Edge.verify.arguments linked).length + 1 from rfl,
    verify_schedule_contiguous]
  let copyCount := digestArgumentsTick linked tick - tick
  let digestArgs := (Edge.digest.arguments linked).length
  let hashCount := hashSHASteps (hashImage linked) child
  let verifyArgs := (Edge.verify.arguments linked).length
  have digestStart : tick + copyCount = digestArgumentsTick linked tick := by
    simp only [copyCount, digestArgumentsTick]
    omega
  have hashStart : tick + (copyCount + digestArgs + 1) = hashBodyTick linked tick := by
    unfold hashBodyTick
    change tick + (copyCount + digestArgs + 1) = digestArgumentsTick linked tick + digestArgs + 1
    omega
  have verifyStart : tick + (copyCount + digestArgs + 1 + hashCount) = verifyArgumentsTick linked child tick := by
    change tick + (copyCount + digestArgs + 1 + hashCount) = hashBodyTick linked tick + hashCount
    omega
  change peerWindow env tick copyCount ++ peerWindow env (digestArgumentsTick linked tick) digestArgs ++
    [env (digestArgumentsTick linked tick + digestArgs)] ++ peerWindow env (hashBodyTick linked tick) hashCount ++
    peerWindow env (verifyArgumentsTick linked child tick) (verifyArgs + 1 + native + tail) = _
  rw [← digestStart, peerWindow_append, ← peerWindow_one env]
  rw [show tick + copyCount + digestArgs = tick + (copyCount + digestArgs) by omega, peerWindow_append]
  rw [← hashStart, peerWindow_append, ← verifyStart, peerWindow_append]
  congr 1
  change copyCount + digestArgs + 1 + hashCount + (verifyArgs + 1 + native + tail) =
    tick + (copyCount + digestArgs + 1 + hashCount) + verifyArgs + 1 - tick + native + tail
  omega

end Discv5.IDVerify.RISCV64
