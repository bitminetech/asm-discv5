import ImportedProofs.Discv5OnHandshake.ARM64Comparability

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

variable {other s' t' : State} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver l code d' b' other} {j : Input} {e f : Event}

open private Discv5.DeriveKeys.ARM64.path_unique from Proofs.Discv5DeriveKeysARM64AllRuns

theorem verify_trace (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .verify) s s')
    (first : Audit c i (.child .verify) s e t) (second : Audit c' j (.child .verify) s' f t') :
    e = f := by
  cases first with
  | verify x call _ _ _ _ reached args input start path _ _ =>
  cases second with
  | verify y call' _ _ _ _ reached' args' input' start' path' _ _ =>
    have da := Classical.choice a.decoded
    have db := Classical.choice b.decoded
    have v := same.visible
    clear * - x y call call' reached args args' input input' start start' path path' da db v same reached'
    revert y args' input' start' path'
    rw [← same.deployment.signature]
    intro y args' input' start' path'
    cases Option.some.inj (reached.found.symm.trans (v.selected.trans reached'.found))
    cases Option.some.inj (reached.resolved.symm.trans ((v.resolve_eq da db).trans reached'.resolved))
    rw [← start] at call
    rw [← start',← same.deployment.start] at call'
    obtain ⟨_,_,tr,one,two⟩ := IDVerify.ARM64.verify_pair x y
      call call' args args' input input' (v.peer _ _ reached) (v.challenge _ reached.found)
      (v.ephemeral_bytes da db _ _) (v.signature da db _ _) v.recipient
      (Discv5.Hash.ARM64.stationary (IDVerify.ARM64.callScope c.signature x.cpu))
      (Discv5.Hash.ARM64.stationary (IDVerify.ARM64.callScope c.signature y.cpu)) 0 0
    obtain ⟨rfl,_⟩ := Discv5.DeriveKeys.ARM64.path_unique path.1 one.1 path.2.1 one.2.1 path.2.2 one.2.2
    obtain ⟨rfl,_⟩ := Discv5.DeriveKeys.ARM64.path_unique path'.1 two.1 path'.2.1 two.2.1 path'.2.2 two.2.2
    rfl

end Discv5.OnHandshake.ARM64
