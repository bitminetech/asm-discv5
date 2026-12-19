import ImportedProofs.Discv5OnHandshake.RISCV64Status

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


variable {q : Pointers} {j : Nat} {src : Source}

theorem complete_verify (env : Boundary c i)
    (x : Progress c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).verify i j src) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (entrySite .verify) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (selected : Selected l d i j c.offset src (ramView p s)) :
    Done c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).verify i j src) s (Result c i) := by
  rw [signature_plan] at x ⊢
  let rest := .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).invalid ::
    signatureStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src (IDVerify.reference (identity i j src))
  have head : Awaiting c i (.child .verify :: rest) q .verify s :=
    ⟨x,pos.pc,pos.sp,pos.ctx⟩
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have dec := Classical.choice env.decoded
  have keep := ResolvedFrame.intact env.valid stable
  have prepared := selected.advance env.valid dec env.reply keep
  have pending := prior.advance env.valid keep.toBeforeOpen.toUnchanged
  have reached : Reached i j src := ⟨prepared.found,prepared.origin.resolve_peer dec⟩
  obtain ⟨bound,source,data⟩ := prepared.credentials dec
  have host := env.host.signature m q entered.visit call
  refine Block.prepend (ops := [.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .verify)]) (more := .child .verify :: rest) launch ?_
  refine verify_cons env.valid env.arch bound source reached call work state slot peer host data ?_
  intro t value events count step back fixed reg answer
  have next : Progress c i rest t :=
    ⟨Prefix.next (ops := [.child .verify]) entered.reached (.single step),
      entered.saves.trans (answer.saved env.valid),fixed.trans entered.fixed⟩
  exact complete_status (s := m) env rfl next back.position work state slot flag pending prepared reg answer

end Discv5.OnHandshake.RISCV64
