import ImportedProofs.Discv5OnHandshake.X86_64Comparability

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {e f : Event}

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
    have addr := x.loader.copies.pc.symm.trans ((call.pc.trans call'.pc.symm).trans y.loader.copies.pc)
    cases addr
    obtain ⟨_,_,tr,one,two⟩ := IDVerify.X86_64.verify_pair x y
      call call' args args' input input' (v.peer _ _ reached) (v.challenge _ reached.found)
      (v.ephemeral_bytes da db _ _) (v.signature da db _ _) v.recipient
      (MessageDecrypt.X86_64.noPeer x.outer) (MessageDecrypt.X86_64.noPeer y.outer) 0 0
    rw [(x.same_serial x rfl path one).2,(y.same_serial y rfl path' two).2]

end Discv5.OnHandshake.X86_64
