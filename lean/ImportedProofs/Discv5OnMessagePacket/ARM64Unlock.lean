import ImportedProofs.Discv5OnMessagePacket.ARM64Auth

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)


variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

theorem complete_decrypt (env : Boundary c i) {k : Nat} (hit : session i = some k)
    (head : Positioned c i (.decrypt k :: .native (route l initial).tag ::
      (route l initial).finish (reference i)) (located l i) .decrypt s)
    (intact : Intact l initial.mem s.mem) :
    Done c i ((route l initial).decrypt k ++ (route l initial).finish (reference i)) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have dec := Classical.choice env.decoded
  have data := env.encrypted.advance env.valid dec (intact.trans stable)
  have host := env.host.decrypt _ _ entered.visit hit call
  obtain ⟨entry,t,ys,path,limit,_,safe,answer,back,keep,fx⟩ :=
    MessageDecrypt.ARM64.packet_open c.decryptCopy c.gcm c.decryptCalls m call
      env.valid env.arch hit dec data env.host.decryptEven host
  have seg := decrypt_segment (c := c) (i := i) (k := k)
    env.host.images call entry path back.pc limit safe
  have ready := Progress.advance entered seg (keep.areas env.valid hit).2.2 fx
  have prior := stable_trans ((intact.trans stable).stable env.valid) (keep.stable env.valid)
  have saved := back.retained rfl
  rw [located,hit] at saved
  have loader := env.host.platform
  obtain ⟨jump,next,stay,stored⟩ := after_decrypt (status := t.readReg64 .x0)
    loader.entry ⟨back.pc,back.live,loader.image _ ready.visit⟩
    back.ctx saved rfl
  obtain ⟨progress,memory⟩ := ready.localStep jump stay.memory (tag_fixed _)
  apply Block.prepend (more := (route l initial).finish (reference i))
    (launch.append (seg.append (native_segment jump)))
  by_cases ok : authenticated i k
  · obtain ⟨zero,input⟩ := answer.accepted ok
    change t.readReg64 .x0 = 0#64 at zero
    rw [if_pos zero] at next
    rw [(dispatch_path dec hit ok).1,Route.finish] at progress ⊢
    exact complete_auth env hit ok progress next (stay.stack.trans back.sp) stay.context stored
      (by rw [memory]; exact prior) (by rw [memory]; exact input)
  · have ne : t.readReg64 .x0 ≠ 0#64 := by rw [answer.failure ok]; decide
    rw [if_neg ne] at next
    exact complete_probe env (.inr ⟨k,hit,ok⟩) progress next (stay.stack.trans back.sp)
      stay.context (by rw [memory]; exact prior)

end Discv5.OnMessagePacket.ARM64
