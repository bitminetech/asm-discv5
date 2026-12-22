import ImportedProofs.Discv5OnMessagePacket.RISCV64Auth

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

theorem complete_decrypt (env : Boundary c i) {k : Nat} (hit : session i = some k)
    (head : Positioned c i (.decrypt k :: .native (route linked l initial).tag ::
      (route linked l initial).finish (reference i)) (located l i) .decrypt s)
    (intact : Intact l (ramView p initial) (ramView p s)) :
    Done c i ((route linked l initial).decrypt k ++ (route linked l initial).finish (reference i)) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have dec := Classical.choice env.decoded
  have data := env.encrypted.advance env.valid dec (intact.trans stable)
  obtain ⟨proj,host,platform,copy,observation,output,loan⟩ := env.host.decrypt _ _ entered.visit hit call
  obtain ⟨entry,ys,t,out,n,path,_,_,_,safe,limit,steps,arg,answer,back,keep,fx⟩ :=
    MessageDecrypt.RISCV64.packet_open linked (c.openCPU m) proj call
      env.valid env.arch hit dec data env.host.decryptEven host platform copy observation output loan
  have seg := decrypt_segment (c := c) (i := i) (k := k)
    call proj entry path ⟨n,limit,steps⟩ safe
  have ready := Progress.advance entered seg (keep.areas env.valid hit).2.2 fx
  have prior := stable_trans ((intact.trans stable).stable env.valid) (keep.stable env.valid)
  have saved := back.retained rfl
  rw [located,hit] at saved
  have loader := env.host.platform
  obtain ⟨jump,next,stay,stored⟩ := after_decrypt (status := out.reg 10)
    (loader.region _ ready.visit) back.pc
    back.ctx saved arg
  obtain ⟨progress,memory⟩ := ready.localStep jump stay.memory stay.kept
  apply Block.prepend (more := (route linked l initial).finish (reference i))
    (launch.append (seg.append (native_segment jump (.same stay.memory stay.kept))))
  by_cases ok : authenticated i k
  · obtain ⟨zero,input⟩ := answer.accepted ok
    change out.reg 10 = 0#64 at zero
    rw [if_pos zero] at next
    rw [(dispatch_path dec hit ok).1,Route.finish] at progress ⊢
    exact complete_auth env hit ok progress next (stay.stack.trans back.sp) stay.context stored
      (by rw [memory]; exact prior) (by rw [memory]; exact input)
  · have ne : out.reg 10 ≠ 0#64 := by rw [answer.failure ok]; decide
    rw [if_neg ne] at next
    exact complete_probe env (.inr ⟨k,hit,ok⟩) progress next (stay.stack.trans back.sp)
      stay.context (by rw [memory]; exact prior)

end Discv5.OnMessagePacket.RISCV64
