import ImportedProofs.Discv5OnMessagePacket.RISCV64Probe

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

/-- Each permitted handler execution must rejoin the packet epilogue. -/
private theorem jump_kept (s : Machine) (pc : Address) : Kept s (branchState s pc) :=
  kept_put (kept_put (.refl s) .nextPC pc rfl) .PC pc rfl

theorem complete_handle (env : Boundary c i) {j : Nat}
    (branch : reference i = .authenticated j (plaintext i j))
    (head : Positioned c i (.dispatch j :: [.native (route linked l initial).joinHandler,.native (route linked l initial).leave]) 0 .dispatch s)
    (data : Arrival l i d j (ramView p initial) (ramView p s)) :
    Done c i (.native ((route linked l initial).call .dispatch) :: .dispatch j :: [.native (route linked l initial).joinHandler,.native (route linked l initial).leave]) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have current := data.advance env.valid stable
  obtain ⟨host,runHost⟩ := env.host.dispatch _ _ entered.visit current.hit current.auth call
  obtain ⟨entry,es,out,path,_⟩ :=
    HandleMessage.RISCV64.packet_handled (refreshed_valid env.valid j) env.arch current.input
      call rfl env.host.held host env.reply (current.handler env.directory (c.handler j m).child) runHost
  apply Block.prepend (more := .dispatch j :: [.native (route linked l initial).joinHandler,.native (route linked l initial).leave]) launch
  apply Complete.cons ⟨_,_,.dispatch path⟩
  intro e t one
  cases one with
  | dispatch run =>
    have result := RISCV64.discv5_handle_message.equal.reference
      p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have abi := RISCV64.discv5_handle_message.equal.abi
      p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have safe := RISCV64.discv5_handle_message.equal.memorySafety.2
      p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    obtain ⟨_,_,budget⟩ := (RISCV64.discv5_handle_message.equal.termination
      p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry).2 _ t run
    have settled := RISCV64.discv5_handle_message.equal.effects
      p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have saved := HandleMessage.RISCV64.dispatch_saved (refreshed_valid env.valid j)
      entry run env.host.held (by rw [stackPointer,call.sp]; rfl)
    have back := (dispatch_back call.link abi).resume env.arch call
    have live : Progress c i [.native (route linked l initial).joinHandler,.native (route linked l initial).leave] t :=
      ⟨Reached.next (ops := [.dispatch j]) entered.reached (.single (.dispatch run)),
        entered.saves.trans saved,abi.fixed.trans entered.fixed⟩
    have platform := env.host.platform
    obtain ⟨jump,next,memory,stack,_⟩ := after_dispatch
      (platform.region _ live.visit _ (Kept.refl _) rfl) back.pc (env.host.jump _ live.visit back.pc)
    obtain ⟨ready,_⟩ := live.localStep jump memory (jump_kept _ _)
    obtain ⟨v,leave,last,ret⟩ := exit_segment env ready next (stack.trans back.sp)
    refine ⟨.dispatch entry run budget safe settled,?_⟩
    apply ((native_segment (c := c) (i := i) jump (.same memory (jump_kept _ _))).append leave).complete
    refine ⟨ret,?_⟩
    rw [branch]
    exact ⟨rfl,m,t,_,current,entry,run,result,settled,last.trans memory⟩

end Discv5.OnMessagePacket.RISCV64
