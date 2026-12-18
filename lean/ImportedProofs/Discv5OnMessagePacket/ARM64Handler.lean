import ImportedProofs.Discv5OnMessagePacket.ARM64Probe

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

/-- Each permitted handler execution must rejoin the packet epilogue. -/
theorem complete_handle (env : Boundary c i) {j : Nat}
    (branch : reference i = .authenticated j (plaintext i j))
    (head : Positioned c i (.dispatch j :: [.native (route l initial).joinHandler,.native (route l initial).leave]) 0 .dispatch s)
    (data : Arrival l i d j initial.mem s.mem) :
    Done c i (.native ((route l initial).call .dispatch) :: .dispatch j :: [.native (route l initial).joinHandler,.native (route l initial).leave]) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have current := data.advance env.valid stable
  obtain ⟨host,runHost⟩ := env.host.dispatch _ _ entered.visit current.hit current.auth call
  obtain ⟨entry,es,out,path,_⟩ :=
    HandleMessage.ARM64.packet_handled (refreshed_valid env.valid j) env.arch current.input
      call env.host.held host env.reply (current.handler env.directory (c.handler j m).child) runHost
  apply Block.prepend (more := .dispatch j :: [.native (route l initial).joinHandler,.native (route l initial).leave]) launch
  apply Complete.cons ⟨_,_,.dispatch path⟩
  intro e t one
  cases one with
  | dispatch run =>
    have result := ARM64.discv5_handle_message.equal.reference
      l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have abi := ARM64.discv5_handle_message.equal.abi
      l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have safe := ARM64.discv5_handle_message.equal.memorySafety.2
      l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    obtain ⟨_,_,budget⟩ := (ARM64.discv5_handle_message.equal.termination
      l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry).2 _ t run
    have settled := ARM64.discv5_handle_message.equal.effects
      l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have saved := HandleMessage.ARM64.dispatch_saved (refreshed_valid env.valid j)
      entry run env.host.held call.sp
    have back := (dispatch_back abi).resume env.arch call
    have live : Progress c i [.native (route l initial).joinHandler,.native (route l initial).leave] t :=
      ⟨Reached.next (ops := [.dispatch j]) entered.reached (.single (.dispatch run)),
        entered.saves.trans saved,abi.fixed.trans entered.fixed⟩
    have platform := env.host.platform
    obtain ⟨jump,next,memory,stack,_⟩ := after_dispatch
      platform.entry ⟨back.pc,back.live,platform.image _ live.visit⟩
    obtain ⟨ready,_⟩ := live.localStep jump memory (join_fixed _)
    obtain ⟨v,leave,last,ret⟩ := exit_segment env ready next (stack.trans back.sp)
    refine ⟨.dispatch entry run budget safe settled,?_⟩
    apply ((native_segment (c := c) (i := i) jump).append leave).complete
    refine ⟨ret,?_⟩
    rw [branch]
    exact ⟨rfl,m,t,_,current,entry,run,result,settled,last.trans memory⟩

end Discv5.OnMessagePacket.ARM64
