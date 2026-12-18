import ImportedProofs.Discv5OnMessagePacket.X86_64Probe

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)


variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

/-- Each permitted handler execution must rejoin the packet epilogue. -/
theorem complete_handle (env : Boundary c i) {j : Nat}
    (branch : reference i = .authenticated j (plaintext i j))
    (head : Positioned c i (.dispatch j :: [.native (route l initial).joinHandler,.native (route l initial).leave]) 0 .dispatch s)
    (data : Arrival l i d j (byteView initial.mem) (byteView s.mem)) :
    Done c i (.native ((route l initial).call .dispatch) :: .dispatch j :: [.native (route l initial).joinHandler,.native (route l initial).leave]) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have current := data.advance env.valid stable
  obtain ⟨host,runHost⟩ := env.host.dispatch _ _ entered.visit current.hit current.auth call
  obtain ⟨entry,es,out,path,_⟩ :=
    HandleMessage.X86_64.packet_handled (refreshed_valid env.valid j) env.arch current.input
      call env.host.held host env.reply (current.handler env.directory (c.handler j m).child) runHost
  apply Block.prepend (more := .dispatch j :: [.native (route l initial).joinHandler,.native (route l initial).leave]) launch
  apply Complete.cons ⟨_,_,.dispatch path⟩
  intro e t one
  cases one with
  | dispatch run =>
    have result := X86_64.discv5_handle_message.equal.reference
      auth l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have abi := X86_64.discv5_handle_message.equal.abi
      auth l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have safe := X86_64.discv5_handle_message.equal.memorySafety.2
      auth l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    obtain ⟨_,_,budget⟩ := (X86_64.discv5_handle_message.equal.termination
      auth l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry).2 _ t run
    have settled := X86_64.discv5_handle_message.equal.effects
      auth l code (refreshed d j) b m (c.handler j m) (plaintext i j) 24 entry _ t run
    have saved := HandleMessage.X86_64.dispatch_saved (refreshed_valid env.valid j)
      entry run env.host.held call.sp
    have back := (dispatch_back abi).resume env.arch call
    have live : Progress c i [.native (route l initial).joinHandler,.native (route l initial).leave] t :=
      ⟨Reached.next (ops := [.dispatch j]) entered.reached (.single (.dispatch run)),
        entered.saves.trans saved,abi.fixed.trans entered.fixed⟩
    have platform := env.host.platform
    obtain ⟨jump,next,memory,stack,_⟩ := after_dispatch
      platform.entry ⟨back.pc,back.live,platform.image _ live.visit⟩ (platform.valid _)
    obtain ⟨ready,_⟩ := live.localStep jump memory (join_fixed _)
    obtain ⟨v,leave,last,ret⟩ := exit_segment env ready next (stack.trans back.sp)
    refine ⟨.dispatch entry run budget safe settled,?_⟩
    apply ((native_segment (c := c) (i := i) jump).append leave).complete
    refine ⟨ret,?_⟩
    rw [branch]
    exact ⟨rfl,m,t,_,current,entry,run,result,settled,last.trans memory⟩

end Discv5.OnMessagePacket.X86_64
