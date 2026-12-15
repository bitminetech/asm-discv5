import Proofs.Discv5ShellReceiveMacOSArm64DatagramLoad
import Proofs.Discv5ShellReceiveMacOSCertifiedEmpty

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


theorem receive_arrival {req : ReceiveRequest} (e : DatagramEntry c.base c.stop s c.exports c.process req)
    (stack : s.sp = c.sp) (event : s.readReg64 (.gpr 21) = c.event)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s) (abi : ABICompletion) :
    let v := datagramState s 8
    let logical := atReceive c.base c.exports v
    let next := l.advance c receiveImport
    let calls := l.events c receiveImport
    ∃ xs dest, xs.length ≤ 20 ∧ dest.pc = c.exports (NativeService.common .receive).symbol ∧
      request (.common .receive) dest = receiveArg c req ∧
      dest.mem.read32 (c.sp+192) = BitVec.ofNat 32 req.addressCapacity ∧
      dest.mem = Binding.overlay next.writes v.mem ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs calls dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ calls, SafeBoundary watch c.base e) ∧
      ∀ reply, Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs
        (calls ++ [.inl (.native (.common .receive) (receiveArg c req) c.sp (sitePC c.base 189)
          abi (Binding.replyWith next.writes reply))]) (changeBytes next.writes (resume logical abi reply)) := by
  have setup := datagram_stage e stack current area socket
  obtain ⟨active,size,_,h⟩ := receive_call e stack event abi ⟨0,s.mem⟩
  have grant := setup.loaded.site_loaded area receiveSite
  obtain ⟨front,pc,args,mem,_⟩ := h.physical active grant
  have initial : (datagramState s 8).mem.read32 (c.sp+192) = BitVec.ofNat 32 req.addressCapacity := by
    rw [← h.run.memory];exact size
  obtain ⟨lead,events,n,cert⟩ := setup.path
  have empty := cert.certificate.empty rfl
  subst events
  refine ⟨lead ++ _,_,?_,pc,args,?_,mem,cert.run.append front,?_,?_,?_⟩
  · rw [List.length_append,List.length_cons,Binding.route_length]
    split <;> omega
  · rw [mem]
    exact (sender_length area (setup.loaded.support_after receiveSite) _).trans initial
  · intro o ho
    rcases List.mem_append.mp ho with first | service
    · exact cert.readsWrites o first
    exact h.safe_path active area.guardCode area.routes o service
  · exact safe_resolve (fun a ha => area.routes.ordinary a ha _ receiveSite.member)
  · intro reply
    obtain ⟨_,_,_,call⟩ := receive_call e stack event abi reply
    exact cert.run.append (call.physical active grant).2.2.2.2

end Timer

end Discv5.ShellReceive.MacOS.ARM64
