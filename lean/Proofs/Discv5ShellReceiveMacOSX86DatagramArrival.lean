import Proofs.Discv5ShellReceiveMacOSX86DatagramLoad
import Proofs.Discv5ShellReceiveMacOSCertifiedEmpty

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (ReceiveRequest)

theorem receive_arrival {req : ReceiveRequest} (e : DatagramEntry s u p exports req)
    (h : Context s exports u) (a : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (abi : NativeVolatile) :
    let v := datagramCall u
    let logical := atReceive exports v
    let next := l.advance s exports receiveImport
    let calls := l.events s receiveImport
    ∃ xs dest, xs.length ≤ 14 ∧ dest.rip = exports Service.receive.symbol ∧
      request .receive dest = receiveArg s req ∧
      dest.mem.readSize .d (sp s+144) = BitVec.ofNat 64 req.addressCapacity ∧
      Binding.SameBytes (Binding.overlay next.writes logical.mem) dest.mem ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs calls dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ calls, SafeBoundary watch s.rip e) ∧
      ∀ reply, Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs
        (calls ++ [.inl (.native .receive (receiveArg s req) (sp s-8) (s.rip+788)
          abi (Binding.replyWith next.writes reply))]) (changeBytes next.writes (resume logical abi reply)) := by
  have setup := datagram_stage e h.stack h.socket current area socket
  obtain ⟨point,size,call⟩ := receive_call e h a abi ⟨0,u.mem⟩
  have grant := setup.loaded.site_loaded area receiveSite
  obtain ⟨front,pc,args,memory,_⟩ := call.physical point a grant
  rw [← call.call.memory] at memory
  obtain ⟨lead,events,n,cert⟩ := setup.path
  have empty := cert.certificate.empty rfl
  subst events
  refine ⟨lead ++ _,_,?_,pc,args,?_,memory,cert.run.append front,?_,?_,?_⟩
  · rw [List.length_append,List.length_cons,Binding.route_length]
    split <;> omega
  · exact (sender_length area (setup.loaded.support_after receiveSite) memory).trans size
  · intro o ho
    rcases List.mem_append.mp ho with first | service
    · exact cert.readsWrites o first
    exact call.safe_path point area.guardCode area.routes o service
  · exact safe_resolve (fun a ha => area.routes.ordinary a ha _ receiveSite.member)
  · intro reply
    obtain ⟨_,_,run⟩ := receive_call e h a abi reply
    exact cert.run.append (run.physical point a grant).2.2.2.2

end Timer

end Discv5.ShellReceive.MacOS.X86_64
