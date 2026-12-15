import Proofs.Discv5ShellReceiveMacOSArm64StageArrival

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


theorem pair_edited {edits : ByteEdits} {sock : Address} {fd : BitVec 32}
    (area : LoadArea watch c) (supported : Binding.Supported (c.base-Linked.base) c.sp edits)
    (h : PollArray c.sp sock fd s.mem) :
    PollArray c.sp sock fd (Binding.overlay edits s.mem) := by
  rw [← Binding.edited_memory]
  have kept (off : Nat) (fit : off+4 ≤ 272) :
      (changeBytes edits s).mem.read32 (c.sp+BitVec.ofNat 64 off) =
        s.mem.read32 (c.sp+BitVec.ofNat 64 off) :=
    Discv5.ENREndpoint.ARM64.read32_same _ fun i hi =>
      supported.outside s (fun m => ((area.data _ (.inl m)).1.subspan off 4 fit) i hi rfl)

  exact ⟨(kept 200 (by decide)).trans h.first,(kept 204 (by decide)).trans h.events,
    (kept 208 (by decide)).trans h.second,(kept 212 (by decide)).trans h.mask⟩

theorem pair_arrival (a : Area c) (x : WritePoint c s 82)
    (fd : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (abi : ABICompletion) :
    ∃ xs dest, xs.length ≤ 20 ∧ dest.pc = c.exports (NativeService.common .poll).symbol ∧
      request (.common .poll) dest = .common (.poll (c.sp+200) 2 0xffffffff) ∧
      PollArray c.sp (pollSocket s) (s.mem.read32 (c.sp+208)) dest.mem ∧
      dest.mem = Binding.overlay (l.advance c Service.pairPoll.image).writes
        (pollMemory c.sp (pollSocket s) s.mem) ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs
        (l.events c Service.pairPoll.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events c Service.pairPoll.image, SafeBoundary watch c.base e) := by
  obtain ⟨front,n,init,y,k,mem,f,g,args⟩ := pair_setup a x fd
  have prep := pair_setup_stage a x fd current area socket
  obtain ⟨xs,dest,num,pc,arg,eq,run⟩ := prep.arrive area y.active y.pc Service.pairPoll args abi
  have layout : PollArray c.sp (pollSocket s) (s.mem.read32 (c.sp+208)) (pollArgs s 8).mem := by
    rw [mem];exact poll_array a _ _
  refine ⟨xs,dest,num,pc,arg,?_,by rw [eq,mem],run⟩
  rw [eq]
  exact pair_edited area (prep.loaded.support_after Service.pairPoll) layout

end Timer

end Discv5.ShellReceive.MacOS.ARM64
