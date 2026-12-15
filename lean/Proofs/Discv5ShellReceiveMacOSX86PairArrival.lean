import Proofs.Discv5ShellReceiveMacOSX86StageArrival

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


theorem pair_edited {edits : ByteEdits} {m n : Mem} {q : Queue} (area : LoadArea watch s p)
    (supported : Binding.Supported s.rip (sp s-8) edits)
    (same : Binding.SameBytes (Binding.overlay edits m) n)
    (h : PairInput s q m) : PairInput s q n := by
  have kept (off : Nat) (fit : off+4 ≤ 216) :
      n.readSize .d (sp s+BitVec.ofNat 64 off) = m.readSize .d (sp s+BitVec.ofNat 64 off) :=
    (same_readN same _ 4).trans (Binding.overlay_away _ _ _ 4
      (fun w m => part_frame (area.data _ (.inl (supported w m))).2.1 off 4 fit))

  exact ⟨record_edited area supported same h.socket,
    (kept 160 (by decide)).trans h.queue,(kept 164 (by decide)).trans h.events⟩

theorem pair_arrival {old : CancelState} {q : Queue}
    (a : Layout s p) (h : At s exports u 334) (held : Held s p old q 0 u.mem)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (abi : NativeVolatile) :
    ∃ xs dest, xs.length ≤ 14 ∧ dest.rip = exports Service.poll.symbol ∧
      request .poll dest = pairArgs s ∧ PairInput s q dest.mem ∧
      Binding.SameBytes (Binding.overlay (l.advance s exports Site.pair.image).writes
        (pushed s 383 (pairRecord s u.mem))) dest.mem ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs
        (l.events s Site.pair.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events s Site.pair.image, SafeBoundary watch s.rip e) := by
  obtain ⟨_,w,body,_,point,_,mem,_,_,arg,prep⟩ := pair_setup_stage a h held current area socket
  obtain ⟨xs,dest,n,pc,args,eq,run⟩ := prep.arrive area point a Site.pair arg abi
  exact ⟨xs,dest,n,pc,args,pair_edited area (prep.loaded.support_after Site.pair) eq body.2,
    by rw [← mem];exact eq,run⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
