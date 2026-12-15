import Proofs.Discv5ShellReceiveMacOSX86PairArrival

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


theorem Held.edited {m n : Mem} {q : Queue} {bitmap : Val} {old : CancelState} {edits : ByteEdits}
    (h : Held s p old q bitmap m) (area : LoadArea watch s p) (ha : HandlerArea watch s p)
    (supported : Binding.Supported s.rip (sp s-8) edits)
    (same : Binding.SameBytes (Binding.overlay edits m) n) : Held s p old q bitmap n := by
  have kept (off : Nat) (fit : off+4 ≤ 216) :
      n.readSize .d (sp s+BitVec.ofNat 64 off) = m.readSize .d (sp s+BitVec.ofNat 64 off) :=
    (same_readN same _ 4).trans (Binding.overlay_away _ _ _ 4
      (fun w m => part_frame (area.data _ (.inl (supported w m))).2.1 off 4 fit))

  have wide (off : Nat) (fit : off+8 ≤ 216) :
      n.readSize .q (sp s+BitVec.ofNat 64 off) = m.readSize .q (sp s+BitVec.ofNat 64 off) :=
    (same_readN same _ 8).trans (Binding.overlay_away _ _ _ 8
      (fun w m => part_frame (area.data _ (.inl (supported w m))).2.1 off 8 fit))

  have head : n.readSize .q (p.thread+8) = m.readSize .q (p.thread+8) :=
    (same_readN same _ 8).trans (Binding.overlay_away _ _ _ 8 (fun w m => ha _ (.inl (supported w m))))
  exact ⟨(kept 160 (by decide)).trans h.fd,(kept 168 (by decide)).trans h.saved,
    head.trans h.handler.head,(wide 200 (by decide)).trans h.handler.thread,
    (wide 176 (by decide)).trans h.handler.callback,(wide 208 (by decide)).trans h.handler.pointer,
    (wide 184 (by decide)).trans h.handler.argument,(wide 192 (by decide)).trans h.handler.previous⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
