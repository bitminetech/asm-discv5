import Proofs.Discv5ShellReceiveMacOSX86Walk

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000


namespace Cleanup

theorem FreeRun.walk {base stop : Val} {exports : String → Val} {p : ProcessView} {u : Cpu}
    {ptr : Val} {abi : FreeABI} {tr : List Access} {v : Cpu}
    (h : FreeRun base stop exports p u ptr abi tr v) :
    Walk base stop exports u tr v := by
  rw [h.trace,h.returned]
  exact (Walk.append (exports := exports) (.body h.transfer)
    (.stub free_member h.stub)).finish .releaseSet h.symbol _ _

theorem CloseRun.walk {base stop : Val} {exports : String → Val} {p : ProcessView} {u : Cpu}
    {fd : UInt32} {abi : NativeVolatile} {r : CloseResult} {tr : List Access} {v : Cpu}
    (h : CloseRun base stop exports p u fd abi r tr v) :
    Walk base stop exports u tr v := by
  rw [h.trace,h.returned]
  exact (Walk.append (exports := exports) (.body h.transfer)
    (.stub close_member h.stub)).finish .closeQueue h.symbol _ _

theorem FreeBody.walk {base stop : Val} {exports : String → Val} {p : ProcessView} {u : Cpu}
    {ptr : Val} {abi : FreeABI} {tr : List Access} {v : Cpu}
    (h : FreeBody base stop exports p u ptr abi tr v) :
    Walk base stop exports u tr v := by
  obtain ⟨_,_,_,_,eq,a,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

theorem FreeClose.walk {base stop : Val} {exports : String → Val} {p : ProcessView} {u : Cpu}
    {ptr : Val} {fd : UInt32} {free : FreeABI} {abi : NativeVolatile} {r : CloseResult}
    {tr : List Access} {v : Cpu}
    (h : FreeClose base stop exports p u ptr fd free abi r tr v) :
    Walk base stop exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

theorem DirectRun.walk {base stop : Val} {exports : String → Val} {p : ProcessView} {u : Cpu}
    {fd : UInt32} {abi : NativeVolatile} {r : CloseResult} {tr : List Access} {v : Cpu}
    (h : DirectRun base stop exports p u fd abi r tr v) :
    Walk base stop exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

end Cleanup

namespace Timer

variable {pc : Nat} {origin due : Nat} {reg : Registration origin due} {poll : PairPollResult due origin}

theorem DirectCall.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {q : Queue}
    {abi : NativeVolatile} {r : Cleanup.CloseResult} {tr : List Access} {v : Cpu}
    (h : DirectCall s u exports p q abi r tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem BufferCall.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {q : Queue} {ptr : Val}
    {free : Cleanup.FreeABI} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : BufferCall s u exports p q ptr free abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem DisableRun.walk {s u : Cpu} {exports : String → Val} {process : ProcessView}
    {old : CancelState} {abi : NativeVolatile} {tr : List Access} {v : Cpu}
    (h : DisableRun s u exports process old abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem MaskRun.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {old : CancelState}
    {abi : NativeVolatile} {tr : List Access} {v : Cpu}
    (h : MaskRun s u exports p old abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem ThreadRun.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {abi : NativeVolatile} {tr : List Access} {v : Cpu}
    (h : ThreadRun s u exports p abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem RestoreRun.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {r : RestoreAt pc}
    {old : CancelState} {abi : NativeVolatile} {trace : List Access} {v : Cpu}
    (h : RestoreRun s u exports p r old abi trace v) :
    Walk s.rip (continuation s) exports u trace v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem LookupRun.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {site : Site pc .errnoPointer}
    {abi : NativeVolatile} {trace : List Access} {v : Cpu}
    (h : LookupRun s u exports p site abi trace v) :
    Walk s.rip (continuation s) exports u trace v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem DisableSet.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {old : CancelState}
    {abi : NativeVolatile} {tr : List Access} {v : Cpu}
    (h : DisableSet s u exports p old abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem RegisterRun.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {q : Queue}
    {result : RegisterOutput reg} {abi : NativeVolatile} {tr : List Access} {v : Cpu}
    (h : RegisterRun s u exports p q result abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,_,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem AcquireRun.walk {s u : Cpu} {exports : String → Val} {process : ProcessView}
    {old : CancelState} {abi : AcquireABI} {r : QueueOutput} {tr : List Access} {v : Cpu}
    (h : AcquireRun s u exports process old abi r tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

theorem BeforeRestore.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {q : Queue} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : BeforeRestore s u exports p old q abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

theorem BeforeHeapRestore.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {q : Queue} {bitmap : Val} {free : Cleanup.FreeABI} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : BeforeHeapRestore s u exports p old q bitmap free abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

theorem DisabledRun.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {old : CancelState}
    {q : Queue} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : DisabledRun s u exports p old q abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

theorem ReleaseRun.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {q : Queue} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : ReleaseRun s u exports p old q abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem ReleaseIdle.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {q : Queue} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : ReleaseIdle s u exports p old q abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,_,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem ReleaseSocket.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {q : Queue} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : ReleaseSocket s u exports p old q abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,_,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem HeapRelease.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {q : Queue} {bitmap : Val} {free : Cleanup.FreeABI} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : HeapRelease s u exports p old q bitmap free abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem HeapIdle.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {q : Queue} {bitmap : Val} {free : Cleanup.FreeABI} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : HeapIdle s u exports p old q bitmap free abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,_,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem HeapSocket.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {q : Queue} {bitmap : Val} {free : Cleanup.FreeABI}
    {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : HeapSocket s u exports p old q bitmap free abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,_,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem PairRun.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {q : Queue}
    {abi : NativeVolatile} {out : PairOutput poll} {tr : List Access} {v : Cpu}
    (h : PairRun s u exports p q abi out tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d,_⟩ := h
  rw [eq]
  exact (a.1.walk.append b.walk).append d.walk

end Timer

end Discv5.ShellReceive.MacOS.X86_64
