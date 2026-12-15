import Proofs.Discv5ShellReceiveMacOSArm64RecordStack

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

theorem Stage.widen {k : Loader} {f : List Contract} {m : Nat} (h : Stage watch c s t l k n f)
    (fit : n ≤ m) : Stage watch c s t l k m f := by
  obtain ⟨xs,events,bound,run⟩ := h.path
  exact ⟨h.binder,h.loaded,xs,events,Nat.le_trans bound fit,run⟩

theorem receipt_sign_stage (h : Active c s) (pc : s.pc = sitePC c.base 78)
    (run : Segment c.base c.stop s tr t) (len : tr.length = 2) (mem : t.mem = s.mem)
    (current : LoadedAt c s l) (area : LoadArea watch c) : Stage watch c s t l l 2 [] := by
  apply Stage.silent run current area mem len
  obtain ⟨tail,rfl,count,back⟩ := run.uncons ⟨78,by decide⟩ pc h.loans.idle.image
    (ins := .moveWide .W32 .MOVZ (.gpr 22) 0 0) (by decide +kernel) (n := 1) len
  have pos : (clearCount s).pc = sitePC c.base 79 := advance pc
  obtain ⟨last,rfl,zero,_⟩ := back.uncons ⟨79,by decide⟩ pos h.loans.idle.image
    (ins := failedTest) (by decide +kernel) (n := 0) count
  rw [List.eq_nil_of_length_eq_zero zero]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem receipt_read_stage (h : Active c s) (pc : s.pc = sitePC c.base 80)
    (read : s.mem.canRead (c.sp+128) 8 = true)
    (run : Segment c.base c.stop s tr t) (len : tr.length = 2) (mem : t.mem = s.mem)
    (current : LoadedAt c s l) (area : LoadArea watch c) : Stage watch c s t l l 2 [] := by
  rw [← len]
  apply Stage.segment run current (current.same mem) area
  obtain ⟨tail,rfl,count,back⟩ := run.uncons ⟨80,by decide⟩ pc h.loans.idle.image
    (ins := .ldr .W64 .X64 false (.gpr 23) (.Offset .sp 128)) (by decide +kernel) (n := 1) len
  have loaded : (linkedProgram c.base).evalInst (.ldr .W64 .X64 false (.gpr 23) (.Offset .sp 128)) s =
      readData s := stackLoad64 c.base s (.gpr 23) 128 h.aligned (by rw [h.stack]; exact read)
  rw [loaded] at back
  have pos : (readData s).pc = sitePC c.base 81 := advance pc
  obtain ⟨last,rfl,zero,_⟩ := back.uncons ⟨81,by decide⟩ pos h.loans.idle.image
    (ins := receiptTest) (by decide +kernel) (n := 0) count
  rw [List.eq_nil_of_length_eq_zero zero]
  intro addr allowed o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have frame : Apart addr s.sp 272 := by rw [h.stack]; exact (area.data _ allowed).1
  rcases m with rfl | rfl
  · exact DataApart.load (frame.subspan 128 8 (by decide))
  · exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.ARM64
