import Proofs.Discv5ShellReceiveMacOSArm64FieldStack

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

theorem record_stack (a : Area c) (x : WritePoint c s 60) :
    StackRun c s (timerPairs (timerFFlags s)) 10 := by
  obtain ⟨_,_,_,x₁⟩ := field a x .X64 64 1 .W64 .MOVZ 1 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have f1 := field_stack x .X64 64 1 .W64 .MOVZ 1 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨_,_,_,x₂⟩ := field a x₁ .H16 72 0x00000000fffffff9 .W32 .MOVN 6 rfl (.inr rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have f2 := field_stack x₁ .H16 72 0x00000000fffffff9 .W32 .MOVN 6 rfl (.inr rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨_,_,_,x₃⟩ := field a x₂ .H16 74 81 .W32 .MOVZ 81 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have f3 := field_stack x₂ .H16 74 81 .W32 .MOVZ 81 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨_,_,_,x₄⟩ := field a x₃ .W32 76 392 .W32 .MOVZ 392 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have f4 := field_stack x₃ .W32 76 392 .W32 .MOVZ 392 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨_,_,_,x₅⟩ := pair a x₄ 80 (.gpr 24) .xzr (by decide) (by decide) (by decide +kernel)
  have f5 := pair_stack x₄ 80 (.gpr 24) .xzr (by decide) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,x₆⟩ := pair a x₅ 96 .xzr .xzr (by decide) (by decide) (by decide +kernel)
  have f6 := pair_stack x₅ 96 .xzr .xzr (by decide) (by decide) (by decide +kernel)
  exact ((((f1.append f2).append f3).append f4).append f5).append f6

theorem arguments_stack (x : WritePoint c s 70) (read : s.mem.canRead (c.sp+208) 4 = true) :
    StackRun c s (Timer.arg s 7) 7 := by
  refine StackRun.block (arg_block x read) x.active.loans.idle.outside ?_
  intro addr frame i
  have f : Apart addr s.sp 272 := by rw [x.active.stack];exact frame
  rcases i with ⟨n,hn⟩
  rcases arg_cases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact DataApart.load (f.subspan 208 4 (by decide))
  all_goals exact DataApart.quiet

theorem prepare_stage (a : Area c) (x : WritePoint c s 60) (fd : s.mem.canRead (c.sp+208) 4 = true)
    (path : Segment c.base c.stop s tr t) (len : tr.length = 17)
    (mem : t.mem = timerRecord s.mem c.sp (s.readReg64 (.gpr 24)))
    (current : LoadedAt c s l) (area : LoadArea watch c) : Stage watch c s t l l 17 [] := by
  obtain ⟨_,_,_,y,writes,_⟩ := write_record a x
  have read : (timerPairs (timerFFlags s)).mem.canRead (c.sp+208) 4 = true := by
    rw [writes]; exact (record_changes ..).readable _ _ fd
  have full := (record_stack a x).append (arguments_stack y read)
  rw [full.dest path len] at full
  apply full.stage current area
  rw [mem]
  apply weaken (record_changes ..)
  rintro addr ⟨j,hj,rfl⟩
  exact (local_stack c).part 64 48 (by decide) j hj

end Timer

end Discv5.ShellReceive.MacOS.ARM64
