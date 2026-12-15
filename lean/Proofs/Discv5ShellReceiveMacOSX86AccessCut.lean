import Proofs.Discv5ShellReceiveMacOSX86EntryApart
import Proofs.Discv5ShellReceiveMacOSSeriesCut

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

theorem Segment.uncons (run : Segment base stop s xs t) (i : Slot)
    (site : s.rip = pcAt base i) {n : Nat} (count : xs.length = n + 1) :
    ∃ rest, xs = observe s (instruction i) :: rest ∧ rest.length = n ∧
      Segment base stop (step (instruction i) s) rest t := by
  cases run with
  | done => simp at count
  | ordinary j live away pc dec retired tail =>
    obtain rfl := pc_injective (pc.symm.trans site)
    exact ⟨_, rfl, Nat.succ.inj count, retired.symm ▸ tail⟩

theorem Segment.two (run : Segment base stop s xs t) (i j : Slot)
    (pc : s.rip = pcAt base i) (next : (step (instruction i) s).rip = pcAt base j)
    (count : xs.length = 2) :
    xs = [observe s (instruction i), observe (step (instruction i) s) (instruction j)] := by
  obtain ⟨_,rfl,len,tail⟩ := run.uncons i pc (n := 1) count
  obtain ⟨_,rfl,n,_⟩ := tail.uncons j next (n := 0) len
  rw [List.eq_nil_of_length_eq_zero n]

end Discv5.ShellReceive.MacOS.X86_64
