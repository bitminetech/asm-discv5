import Models.Discv5ShellOpenX86_64MacOSReplay
import Std.Tactic.BVDecide

namespace Discv5.ShellOpen.X86_64.MacOS

open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)

open X86

variable [host : Host]

theorem Replay.append {c flags} {base stop originalSP : Val} {s t u : Cpu}
    {before after : List Observation} {first later : List Receipt}
    (left : Replay c flags base stop originalSP s before first t)
    (right : Replay c flags base stop originalSP t after later u) :
    Replay c flags base stop originalSP s (before ++ after) (first ++ later) u := by
  induction left with
  | done => exact right
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    exact .ordinary i instr live running pc bytes decoded retired (ih right)
  | sockaddr pc running link stack completed tail ih =>
    rw [List.append_assoc]
    exact .sockaddr pc running link stack completed (ih right)
  | endpoint pc running link stack completed tail ih =>
    rw [List.append_assoc]
    exact .endpoint pc running link stack completed (ih right)
  | native op pc running dispatch live target stack tail ih =>
    simpa only [List.append_assoc, List.cons_append] using
      Replay.native op pc running dispatch live target stack (ih right)

end Discv5.ShellOpen.X86_64.MacOS
