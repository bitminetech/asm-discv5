import Models.Discv5ShellOpenX86_64LinuxReplay
import Std.Tactic.BVDecide

namespace Discv5.ShellOpen.X86_64.Linux

open Discv5.ShellOpen.Linux (Operation Exchange Receipt)
open Discv5.ShellReceive.X86_64.Linux (fetch)

open X86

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
  | trap op live running pc bytes tail ih =>
    exact .trap op live running pc bytes (ih right)

end Discv5.ShellOpen.X86_64.Linux
