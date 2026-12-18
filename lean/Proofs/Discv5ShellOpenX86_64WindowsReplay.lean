import Models.Discv5ShellOpenX86_64WindowsReplay
import Std.Tactic.BVDecide

namespace Discv5.ShellOpen.X86_64.Windows

open Discv5.ShellOpen.Windows (Operation Exchange Receipt)
open Discv5.ShellReceive.X86_64.Linux (fetch)

open X86

theorem Runs.append {c flags} {owner : Cpu} {old mid last} {s t u : Cpu}
    {before after : List Observation} {first later : List Receipt}
    (left : Runs c flags owner s before first t old mid)
    (right : Runs c flags owner t after later u mid last) :
    Runs c flags owner s (before ++ after) (first ++ later) u old last := by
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
  | thunk op live running pc bytes decoded retired tail ih =>
    exact .thunk op live running pc bytes decoded retired (ih right)
  | native op live running pc stack licensed tail ih =>
    exact .native op live running pc stack licensed (ih right)

end Discv5.ShellOpen.X86_64.Windows
