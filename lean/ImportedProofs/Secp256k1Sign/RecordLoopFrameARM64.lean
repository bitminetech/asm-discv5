import ImportedProofs.Secp256k1Sign.RecordRoundARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {i : Nat} {e : EntrySet.Entry} {part : Part} {history : List RoundEvents}

open Arm64 Crypto.ARM64.Imported
open Discv5.RLPBytes.ARM64 (output)
variable {s t u : State} {events : RoundEvents} {trace : List RLPBytes.ARM64.Access}

theorem FieldRun.state_kept (run : FieldRun l base state work x sk i e part s u t trace)
    (room : Space state work) : StateKept s.mem t.mem state := by
  have fit := (run.pos.iteration.part part).2.1
  have ptr : (output u).base = work + BitVec.ofNat 64 (part.prefix x i e).length := run.pos.cursor
  rw [run.done.memory,ptr,run.argsOK.memory]
  exact room.kept _ _ _ (by omega)

theorem Round.state_kept (run : Round l base state work x sk i e s events t)
    (room : Space state work) : StateKept s.mem t.mem state := by
  cases run with
  | @pair a b c d key value first second =>
    have last := second.next
    have it := second.pos.iteration
    have pc : d.pc = base + 0x54 := by rw [last.atPC,resume,BitVec.add_assoc];rfl
    have count : x.entries.length ≤ 16 := last.table.valid.1
    have left := last.left
    rw [it.remaining] at left
    rw [(forward_effect _ (by omega) pc left).2.2.2.1]
    exact (first.state_kept room).trans (second.state_kept room)

theorem Rounds.state_kept (run : Rounds l base state work x sk s i history t)
    (room : Space state work) : StateKept s.mem t.mem state := by
  induction run with
  | zero => exact fun _ _ => rfl
  | succ prev it one ih => exact ih.trans (one.state_kept room)

end Discv5.RecordBuild.ARM64
