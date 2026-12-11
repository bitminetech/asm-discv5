import Proofs.Discv5ShellReceiveRISCV64LinuxOverlay
import Proofs.Discv5ShellReceiveRISCV64LinuxClockPeer

namespace Discv5.ShellReceive.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link ClockCompletion ClockMorph shiftRAM clockWrites)

theorem clockPublic {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s t : Machine} {completion : ClockCompletion}
    {calls : List Discv5.ShellNow.LinuxRISCV64.Observation}
    (entry : Entry place table socket deadline owner)
    (start : pc s = clockBase (pc owner)) (active : pc s ≠ link owner)
    (returns : clockLink owner s) (stack : sp s = wrapperStack owner)
    (checked : Discv5.ShellNow.LinuxRISCV64.Entry (clockPlacement place s) s)
    (done : Discv5.ShellNow.LinuxRISCV64.finished (clockPlacement place s) completion s t calls) :
    PublicEdge place owner s t (calls.map .clock) [.clock completion] := by
  intro ram live other _ current transcript
  cases transcript with
  | clock c rest =>
    cases rest
    let altered := fun m => overlay (EventBacking place owner) m live
    have permit : ClockMorph (clockPlacement place s) s altered := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m p metadata
        apply overlayVisible
        rintro ⟨v, inside, same⟩
        exact metadata (same ▸ entry.ordinaryBacking v ⟨_, by simp [writableRegions], inside⟩)
      · intro m v inside
        apply overlayVisible
        rw [start] at inside
        exact protectedVisible entry ⟨clockCode owner, by simp [stableRegions, executableRegions], inside⟩
      · intro m v inside
        apply overlayVisible
        rw [stack] at inside
        exact readVisible entry (readStackInside inside)
      · intro m writes
        refine overlayFold writes (fun r => place.backing
          ((Discv5.ShellNow.LinuxRISCV64.timespec (sp s)).base + BitVec.ofNat 64 r.1.val)) Prod.snd m live ?_
        intro r _
        have inside := offset_in_region checked.stackExtent r.1.isLt
        rw [stack] at inside ⊢
        exact readVisible entry (readStackInside inside)
    have grants := (RISCV64.Linux.discv5_shell_now.equal.memorySafety
      (clockPlacement place s) completion s t calls checked done).1
    have run := done.1.shift checked permit grants (Discv5.ShellNow.LinuxRISCV64.Stable.refl ..)
      checked.registers
    have actual : shiftRAM s altered = {s with mem := live} := by
      unfold shiftRAM
      dsimp only [altered]
      rw [overlayExact current]
    have profile := clockShiftedEntry checked permit
    rw [actual] at profile
    have paired : Discv5.ShellNow.LinuxRISCV64.finished (clockPlacement place {s with mem := live}) completion
        {s with mem := live} (shiftRAM t altered) calls := by
      refine ⟨?_, done.2⟩
      have witnessed := run.1.reback (q := clockPlacement place {s with mem := live}) rfl
      rw [actual] at witnessed
      exact witnessed
    refine ⟨shiftRAM t altered, [.clock completion], ?_, rfl, rfl, ?_⟩
    · simpa only [List.append_nil] using
        (Replay.clock (s := {s with mem := live}) (place := place) (owner := {owner with mem := ram}) completion _ rfl start active
          returns stack profile paired (.done _))
    · intro p visible
      exact (overlayVisible t.mem live visible).symm

end Discv5.ShellReceive.RISCV64.Linux
