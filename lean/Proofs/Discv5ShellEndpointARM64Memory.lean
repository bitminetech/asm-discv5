import Proofs.Discv5ShellEndpointARM64Fetch
import Proofs.Discv5ShellSockaddrARM64Memory

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe Span SameCells slice store_frame pair_frame)
open Discv5.ENREndpoint.ARM64 (canRead_slice canRead_same canWrite_frame)
open Discv5.Zero.ARM64 (allPerm_split)

theorem read_slice {profile : Profile} {s : State} {m : Memory}
    (entry : Entry profile s) (frame : RawFrame (output s) s.mem m)
    (off width : Nat) (fit : off + width ≤ 24) :
    m.canRead (input s + BitVec.ofNat 64 off) width = true ∧
      SameCells m s.mem (input s + BitVec.ofNat 64 off) width := by
  have stable : SameCells m s.mem (input s + BitVec.ofNat 64 off) width :=
    fun i hi => frame.1 _ (entry.inputApart _ (slice fit i hi))
  exact ⟨(canRead_same _ _ stable).trans (canRead_slice _ _ off width 24 fit entry.inputRead), stable⟩

theorem write_slice {profile : Profile} {s : State} {m : Memory}
    (entry : Entry profile s) (frame : RawFrame (output s) s.mem m)
    (off width : Nat) (fit : off + width ≤ 32) :
    m.canWrite (output s + BitVec.ofNat 64 off) width = true := by
  rw [canWrite_frame frame]
  have h := entry.outputWrite
  unfold Memory.canWrite at h ⊢
  rw [show 32 = off + (width + (32 - (off + width))) by omega, allPerm_split, allPerm_split] at h
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

end Discv5.ShellEndpoint.ARM64
