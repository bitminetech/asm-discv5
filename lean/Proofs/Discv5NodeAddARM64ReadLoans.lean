import Proofs.Discv5NodeAddARM64EndpointRun
import Proofs.Discv5EntrySetARM64Grant

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.EntrySet.ARM64 (piece piece_valid read_piece within_piece)

theorem StackFrame.regionCells {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {r : Region} (member : r ∈ readRegions s) (dist : r ≠ stack s)
    {a : Address} (inside : r.Contains a) : m.cells a = s.mem.cells a :=
  frame.outside a (fun stackHit =>
    entry.stackSeparate r (List.mem_append_left _ member) dist _ stackHit inside)

theorem StackFrame.loanRead {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {r : Region} (member : r ∈ readRegions s) (dist : r ≠ stack s)
    (off width : Nat) (fit : off+width≤r.size) :
    m.canRead (piece r off width).base width = true := by
  have valid := entry.readValid r member
  have cells (i : Nat) (inside : i<width) :
      m.cells ((piece r off width).base+BitVec.ofNat 64 i) =
        s.mem.cells ((piece r off width).base+BitVec.ofNat 64 i) :=
    frame.regionCells entry member dist (within_piece r valid fit ⟨i,inside,rfl⟩)
  exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ cells).trans
    (read_piece _ _ fit (entry.readGrant r member))

theorem StackFrame.loanWord {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {r : Region} (member : r ∈ readRegions s) (dist : r ≠ stack s) (off : Nat) (fit : off+8≤r.size) :
    m.read64 (piece r off 8).base = s.mem.read64 (piece r off 8).base := by
  have valid := entry.readValid r member
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro i bound
  exact frame.regionCells entry member dist (within_piece r valid fit ⟨i,bound,rfl⟩)

theorem scratch_not_stack (s : State) : scratch s ≠ stack s := by
  intro eq
  have widths := congrArg Region.size eq
  change 32=224 at widths
  omega

theorem prefix_not_stack (s : State) : stateHeader s ≠ stack s := by
  intro eq
  have widths := congrArg Region.size eq
  change 2096=224 at widths
  omega

theorem enr_not_stack (s : State) : enrInput s ≠ stack s := by
  intro eq
  have widths := congrArg Region.size eq
  change 128=224 at widths
  omega

theorem StackFrame.statePointer {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    m.read64 (scratchBase s+8#64) = stateBase s :=
  frame.loanWord entry (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s) 8 (by change 8+8≤32; decide)

theorem StackFrame.tick {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    m.read64 (scratchBase s+24#64) = now s :=
  frame.loanWord entry (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s) 24 (by change 24+8≤32; decide)

end Discv5.NodeAdd.ARM64
