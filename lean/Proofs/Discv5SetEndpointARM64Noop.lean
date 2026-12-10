import Proofs.Discv5SetEndpointARM64Dispatch

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.EntrySet.ARM64 (piece read_piece)
open Discv5.Bucket.ARM64 (slot saveOrder savedBytes write_bytes_preserves_read)
open Discv5.Model.NodeCount.ARM64 (write_same write_other)

set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

theorem saved_frame_before_calls {s : State} (entry : Entry s) : SavedFrame s (spilled s) := by
  refine ⟨(spilled_frame entry 6 (by decide)).loaded entry,fun _ _ => rfl,?_⟩
  intro k hk
  let r := stack s
  let off := 96+8*k
  have allows := entry.readGrant r (by simp [r,readRegions])
  have grant := read_piece s.mem r (off:=off) (width:=8) (by
    change 96+8*k+8 ≤ 208
    omega) allows
  have base : (piece r off 8).base = slot (localSP s) k := by
    unfold piece slot
    dsimp only [r,off]
    rw [local_base,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add]
  rw [base] at grant
  exact write_bytes_preserves_read _ _ _ _ _ grant

def unknownTrace (s : State) : List Event :=
  setupEvents s ++ [marked s 7,marked s 8,marked s 9] ++ dispatchEvents s ++ [marked s 51] ++ finishTrace s

theorem unknown_family {s : State} (entry : Entry s) (otherFour : family s ≠ 4#64) (otherSix : family s ≠ 6#64) :
    ∃ t, Completed s t (unknownTrace s) ∧ t.readReg64 .x0 = 0#64 ∧ t.mem = spilled s ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨config,cc⟩ := configure entry
  obtain ⟨branched,cd⟩ := dispatch entry cc
  have site : dispatchSite s = 51 := by simp [dispatchSite,otherFour,otherSix]
  rw [site] at cd
  obtain ⟨result,ready⟩ := cd.move (j:=52) entry 0 24 (by decide) rfl (by decide)
  have stackFrame : SavedFrame s (spilled s) := saved_frame_before_calls entry
  have restore : AfterCursor s 52 _ := ⟨ready.pc,ready.running,stackFrame,rfl⟩
  obtain ⟨t,last,pc,sp,live,mem,rc,abi,_,_⟩ := finish entry restore
  have zero : (dispatchState s).readReg64 (.gpr 24) = 0#64 := by
    change (familyReady s).readReg64 (.gpr 24) = _
    unfold familyReady configured
    rw [write_other _ _ _ _ _ (by decide),write_same _ _ _ _ (by decide)]
  have output : t.readReg64 .x0 = 0#64 := by
    rw [rc]
    exact (write_same _ 0 _ _ (by decide)).trans zero
  have run := (prologue entry).append (config.append (branched.append (result.append last)))
  refine ⟨t,⟨?_,pc,live⟩,output,mem,sp,abi⟩
  simpa only [unknownTrace,List.append_assoc] using run

end Discv5.SetEndpoint.ARM64
