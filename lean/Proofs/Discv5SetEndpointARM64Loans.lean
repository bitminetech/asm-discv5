import Proofs.Discv5SetEndpointARM64Arguments
import Proofs.Discv5EntrySetARM64Loans

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.EntrySet.ARM64 (piece piece_valid read_piece write_piece within_piece)
open Discv5.Zero.ARM64 (Within)
open Discv5.Bucket.ARM64 (offset_in read32_agrees)

set_option maxRecDepth 7000
set_option maxHeartbeats 1500000

theorem Frame.fromStack {s : State} {m : Memory} (frame : StackFrame s m) : Frame s m :=
  ⟨fun a outside _ => frame.outside a outside, frame.perms⟩

theorem Frame.allPerm {s : State} {m : Memory} (frame : Frame s m)
    (test : Option Perm → Bool) (a : Address) (n : Nat) :
    m.allPerm test a n = s.mem.allPerm test a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm,frame.perms,ih]

theorem Frame.readable_on {s : State} {m : Memory} (frame : Frame s m) (r : Region)
    (same : ∀ i < r.size, m.cells (r.base+BitVec.ofNat 64 i) = s.mem.cells (r.base+BitVec.ofNat 64 i)) :
    m.canRead r.base r.size = s.mem.canRead r.base r.size := by
  unfold Memory.canRead
  rw [frame.allPerm, Discv5.ENREndpoint.ARM64.noLazy_same _ _ same]

theorem Frame.writable {s : State} {m : Memory} (frame : Frame s m) (r : Region) :
    m.canWrite r.base r.size = s.mem.canWrite r.base r.size :=
  frame.allPerm _ _ _

theorem Frame.executable {s : State} {m : Memory} (frame : Frame s m) (pc : Address) :
    m.canExec pc 4 = s.mem.canExec pc 4 :=
  frame.allPerm _ _ _

theorem Frame.stable {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s)
    {r : Region} (fromStack : r ∈ [table s,endpointRegion s] ++ textRegions s ++ literals s)
    (fromTable : r ∈ [endpointRegion s] ++ textRegions s ++ literals s)
    {a : Address} (inside : r.Contains a) :
    m.cells a = s.mem.cells a :=
  frame.outside a
    (fun h => entry.stackApart r fromStack a h inside)
    (fun h => entry.tableApart r fromTable a h inside)

theorem Frame.caller {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s) :
    ImageLoaded s.pc m := by
  intro i
  obtain ⟨align,exec,word⟩ := entry.callerImage i
  refine ⟨align,(frame.executable _).trans exec,?_⟩
  apply (read32_agrees (before:=s.mem) ?_).trans word
  intro j hj
  apply frame.stable entry (r:=callerCode s) (by simp [textRegions]) (by simp [textRegions])
  have valid := entry.codeValid (callerCode s) (by simp [textRegions])
  have fit : 4*i.val+j < (callerCode s).size := by
    change 4*i.val+j < 236
    have := i.isLt
    omega
  have point := offset_in valid fit
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at point
  exact point

theorem endpoint_read {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s)
    (off width : Nat) (fit : off+width ≤ 32) :
    m.canRead ((endpointRegion s).base+BitVec.ofNat 64 off) width = true := by
  have validBit : (piece (endpointRegion s) off width).size = width := rfl
  rw [← validBit]
  change m.canRead (piece (endpointRegion s) off width).base (piece (endpointRegion s) off width).size = true
  have same : ∀ i < width, m.cells ((piece (endpointRegion s) off width).base+BitVec.ofNat 64 i) =
      s.mem.cells ((piece (endpointRegion s) off width).base+BitVec.ofNat 64 i) := by
    intro i hi
    apply frame.stable entry (r:=endpointRegion s) (by simp) (by simp)
    apply within_piece (endpointRegion s) (entry.readValid _ (by simp [readRegions])) fit
    exact ⟨i,hi,rfl⟩
  rw [frame.readable_on _ same]
  exact read_piece _ (endpointRegion s) fit (entry.readGrant (endpointRegion s) (by simp [readRegions]))

theorem child_stack_eq {s u : State} (sp : u.sp = localSP s) :
    Discv5.EntrySet.ARM64.stack u = piece (stack s) 0 96 := by
  unfold Discv5.EntrySet.ARM64.stack piece
  rw [sp,local_base,BitVec.add_sub_cancel]
  simp

theorem child_stack_disjoint {s : State} (entry : Entry s) {a : Address}
    (within : (piece (stack s) 0 96).Contains a) (near : (piece (stack s) 96 112).Contains a) : False := by
  have val := stack_valid entry
  change (stack s).base.toNat+208 ≤ 2^64 at val
  change ((stack s).base+BitVec.ofNat 64 0).toNat ≤ a.toNat ∧
    a.toNat < ((stack s).base+BitVec.ofNat 64 0).toNat+96 at within
  change ((stack s).base+BitVec.ofNat 64 96).toNat ≤ a.toNat ∧
    a.toNat < ((stack s).base+BitVec.ofNat 64 96).toNat+112 at near
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at within
  rw [BitVec.toNat_add,show (BitVec.ofNat 64 96).toNat = 96 from rfl,
    Nat.mod_eq_of_lt (by omega : (stack s).base.toNat+96 < 2^64)] at near
  omega

theorem table_frame {s u t : State} (frame : Frame s u.mem)
    (sp : u.sp = localSP s) (sameTable : Discv5.EntrySet.ARM64.table u = table s)
    (result : Discv5.EntrySet.ARM64.Result u t) (perms : ∀ a, t.mem.perm a = u.mem.perm a) :
    Frame s t.mem := by
  refine ⟨?_,fun a => (perms a).trans (frame.perms a)⟩
  intro a awayStack awayTable
  have awayChild : ¬(Discv5.EntrySet.ARM64.stack u).Contains a := by
    rw [child_stack_eq sp]
    intro there
    change ((stack s).base+BitVec.ofNat 64 0).toNat ≤ a.toNat ∧
      a.toNat < ((stack s).base+BitVec.ofNat 64 0).toNat+96 at there
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at there
    apply awayStack
    change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat+208
    omega
  have outside := result.2.2.2.2 a awayChild (sameTable ▸ awayTable)
  exact outside.trans (frame.outside a awayStack awayTable)

end Discv5.SetEndpoint.ARM64
