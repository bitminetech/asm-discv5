import Proofs.Discv5NodeAddARM64Zero

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees)
open Discv5.EntrySet.ARM64 (piece piece_valid within_piece read_piece)

set_option maxHeartbeats 1800000

def selectedRegion (s : State) (i : Nat) : Region := ⟨slotAddress (view s) i,448⟩

structure CommitFrame (s : State) (i : Nat) (m : Memory) : Prop where
  outside : ∀ a, ¬(stack s).Contains a → ¬(selectedRegion s i).Contains a →
    ¬(refreshLoan s).Contains a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

theorem StackFrame.commit {s : State} {i : Nat} {m : Memory} (frame : StackFrame s m) : CommitFrame s i m :=
  ⟨fun a outer _ _ => frame.outside a outer,frame.perms⟩

theorem contains_within {r : Region} {a : Address} (inside : r.Contains a) :
    Discv5.Copy.ARM64.Within r.base r.size a := by
  let i := a.toNat-r.base.toNat
  change r.base.toNat≤a.toNat ∧ a.toNat<r.base.toNat+r.size at inside
  refine ⟨i,by unfold i; omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  have sum : r.base.toNat+i=a.toNat := by unfold i; omega
  have small : i<2^64 := by have := a.isLt; unfold i; omega
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,sum,Nat.mod_eq_of_lt a.isLt]

theorem selected_table {s : State} (entry : Entry s enr) {i : Nat} (fit : i<442) {a : Address}
    (selected : (selectedRegion s i).Contains a) : (tableLoan s).Contains a := by
  obtain ⟨n,bound,atAddress⟩ := contains_within selected
  exact slot_inside entry fit ⟨n,bound,atAddress⟩

theorem CommitFrame.exec {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (a : Address) (len : Nat) : m.canExec a len = s.mem.canExec a len := by
  unfold Memory.canExec
  induction len generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm,frame.perms,ih]

theorem CommitFrame.protect {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) {r : Region}
    (stackSeparate : r ∈ readRegions s ++ codeRegions s) (other : r ≠ stack s)
    (portable : r ∈ [scratch s,enrInput s,recordHeader s,recordPayload s,stack s] ++ codeRegions s)
    {a : Address} (inside : r.Contains a) : m.cells a = s.mem.cells a := by
  apply frame.outside
  · exact fun overlap => entry.stackSeparate r stackSeparate other a overlap inside
  · exact fun overlap => entry.portableSeparate (tableLoan s) (by simp) r portable a
      (selected_table entry fit overlap) inside
  · exact fun overlap => entry.portableSeparate (refreshLoan s) (by simp) r portable a overlap inside

theorem CommitFrame.textWord {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) {r : Region} (text : r ∈ codeRegions s) (other : r ≠ stack s)
    {off : Nat} (bounds : off+4≤r.size) :
    m.read32 (r.base+BitVec.ofNat 64 off) = s.mem.read32 (r.base+BitVec.ofNat 64 off) := by
  apply read32_agrees
  intro j valid
  apply frame.protect entry fit (List.mem_append_right _ text) other (List.mem_append_right _ text)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in (entry.textValid r text) (by omega)

theorem CommitFrame.loaded {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) : ImageLoaded s.pc m := by
  intro j
  obtain ⟨aligned,executable,word⟩ := entry.ownImage j
  refine ⟨aligned,(frame.exec _ _).trans executable,?_⟩
  exact (frame.textWord entry fit (r:=callerCode s) (by simp [codeRegions])
    (by intro e; have := congrArg Region.size e; change 444=224 at this; omega)
    (by change 4*j.val+4≤444; have := j.isLt; omega)).trans word

theorem CommitFrame.copyImage {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) : Discv5.Copy.ARM64.ImageLoaded (childPC s.pc .copy) m := by
  intro j
  obtain ⟨aligned,executable,word⟩ := entry.copyImage j
  refine ⟨aligned,(frame.exec _ _).trans executable,?_⟩
  exact (frame.textWord entry fit (r:=childCode s .copy) (by simp [codeRegions])
    (by intro e; have := congrArg Region.size e; change 48=224 at this; omega)
    (by change 4*j.val+4≤48; have := j.isLt; omega)).trans word

theorem CommitFrame.loanRead {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) {r : Region} (input : r ∈ readRegions s) (other : r ≠ stack s)
    (portable : r ∈ [scratch s,enrInput s,recordHeader s,recordPayload s,stack s] ++ codeRegions s)
    (off len : Nat) (bound : off+len≤r.size) :
    m.canRead (piece r off len).base len = true := by
  have same (j : Nat) (inside : j<len) :
      m.cells ((piece r off len).base+BitVec.ofNat 64 j) =
        s.mem.cells ((piece r off len).base+BitVec.ofNat 64 j) :=
    frame.protect entry fit (List.mem_append_left _ input) other portable
      (within_piece r (entry.readValid r input) bound ⟨j,inside,rfl⟩)
  exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ same).trans
    (read_piece _ _ bound (entry.readGrant _ input))

theorem CommitFrame.update {s : State} {i : Nat} {before after : Memory} (frame : CommitFrame s i before)
    (perms : ∀ a, after.perm a=before.perm a)
    (unchanged : ∀ a, ¬(selectedRegion s i).Contains a → ¬(refreshLoan s).Contains a →
      after.cells a=before.cells a) : CommitFrame s i after :=
  ⟨fun a stack selected tick => (unchanged a selected tick).trans (frame.outside a stack selected tick),
    fun a => (perms a).trans (frame.perms a)⟩

theorem CommitFrame.nodeWritable {s : State} {i off len : Nat} {m : Memory}
    (frame : CommitFrame s i m) (entry : Entry s enr) (fit : i<442) (span : off+len≤448) :
    m.canWrite (slotAddress (view s) i+BitVec.ofNat 64 off) len = true := by
  have h := frame_canWrite frame.perms (r:=tableLoan s) (entry.writeGrant _ (by simp [writeRegions]))
    (off:=448*i+off) (width:=len) (table_piece_fits fit span)
  change m.canWrite (nodePiece s i off len).base len = true at h
  rwa [node_piece_base] at h

end Discv5.NodeAdd.ARM64
