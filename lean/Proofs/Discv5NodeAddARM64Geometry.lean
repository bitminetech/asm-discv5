import Proofs.Discv5NodeAddARM64FindPrepare
import Proofs.Discv5NodeAddReference

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.EntrySet.ARM64 (piece piece_valid)

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

theorem table_start_eq (s : State) : tableBase s = stateBase s+2096#64 := rfl

theorem table_nonzero {s : State} (entry : Entry s enr) : tableBase s ≠ 0#64 := by
  have bound := entry.tableExtent
  intro positive
  have n := congrArg BitVec.toNat positive
  change (stateBase s+2096#64).toNat = 0 at n
  rw [BitVec.toNat_add,show (2096#64).toNat=2096 from rfl,Nat.mod_eq_of_lt (by omega)] at n
  omega

theorem table_not_stack (s : State) : tableLoan s ≠ stack s := by
  intro eq
  have width := congrArg Region.size eq
  change 442*448=224 at width
  omega

def nodePiece (s : State) (i off width : Nat) : Region := piece (tableLoan s) (448*i+off) width

theorem node_piece_base (s : State) (i off width : Nat) :
    (nodePiece s i off width).base = slotAddress (view s) i + BitVec.ofNat 64 off := by
  unfold nodePiece piece tableLoan slotAddress Discv5.Reference.NodeCount.slotAddress
  change tableBase s+BitVec.ofNat 64 (448*i+off) = tableBase s+BitVec.ofNat 64 (448*i)+BitVec.ofNat 64 off
  rw [BitVec.add_assoc,← BitVec.ofNat_add]

theorem table_piece_fits {i off width : Nat} (fit : i<442) (span : off+width≤448) :
    448*i+off+width ≤ 442*448 := by omega

theorem table_byte {s : State} (entry : Entry s enr) {i off : Nat} (slotFit : i<442) (fit : off<448) :
    (tableLoan s).Contains (slotAddress (view s) i+BitVec.ofNat 64 off) := by
  rw [← node_piece_base s i off 1]
  have valid := entry.readValid (tableLoan s) (by simp [readRegions])
  exact offset_in valid (by change 448*i+off<442*448; omega)

theorem StackFrame.nodeRead {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {i off width : Nat} (fit : i<442) (span : off+width≤448) :
    m.canRead (slotAddress (view s) i+BitVec.ofNat 64 off) width = true := by
  rw [← node_piece_base _ _ _ width]
  exact frame.loanRead entry (r:=tableLoan s) (by simp [readRegions]) (table_not_stack s) _ _
    (table_piece_fits fit span)

theorem child_stack_base {s u : State} (sp : u.sp = privateSP s) :
    u.sp-96#64 = (stack s).base := by
  rw [sp,privateSP,BitVec.sub_sub]
  rfl

theorem child_stack_contains {s : State} {a : Address} (inChild : (Region.mk (stack s).base 96).Contains a) :
    (stack s).Contains a := by
  exact ⟨inChild.1,Nat.lt_of_lt_of_le inChild.2 (by change (stack s).base.toNat+96≤(stack s).base.toNat+224; omega)⟩

theorem child_stack_disjoint {s : State} (entry : Entry s enr)
    (loan : Region) (member : loan ∈ readRegions s ++ codeRegions s) (different : loan ≠ stack s) :
    loan.Disjoint (Region.mk (stack s).base 96) :=
  fun addr inLoan inChild => entry.stackSeparate loan member different addr (child_stack_contains inChild) inLoan

theorem StackFrame.childStackRead {s : State} {m : Memory} (entry : Entry s enr)
    (stable : ∀ a, (Region.mk (stack s).base 96).Contains a → m.cells a = s.mem.cells a)
    {j : Nat} (fit : j<96) : m.canRead ((stack s).base+BitVec.ofNat 64 j) 1 = true := by
  have perms := entry.readGrant (stack s) (by simp [readRegions])
  have same (i : Nat) (small : i<1) :
      m.cells ((stack s).base+BitVec.ofNat 64 j+BitVec.ofNat 64 i) =
        s.mem.cells ((stack s).base+BitVec.ofNat 64 j+BitVec.ofNat 64 i) := by
    have iz : i=0 := by omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    have valid : (Region.mk (stack s).base 96).Valid :=
      Nat.le_trans (by change (stack s).base.toNat+96≤(stack s).base.toNat+224; omega) (stack_valid entry)
    exact stable _ (offset_in valid fit)
  exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ same).trans
    (Discv5.EntrySet.ARM64.read_piece _ _ (by change j+1≤224; omega) perms)

end Discv5.NodeAdd.ARM64
