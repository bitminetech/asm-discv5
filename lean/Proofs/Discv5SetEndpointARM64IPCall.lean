import Proofs.Discv5SetEndpointARM64Snapshot
import Proofs.Discv5SetEndpointARM64Noop

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.EntrySet.ARM64 (piece read_piece)
open Discv5.Bucket.ARM64 (slot savedBytes write_bytes_preserves_read)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def afterIP (v6 : Bool) : Site := if v6 then 31 else 19

def afterAddress (s : State) (v6 : Bool) : Discv5.EntrySet.Outcome × List Discv5.EntrySet.Entry :=
  Discv5.EntrySet.update (Discv5.EntrySet.ARM64.oldEntries s) (addressRow s v6)

theorem ip_site_is_call (v6 : Bool) : EntryCall (ipSite v6) := by
  cases v6
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem ip_return (base : Address) (v6 : Bool) :
    sitePC base (ipSite v6)+4 = sitePC base (afterIP v6) := by
  cases v6
  · exact site_edge base 18 19 4#64 (by decide)
  · exact site_edge base 30 31 4#64 (by decide)

theorem ip_entry {s : State} (entry : Entry s) (v6 : Bool) :
    Discv5.EntrySet.ARM64.Entry (ipLinked s v6) := by
  let u := ipLinked s v6
  have r := ip_registers s v6
  have spill := spilled_frame entry 6 (by decide)
  have rows := stack_old_entries entry (u:=u) spill r.1
  have ready : TableReady s u := {
    running := entry.running
    outerFrame := Frame.fromStack spill
    pc := rfl
    sp := rfl
    tablePointer := r.1
    link := ⟨ipSite v6,ip_site_is_call v6,rfl⟩
    tableReadable := write_bytes_preserves_read _ _ _ _ _ (entry.readGrant _ (by simp [readRegions]))
    stackReadable := write_bytes_preserves_read _ _ _ _ _
      (read_piece _ _ (off:=0) (width:=96) (by change 0+96≤208; decide) (entry.readGrant (stack s) (by simp [readRegions])))
    countBound := rows.1.symm ▸ entry.countBound
    slotsValid := rows.2.symm ▸ entry.slotsValid
    sorted := rows.2.symm ▸ entry.sorted
  }
  have key := ip_key_grant entry v6
  have value := ip_value_grant entry v6
  rw [← r.2.1] at key
  rw [← r.2.2] at value
  have lenKey : Discv5.EntrySet.ARM64.keyLength u = (ipKey s v6).size := congrArg Region.size r.2.1
  have lenValue : Discv5.EntrySet.ARM64.valueLength u = (ipValue s v6).size := congrArg Region.size r.2.2
  apply table_entry_for entry ready key value
  · rw [lenKey]
    cases v6
    · change 0<2 ∧ 2≤16
      decide
    · change 0<3 ∧ 3≤16
      decide
  · rw [lenValue]
    cases v6
    · change 4≤64
      decide
    · change 16≤64
      decide

def ipPrefixEvents (s : State) (v6 : Bool) : List Event :=
  ((List.range 5).map fun n => marked s (ipInstruction v6 n)) ++ [marked s (ipSite v6)]

structure IPDone (initial t : State) (v6 : Bool) : Prop where
  cursor : Cursor initial (afterIP v6) t
  sp : t.sp = localSP initial
  frame : Frame initial t.mem
  parentState : t.readReg64 (.gpr 19) = initial.readReg64 .x0
  endpointPointer : t.readReg64 (.gpr 20) = initial.readReg64 .x1
  statusRegister : t.readReg64 (.gpr 24) = 0#64
  resultCode : t.readReg64 .x0 = Discv5.EntrySet.ARM64.returnCode (afterAddress initial v6).1
  countWord : t.mem.read64 (Discv5.EntrySet.ARM64.countAddress initial) =
    BitVec.ofNat 64 (afterAddress initial v6).2.length
  tableContents : Discv5.EntrySet.ARM64.entries initial t.mem (afterAddress initial v6).2.length =
    (afterAddress initial v6).2
  tableReadable : t.mem.canRead (table initial).base (table initial).size = true
  stackReadable : t.mem.canRead (piece (stack initial) 0 96).base 96 = true
  saved : SavedFrame initial t.mem
  upperStack : ∀ a, (piece (stack initial) 96 112).Contains a → t.mem.cells a = (spilled initial).cells a
  childComplete : ∃ events, Discv5.EntrySet.ARM64.Completed (ipLinked initial v6) t events

theorem address_call {s : State} (entry : Entry s) (checked : Equal Discv5.EntrySet.ARM64.requirements)
    (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (ready : Cursor s (dispatchSite s) (dispatchState s)) :
    ∃ (t : State) (child : List Discv5.EntrySet.ARM64.Event),
      Replay s.pc (continuation s) (dispatchState s) (ipPrefixEvents s v6 ++ child.map Event.entrySet) t ∧
      IPDone s t v6 ∧ child.length ≤ 6500 ∧
      Discv5.EntrySet.ARM64.Completed (ipLinked s v6) t child := by
  let u := ipLinked s v6
  have start := ip_subcall entry v6 known ready
  have child := ip_entry entry v6
  obtain ⟨t,trace,call,done,result,bound,data,sp,abi⟩ :=
    call_table_with_reads (initial:=s) (s:=u) checked (ip_site_is_call v6) rfl rfl child
  have r := ip_registers s v6
  have ptr : u.readReg64 .x0 = s.readReg64 .x0 := r.1
  have frame := table_frame (Frame.fromStack (spilled_frame entry 6 (by decide))) (s:=s) (u:=u) (t:=t)
    rfl (table_eq r.1) result data.perms
  have pc : t.pc = sitePC s.pc (afterIP v6) := done.2.1.trans (ip_return s.pc v6)
  have view := entry_update_view child result
  have rows := (stack_old_entries entry (u:=u) (spilled_frame entry 6 (by decide)) r.1).2
  have source : Discv5.EntrySet.ARM64.input u = addressRow s v6 := address_row entry v6
  have address : Discv5.EntrySet.ARM64.countAddress u = Discv5.EntrySet.ARM64.countAddress s := by
    simp [Discv5.EntrySet.ARM64.countAddress,Discv5.EntrySet.ARM64.stateAddress,ptr]
  have contents (n : Nat) : Discv5.EntrySet.ARM64.entries u t.mem n = Discv5.EntrySet.ARM64.entries s t.mem n := by
    unfold Discv5.EntrySet.ARM64.entries
    apply List.map_inj_left.mpr
    intro i _
    simp only [Discv5.EntrySet.ARM64.readSlot,Discv5.EntrySet.ARM64.oldByte,
      Discv5.EntrySet.ARM64.slotAddress,Discv5.EntrySet.ARM64.tableAddress,
      Discv5.EntrySet.ARM64.stateAddress,ptr]
  have resultCode := result.1
  rw [rows,source] at resultCode
  have count := view.1
  rw [rows,source,address] at count
  have tableView := view.2.1
  rw [rows,source,contents] at tableView
  have tableGrant := data.reads (Discv5.EntrySet.ARM64.table u) (by simp [Discv5.EntrySet.ARM64.readRegions])
  rw [table_eq r.1] at tableGrant
  have stackGrant := data.reads (Discv5.EntrySet.ARM64.stack u) (by simp [Discv5.EntrySet.ARM64.readRegions])
  rw [child_stack_eq (s:=s) (u:=u) rfl] at stackGrant
  have upper (a : Address) (there : (piece (stack s) 96 112).Contains a) :
      t.mem.cells a = (spilled s).cells a := by
    apply data.outside
    · rw [child_stack_eq (s:=s) (u:=u) rfl]
      exact fun hit => child_stack_disjoint entry hit there
    · rw [table_eq ptr]
      intro tableHit
      have stackHit := piece_contains (stack_valid entry) (by change 96+112≤208; decide) there
      exact entry.stackApart (table s) (by simp) _ stackHit tableHit
  have compare : SavedFrame s t.mem := by
    have old := saved_frame_before_calls entry
    have cells (k : Nat) (fit : k<12) (j : Nat) (narrow : j<8) :
        t.mem.cells (slot (localSP s) k+BitVec.ofNat 64 j) = (spilled s).cells (slot (localSP s) k+BitVec.ofNat 64 j) := by
      apply upper
      unfold slot piece
      rw [local_base,BitVec.add_assoc,← BitVec.ofNat_add]
      exact Discv5.Bucket.ARM64.offset_in
        (Discv5.EntrySet.ARM64.piece_valid _ (stack_valid entry) (by change 96+112 ≤ 208; decide)
          (by change 96<208; decide)) (by omega : 8*k+j<112)
    refine ⟨frame.caller entry,?_,?_⟩
    · intro k fit
      exact Discv5.Bucket.ARM64.read64_same (cells k fit)
    · intro k fit
      unfold Memory.canRead
      rw [Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ (cells k fit),
        Discv5.ENREndpoint.ARM64.noLazy_same _ _ (cells k fit)]
      exact old.grants k fit
  refine ⟨t,trace,start.append call,?_,bound,done⟩
  exact ⟨⟨frame.caller entry,done.2.2,pc⟩,sp,frame,
    abi 19 (by decide) (by decide),abi 20 (by decide) (by decide),abi 24 (by decide) (by decide),
    resultCode,count,tableView,tableGrant,stackGrant,compare,upper,⟨trace,done⟩⟩

end Discv5.SetEndpoint.ARM64
