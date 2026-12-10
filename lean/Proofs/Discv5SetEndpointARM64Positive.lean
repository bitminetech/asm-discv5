import Proofs.Discv5SetEndpointARM64UDPInput
import Proofs.Discv5SetEndpointARM64ZeroPort

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot offset_in read64_same)
open Discv5.EntrySet.ARM64 (piece piece_valid)
open Discv5.Model.NodeCount.ARM64 (write_same)

set_option maxRecDepth 11000
set_option maxHeartbeats 2600000

def afterEndpoint (s : State) (v6 : Bool) : Discv5.EntrySet.Outcome × List Discv5.EntrySet.Entry :=
  Discv5.EntrySet.update (afterAddress s v6).2 (portRow s v6)

theorem SavedFrame.afterChild {initial s t : State} (entry : Entry initial)
    (saved : SavedFrame initial s.mem) (frame : Frame initial t.mem)
    (data : Discv5.EntrySet.ARM64.DataFrame s t.mem) (sp : s.sp = localSP initial)
    (tab : Discv5.EntrySet.ARM64.table s = table initial) :
    SavedFrame initial t.mem := by
  have cells (k j : Nat) (slotFit : k<12) (fit : j<8) :
      t.mem.cells (slot (localSP initial) k+BitVec.ofNat 64 j) =
        s.mem.cells (slot (localSP initial) k+BitVec.ofNat 64 j) := by
    have upper : (piece (stack initial) 96 112).Contains (slot (localSP initial) k+BitVec.ofNat 64 j) := by
      unfold slot piece
      rw [local_base,BitVec.add_assoc,← BitVec.ofNat_add]
      exact offset_in (piece_valid _ (stack_valid entry) (by change 96+112≤208; decide)
        (by change 96<208; decide)) (by change 8*k+j<112; omega)
    apply data.outside
    · rw [child_stack_eq sp]
      exact fun hit => child_stack_disjoint entry hit upper
    · rw [tab]
      intro tableHit
      have stackHit := piece_contains (stack_valid entry) (by change 96+112≤208; decide) upper
      exact entry.stackApart (table initial) (by simp) _ stackHit tableHit
  refine ⟨frame.caller entry,?_,?_⟩
  · intro k fit
    exact (read64_same (cells k · fit ·)).trans (saved.words k fit)
  · intro k fit
    unfold Memory.canRead
    rw [Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ (cells k · fit ·),
      Discv5.ENREndpoint.ARM64.noLazy_same _ _ (cells k · fit ·)]
    exact saved.grants k fit

structure UDPDone (initial t : State) (v6 : Bool) : Prop where
  cursor : Cursor initial 50 t
  sp : t.sp = localSP initial
  frame : Frame initial t.mem
  saved : SavedFrame initial t.mem
  previousStatus : t.readReg64 (.gpr 24) = Discv5.EntrySet.ARM64.returnCode (afterAddress initial v6).1
  status : t.readReg64 .x0 = Discv5.EntrySet.ARM64.returnCode (afterEndpoint initial v6).1
  count : t.mem.read64 (Discv5.EntrySet.ARM64.countAddress initial) = BitVec.ofNat 64 (afterEndpoint initial v6).2.length
  rows : Discv5.EntrySet.ARM64.entries initial t.mem (afterEndpoint initial v6).2.length = (afterEndpoint initial v6).2

theorem udp_call {initial s before : State} (entry : Entry initial) (checked : Equal Discv5.EntrySet.ARM64.requirements)
    {v6 : Bool} (ip : IPDone initial before v6) (stored : StoredPort initial before s v6)
    (nonzero : port initial ≠ 0#64) :
    ∃ (t : State) (events : List Discv5.EntrySet.ARM64.Event),
      Replay initial.pc (continuation initial) s
        (([44,45,46,47,48,49].map (marked initial)) ++ events.map Event.entrySet) t ∧
      UDPDone initial t v6 ∧ events.length ≤ 6500 ∧
      Discv5.EntrySet.ARM64.Completed (udpLinked initial s) t events := by
  let u := udpLinked initial s
  have first := udp_prefix entry stored.cursor
  have ready := udp_entry entry ip stored
  obtain ⟨t,events,called,done,result,bound,data,sp,abi⟩ :=
    call_table_with_reads (initial:=initial) (s:=u) checked (i:=49) (Or.inr (Or.inr rfl)) rfl rfl ready
  have ptr : u.readReg64 .x0 = initial.readReg64 .x0 := (udp_registers stored).1
  have frame := table_frame stored.frame (s:=initial) (u:=u) (t:=t) stored.sp (table_eq ptr) result data.perms
  have saved : SavedFrame initial u.mem := stored.saved
  have restored := saved.afterChild entry frame data stored.sp (table_eq ptr)
  have rows := (retained_rows entry ip stored).2
  have input := udp_pair entry stored nonzero
  have status := result.1
  rw [rows,input] at status
  have view := entry_update_view ready result
  have count := view.1
  have addr : Discv5.EntrySet.ARM64.countAddress u = Discv5.EntrySet.ARM64.countAddress initial := by
    unfold Discv5.EntrySet.ARM64.countAddress Discv5.EntrySet.ARM64.stateAddress
    rw [ptr]
  rw [rows,input,addr] at count
  have tableView := view.2.1
  rw [rows,input,entries_ptr_eq ptr] at tableView
  have here := done.2.1.trans (site_edge _ 49 50 4#64 (by decide))
  exact ⟨t,events,first.append called,
    ⟨⟨frame.caller entry,done.2.2,here⟩,sp.trans stored.sp,frame,restored,
      (abi 24 (by decide) (by decide)).trans stored.status,status,count,tableView⟩,bound,done⟩

theorem two_entry_update {s : State} (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (nonzero : port s ≠ 0#64) :
    update (Discv5.EntrySet.ARM64.oldEntries s) (requestedEntries s) =
      (decide ((afterAddress s v6).1 = .full) || decide ((afterEndpoint s v6).1 = .full),(afterEndpoint s v6).2) := by
  have writes : requestedEntries s = [addressRow s v6,portRow s v6] := by
    cases v6
    · change family s=4#64 at known
      unfold requestedEntries
      simp [known, abiIPv4Entries, ipv4_entries, nonzero, addressRow, portRow]
    · change family s=6#64 at known
      have distinct : ¬(6#64) = 4#64 := by decide
      unfold requestedEntries
      simp [known, distinct, abiIPv6Entries, ipv6_entries, nonzero, addressRow, portRow]
  rw [writes]
  rfl

theorem status_or (a b : Bool) : resultCode a ||| resultCode b = resultCode (a || b) := by
  cases a <;> cases b <;> decide

theorem positive_finish {initial s : State} (entry : Entry initial) {v6 : Bool}
    (known : family initial = if v6 then 6#64 else 4#64) (nonzero : port initial ≠ 0#64)
    (udp : UDPDone initial s v6) :
    ∃ t, Replay initial.pc (continuation initial) s ([marked initial 50,marked initial 51] ++ finishTrace initial) t ∧
      t.pc = continuation initial ∧ t.status = .Running ∧ t.sp = initial.sp ∧ Result initial t ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)) ∧
      t.mem = s.mem := by
  obtain ⟨merge,next⟩ := udp.cursor.mergeStatus (j:=51) entry rfl (by decide)
  obtain ⟨rc,ready⟩ := next.move (j:=52) entry 0 24 (by decide) rfl (by decide)
  have restore : AfterCursor initial 52 _ := ⟨ready.pc,ready.running,udp.saved,udp.sp⟩
  obtain ⟨t,tail,pc,sp,live,mem,code,kept,_,_⟩ := finish entry restore
  have expected : t.readReg64 .x0 = resultCode (decide ((afterAddress initial v6).1=.full) ||
      decide ((afterEndpoint initial v6).1=.full)) := by
    rw [code]
    apply Eq.trans (write_same _ 0 _ _ (by decide))
    rw [write_same _ 24 _ _ (by decide),udp.previousStatus,udp.status,result_code,result_code,status_or]
  have final : Result initial t := by
    unfold Result
    rw [two_entry_update v6 known nonzero,show t.mem = s.mem from mem]
    exact ⟨expected,udp.count,udp.rows,udp.frame⟩
  exact ⟨t,merge.append (rc.append tail),pc,live,sp,final,kept,mem⟩

end Discv5.SetEndpoint.ARM64
