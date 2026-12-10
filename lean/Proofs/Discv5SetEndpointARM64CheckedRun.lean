import Proofs.Discv5SetEndpointARM64CapacityExample
import Equal.Discv5EntrySetARM64
import Equal.Discv5StoreBEARM64

namespace Discv5.SetEndpoint.ARM64

open Arm64

/-- The endpoint execution uses the verified contracts for the actual linked
table update and big-endian store implementations. -/
theorem checked_run {s : State} (entry : Entry s) : ∃ t events, Run s t events :=
  executed entry _root_.ARM64.discv5_entry_set.equal _root_.ARM64.discv5_store_be.equal

/-- Every completed execution has the checked reference result, preserved ABI,
and the same finite retirement bound as the constructed execution. -/
theorem checked_completed {s t : State} {events : List Event}
    (entry : Entry s) (done : Completed s t events) : Run s t events := by
  obtain ⟨u, trace, run⟩ := checked_run entry
  obtain ⟨rfl, rfl⟩ := completed_unique entry run.completed done
  exact run

theorem checked_effects {s t : State} {events : List Event}
    (done : Completed s t events) :
    Discv5.EntrySet.ARM64.otherState t = Discv5.EntrySet.ARM64.otherState s :=
  replay_effects _root_.ARM64.discv5_entry_set.equal _root_.ARM64.discv5_store_be.equal done.1

/-- A disjoint peer region retains its bytes and permissions throughout the
completed call's final state. This frame is a building block for, but does not
alone establish, an interleaving or peer-concurrency theorem. -/
theorem checked_peer_frame {s t : State} {events : List Event}
    (entry : Entry s) (done : Completed s t events) (peer : Discv5.Baseline.Region)
    (stackApart : (stack s).Disjoint peer) (tableApart : (table s).Disjoint peer) :
    ∀ a, peer.Contains a → t.mem.cells a = s.mem.cells a ∧ t.mem.perm a = s.mem.perm a := by
  have frame := (checked_completed entry done).result.2.2.2
  intro a inside
  exact ⟨frame.outside a (fun h => stackApart a h inside) (fun h => tableApart a h inside), frame.perms a⟩

/-- Unknown address families take the same public path when code, stack,
and endpoint addresses agree. Endpoint contents need not otherwise agree. -/
theorem unknown_public_trace {s u t v : State} {events other : List Event}
    (es : Entry s) (eu : Entry u) (pc : s.pc = u.pc) (sp : s.sp = u.sp)
    (endpoint : s.readReg64 .x1 = u.readReg64 .x1)
    (sfour : family s ≠ 4#64) (ssix : family s ≠ 6#64)
    (ufour : family u ≠ 4#64) (usix : family u ≠ 6#64)
    (left : Completed s t events) (right : Completed u v other) : events = other := by
  obtain ⟨a, first, _, _, _, _⟩ := unknown_family es sfour ssix
  obtain ⟨b, second, _, _, _, _⟩ := unknown_family eu ufour usix
  have l := (completed_unique es left first).2
  have r := (completed_unique eu right second).2
  rw [l, r]
  simp [unknownTrace, setupEvents, saveEvents, dispatchEvents, finishTrace,
    restoreTrace, restoreAccess, marked, localSP, endpointRegion, pc, sp, endpoint, sfour, ufour]

/-- Unknown address families leave every table byte untouched. -/
theorem unknown_table_unchanged {s t : State} {events : List Event}
    (entry : Entry s) (four : family s ≠ 4#64) (six : family s ≠ 6#64)
    (done : Completed s t events) :
    t.readReg64 .x0 = 0#64 ∧ ∀ a, (table s).Contains a → t.mem.cells a = s.mem.cells a := by
  obtain ⟨u, complete, code, memory, _, _⟩ := unknown_family entry four six
  obtain ⟨rfl, _⟩ := completed_unique entry done complete
  refine ⟨code, ?_⟩
  intro a inside
  rw [memory]
  apply (spilled_frame entry 6 (by decide)).outside
  intro stack
  exact entry.stackApart (table s) (by simp) a stack inside

/-- The u64 value 65536 is nonzero, so it requests a UDP entry even though
its two stored low bytes are zero. -/
theorem wide_port_65536 {s : State} (ipv4 : family s = 4#64) (udp : port s = 65536#64) :
    requestedEntries s = [addressRow s false, ⟨EthLib.Networking.Enr.KEY_UDP.data.toList, [0, 0]⟩] := by
  simp [requestedEntries, ipv4, udp, abiIPv4Entries, ipv4_entries, abiPortBytes, addressRow]

/-- Every completed native execution at that value has the full-width ABI
reference result; the proof reaches the linked store and table implementations. -/
theorem checked_wide_port_65536 {s t : State} {events : List Event}
    (entry : Entry s) (done : Completed s t events)
    (ipv4 : family s = 4#64) (udp : port s = 65536#64) :
    let expected := update (Discv5.EntrySet.ARM64.oldEntries s)
      [addressRow s false, ⟨EthLib.Networking.Enr.KEY_UDP.data.toList, [0, 0]⟩]
    t.readReg64 .x0 = resultCode expected.1 ∧
      t.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) = BitVec.ofNat 64 expected.2.length ∧
      Discv5.EntrySet.ARM64.entries s t.mem expected.2.length = expected.2 := by
  have result := (checked_completed entry done).result
  simp only [Result, wide_port_65536 ipv4 udp] at result
  exact ⟨result.1, result.2.1, result.2.2.1⟩

/-- A full table can retain the successful address insertion when the later
port insertion fails. The enclosing record-change operation owns rollback. -/
theorem checked_partial_update {s : State} (entry : Entry s)
    (rows : Discv5.EntrySet.ARM64.oldEntries s = capacityExample)
    (ipv4 : family s = 4#64) (udp : port s = 81#64) :
    ∃ t events, Completed s t events ∧ t.readReg64 .x0 = 1#64 ∧
      t.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) = 16#64 ∧
      t.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) ≠
        s.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) :=
  capacityExample_native entry _root_.ARM64.discv5_entry_set.equal
    _root_.ARM64.discv5_store_be.equal rows ipv4 udp

end Discv5.SetEndpoint.ARM64
