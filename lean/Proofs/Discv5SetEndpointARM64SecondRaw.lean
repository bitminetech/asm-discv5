import Proofs.Discv5SetEndpointARM64FirstRaw
import Proofs.Discv5SetEndpointARM64Positive
import Equal.Discv5StoreBEARM64

namespace Discv5.SetEndpoint.ARM64

open Arm64 Discv5.Baseline

/-- The linked UDP update's bytes, expressed in the caller's table coordinates
and in the table state immediately after the address update. -/
theorem udp_call_before_bytes {initial before s : State} (entry : Entry initial) {v6 : Bool}
    (ip : IPDone initial before v6) (stored : StoredPort initial before s v6)
    (nonzero : port initial ≠ 0#64) :
    ∃ (t : State) (events : List Discv5.EntrySet.ARM64.Event),
      Replay initial.pc (continuation initial) s
        (([44,45,46,47,48,49].map (marked initial)) ++ events.map Event.entrySet) t ∧
      Discv5.EntrySet.ARM64.Completed (udpLinked initial s) t events ∧
      ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
        Discv5.EntrySet.ARM64.oldByte initial t.mem slot off =
          Discv5.EntrySet.outputByte (afterEndpoint initial v6).1 (portRow initial v6)
            (Discv5.EntrySet.ARM64.oldByte initial before.mem)
            (afterAddress initial v6).2.length slot off := by
  let u := udpLinked initial s
  have prelude :=  udp_prefix entry stored.cursor
  have childEntry := udp_entry entry ip stored
  obtain ⟨t, events, call, done, result, _, _, _, _⟩ :=
    call_table_with_reads (initial:=initial) (s:=u) _root_.ARM64.discv5_entry_set.equal
      (i:=49) (Or.inr (Or.inr rfl)) rfl rfl childEntry
  have ptr : u.readReg64 .x0 = initial.readReg64 .x0 := (udp_registers stored).1
  have rows := retained_rows entry ip stored
  have input : Discv5.EntrySet.ARM64.input u = portRow initial v6 := udp_pair entry stored nonzero
  have cells (a : Address) (there : (table initial).Contains a) : u.mem.cells a = before.mem.cells a := by
    change s.mem.cells a = before.mem.cells a
    rw [stored.mem]
    apply written_at_port entry
    intro hit
    exact entry.stackApart (table initial) (by simp) a (port_buffer_stack entry hit) there
  have same (i : Nat) (fit : i < Discv5.EntrySet.capacity) (j : Nat)
      (inside : j < Discv5.EntrySet.slotSize) :
      Discv5.EntrySet.ARM64.oldByte u u.mem i j =
        Discv5.EntrySet.ARM64.oldByte initial before.mem i j := by
    have base : Discv5.EntrySet.ARM64.oldByte u u.mem i j =
        Discv5.EntrySet.ARM64.oldByte initial u.mem i j := by
      simp only [Discv5.EntrySet.ARM64.oldByte, Discv5.EntrySet.ARM64.slotAddress,
        Discv5.EntrySet.ARM64.tableAddress, Discv5.EntrySet.ARM64.stateAddress, ptr]
    exact base.trans (table_byte_eq entry cells fit inside)
  refine ⟨t, events, prelude.append call, done, ?_⟩
  intro slot fit off inside
  have raw := result.2.2.2.1 slot fit off inside
  have base : Discv5.EntrySet.ARM64.oldByte u t.mem slot off =
      Discv5.EntrySet.ARM64.oldByte initial t.mem slot off := by
    simp only [Discv5.EntrySet.ARM64.oldByte, Discv5.EntrySet.ARM64.slotAddress,
      Discv5.EntrySet.ARM64.tableAddress, Discv5.EntrySet.ARM64.stateAddress, ptr]
  rw [base, rows.2, input, rows.1] at raw
  change Discv5.EntrySet.ARM64.oldByte initial t.mem slot off =
    Discv5.EntrySet.outputByte (afterEndpoint initial v6).1 (portRow initial v6)
      (Discv5.EntrySet.ARM64.oldByte u u.mem) (afterAddress initial v6).2.length slot off at raw
  exact raw.trans (outputByte_agrees _ _ _ _ _ _ _ fit inside same)

/-- Compose the two call-site byte guarantees into the byte-exact endpoint
reference, including the case where either update reports a full table. -/
theorem compose_endpoint_bytes {initial before t : State} (v6 : Bool)
    (first : ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.ARM64.oldByte initial before.mem slot off =
        Discv5.EntrySet.outputByte (afterAddress initial v6).1 (addressRow initial v6)
          (Discv5.EntrySet.ARM64.oldByte initial initial.mem)
          (Discv5.EntrySet.ARM64.count initial) slot off)
    (second : ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.ARM64.oldByte initial t.mem slot off =
        Discv5.EntrySet.outputByte (afterEndpoint initial v6).1 (portRow initial v6)
          (Discv5.EntrySet.ARM64.oldByte initial before.mem)
          (afterAddress initial v6).2.length slot off) :
    ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.ARM64.oldByte initial t.mem slot off =
        (rawUpdate (Discv5.EntrySet.ARM64.oldEntries initial)
          (Discv5.EntrySet.ARM64.oldByte initial initial.mem)
          [addressRow initial v6, portRow initial v6]).bytes slot off := by
  intro slot fit off inside
  rw [second slot fit off inside]
  have size : (Discv5.EntrySet.ARM64.oldEntries initial).length = Discv5.EntrySet.ARM64.count initial := by
    simp [Discv5.EntrySet.ARM64.oldEntries, Discv5.EntrySet.ARM64.entries]
  change Discv5.EntrySet.outputByte (afterEndpoint initial v6).1 (portRow initial v6)
      (Discv5.EntrySet.ARM64.oldByte initial before.mem) (afterAddress initial v6).2.length slot off =
    Discv5.EntrySet.outputByte (afterEndpoint initial v6).1 (portRow initial v6)
      (Discv5.EntrySet.outputByte (afterAddress initial v6).1 (addressRow initial v6)
        (Discv5.EntrySet.ARM64.oldByte initial initial.mem)
        (Discv5.EntrySet.ARM64.oldEntries initial).length) (afterAddress initial v6).2.length slot off
  rw [size]
  exact outputByte_agrees _ _ _ _ _ _ _ fit inside first

/-- A complete nonzero-port execution has the byte-exact two-update result. -/
theorem positive_raw_execution {s : State} (entry : Entry s) (v6 : Bool)
    (known : family s = if v6 then 6#64 else 4#64) (nonzero : port s ≠ 0#64) :
    ∃ t events, Completed s t events ∧
      ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
        Discv5.EntrySet.ARM64.oldByte s t.mem slot off =
          (rawUpdate (Discv5.EntrySet.ARM64.oldEntries s)
            (Discv5.EntrySet.ARM64.oldByte s s.mem) [addressRow s v6, portRow s v6]).bytes slot off := by
  obtain ⟨config, ca⟩ := configure entry
  obtain ⟨dispatched, cb⟩ := dispatch entry ca
  obtain ⟨before, _, first, ip, _, _⟩ := address_call entry _root_.ARM64.discv5_entry_set.equal v6 known cb
  obtain ⟨storedState, _, be, stored, _, _⟩ := store_port entry _root_.ARM64.discv5_store_be.equal v6 ip nonzero
  obtain ⟨udpState, _, udp, changed, _, done⟩ :=
    udp_call entry _root_.ARM64.discv5_entry_set.equal ip stored nonzero
  obtain ⟨other, _, _, otherDone, raw⟩ := udp_call_before_bytes entry ip stored nonzero
  have equal := (Discv5.EntrySet.ARM64.completed_unique (udp_entry entry ip stored) done otherDone).1
  have firstBytes := ip_done_bytes entry known ip
  have secondBytes : ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.ARM64.oldByte s udpState.mem slot off =
        Discv5.EntrySet.outputByte (afterEndpoint s v6).1 (portRow s v6)
          (Discv5.EntrySet.ARM64.oldByte s before.mem) (afterAddress s v6).2.length slot off := by
    rw [equal]
    exact raw
  obtain ⟨t, tail, pc, live, _, _, _, mem⟩ := positive_finish entry known nonzero changed
  have path := (prologue entry).append (config.append (dispatched.append (first.append (be.append (udp.append tail)))))
  refine ⟨t, _, ⟨path, pc, live⟩, ?_⟩
  rw [mem]
  exact compose_endpoint_bytes v6 firstBytes secondBytes

/-- A zero port performs only the address update, byte for byte. -/
theorem zero_raw_execution {s : State} (entry : Entry s) (v6 : Bool)
    (known : family s = if v6 then 6#64 else 4#64) (zero : port s = 0#64) :
    ∃ t events, Completed s t events ∧
      ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
        Discv5.EntrySet.ARM64.oldByte s t.mem slot off =
          (rawUpdate (Discv5.EntrySet.ARM64.oldEntries s)
            (Discv5.EntrySet.ARM64.oldByte s s.mem) [addressRow s v6]).bytes slot off := by
  obtain ⟨config, ca⟩ := configure entry
  obtain ⟨dispatched, cb⟩ := dispatch entry ca
  obtain ⟨before, _, first, ip, _, _⟩ := address_call entry _root_.ARM64.discv5_entry_set.equal v6 known cb
  have firstBytes := ip_done_bytes entry known ip
  obtain ⟨t, tail, pc, live, _, _, _, mem⟩ := zero_port_finish entry v6 known zero ip
  have path := (prologue entry).append (config.append (dispatched.append (first.append tail)))
  refine ⟨t, _, ⟨path, pc, live⟩, ?_⟩
  intro slot fit off inside
  rw [mem]
  have size : (Discv5.EntrySet.ARM64.oldEntries s).length = Discv5.EntrySet.ARM64.count s := by
    simp [Discv5.EntrySet.ARM64.oldEntries, Discv5.EntrySet.ARM64.entries]
  change Discv5.EntrySet.ARM64.oldByte s before.mem slot off =
    Discv5.EntrySet.outputByte (afterAddress s v6).1 (addressRow s v6)
      (Discv5.EntrySet.ARM64.oldByte s s.mem) (Discv5.EntrySet.ARM64.oldEntries s).length slot off
  rw [size]
  exact firstBytes slot fit off inside

end Discv5.SetEndpoint.ARM64
