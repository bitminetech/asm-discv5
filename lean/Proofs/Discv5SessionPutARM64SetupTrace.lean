import Proofs.Discv5SessionPutARM64ScanTrace
import Proofs.Discv5SessionPutARM64SelectionBound
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def setupEvents (base : Address) (start : Nat) : Nat → List Access
  | 0 => []
  | n+1 => ⟨base+BitVec.ofNat 64 (4*(19+start)),none,none⟩ :: setupEvents base (start+1) n

theorem setup_observe (s : State) (i : Fin 7) : observe s setupOps[i.val]! = ⟨s.pc,none,none⟩ := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases h with h|h|h|h|h|h|h <;>
    simp [h,setupOps,observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe]

theorem setup_run_trace (k : Nat) : ∀ (start : Nat) {base stop : Address} {s : State}
    (bound : start+k ≤ 7), ImageLoaded base s.mem → s.status = .Running →
    s.pc = sitePC base ⟨19+start, by omega⟩ →
    (∀ i : Site, 19 ≤ i.val → i.val ≤ 25 → sitePC base i ≠ stop) →
    ∃ trace t, Replay base stop s trace t ∧ trace = setupEvents base start k ∧
      t.pc = sitePC base ⟨19+start+k, by omega⟩ ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t = setupApply base start k s := by
  induction k with
  | zero =>
      intro start base stop s bound loaded running pc stops
      exact ⟨[], s, .done s, rfl, by simpa using pc, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
      intro start base stop s bound loaded running pc stops
      let i : Fin 7 := ⟨start, by omega⟩
      let site : Site := ⟨19+start, by omega⟩
      let next : Site := ⟨19+(start+1), by omega⟩
      let op := setupOps[i.val]!
      let u := (program base).evalInst op s
      have code : instructions[site.val]! = op := setup_decodes i
      have fetched : (program base).fetchMem s.mem s.pc = some op := by
        rw [pc]
        simpa only [code] using fetch_image loaded site
      have frame := setup_op_frame base s op (setup_member i)
      have upc : u.pc = sitePC base next := by
        rw [frame.1, pc]
        simp only [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 1
      have urun : u.status = .Running := frame.2.2.1.trans running
      have umem : u.mem = s.mem := frame.2.1
      have usp : u.sp = s.sp := frame.2.2.2
      obtain ⟨tail,t,rest,teq,tpc,tm,ts,tsp,tstate⟩ := ih (start+1) (by omega) (umem ▸ loaded) urun upc stops
      have first : Replay base stop s [observe s op] u :=
        .next running (pc ▸ stops site (by change 19 ≤ 19+start; omega) (by change 19+start ≤ 25; omega)) fetched (.done _)
      refine ⟨observe s op :: tail,t,first.append rest,by simp only [setupEvents,teq,op,setup_observe,pc,sitePC],?_,tm.trans umem,ts.trans frame.2.2.1,tsp.trans usp,?_⟩
      · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tpc
      · exact tstate


theorem setup_and_scan_trace {base stop : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (19 : Site))
    (stops : ∀ i : Site, 19 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (readable : ∀ j < 256, s.mem.canRead (scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) 8 = true)
    (values : ∀ j < 256, s.mem.read64 (scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) = (slots j).marker) :
    ∃ trace t, Replay base stop s trace t ∧ trace = setupEvents base 0 7 ++ scanEvents base (s.readReg64 (.gpr 9) + 0x30db0#64) slots 255 0 0 ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) (chooseFreeOrOldest slots 256 0 0) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have setupStops : ∀ i : Site, 19 ≤ i.val → i.val ≤ 25 → sitePC base i ≠ stop := by
    intro i low high; exact stops i low (by omega)
  obtain ⟨head,u,first,headEq,upc,um,us,usp,ueq⟩ := setup_run_trace 7 0 (by decide) loaded running pc setupStops
  have uv := setup_values base s
  rw [← ueq] at uv
  have table23 : u.readReg64 (.gpr 23) = scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) 0 := by
    simpa [scanSlot] using uv.1
  have table25 : u.readReg64 (.gpr 25) = scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) 0 := by
    simpa [scanSlot] using uv.2.1
  have count : u.readReg64 (.gpr 24) = BitVec.ofNat 64 (255+1) := uv.2.2.1
  have uread : ∀ j < 256, u.mem.canRead (scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) 8 = true := by
    rw [um]; exact readable
  have uvalues : ∀ j < 256, u.mem.read64 (scanSlot (s.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) = (slots j).marker := by
    rw [um]; exact values
  have scanStops : ∀ i : Site, 26 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop := by
    intro i low high; exact stops i (by omega) high
  obtain ⟨tail,t,last,tailEq,tpc,t23,tm,ts,tsp,kept⟩ := scan_loop_trace 255 slots 0 0 (by decide) (by decide)
    (um ▸ loaded) (us.trans running) upc scanStops uread uvalues table23 count table25
  refine ⟨head ++ tail,t,first.append last,by simp only [headEq,tailEq],tpc,t23,tm.trans um,ts.trans us,tsp.trans usp,?_⟩
  intro r nr9 nr10 nr23 nr24 nr25
  exact (kept r nr9 nr10 nr23 nr24 nr25).trans (uv.2.2.2 r nr10 nr23 nr24 nr25)


theorem missing_scan_trace {base stop : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (18 : Site))
    (stops : ∀ i : Site, 18 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (scratchRead : s.mem.canRead (s.readReg64 (.gpr 28) + 8#64) 8 = true)
    (readable : ∀ j < 256, s.mem.canRead (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) j + 64#64) 8 = true)
    (values : ∀ j < 256, s.mem.read64 (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) j + 64#64) = (slots j).marker) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (18 : Site),some (s.readReg64 (.gpr 28)+8#64,8),none⟩] ++ setupEvents base 0 7 ++ scanEvents base (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) slots 255 0 0 ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) (chooseFreeOrOldest slots 256 0 0) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let state := s.mem.read64 (s.readReg64 (.gpr 28)+8#64)
  let u := writeAt s 9 state (s.pc+4#64)
  have upc : u.pc = sitePC base (19 : Site) := by
    change s.pc+4#64 = _
    rw [pc]; simp only [sitePC]; bv_omega
  have um : u.mem = s.mem := rfl
  have us : u.status = .Running := running
  have u9 : u.readReg64 (.gpr 9) = state := write_same s 9 _ _ (by decide)
  have first := scan_state_load loaded running pc (pc ▸ stops 18 (by decide) (by decide)) scratchRead
  have scanStops : ∀ i : Site, 19 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop := by
    intro i low high; exact stops i (by omega) high
  have uread : ∀ j < 256, u.mem.canRead (scanSlot (u.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) 8 = true := by
    rw [um,u9]; exact readable
  have uvalues : ∀ j < 256, u.mem.read64 (scanSlot (u.readReg64 (.gpr 9) + 0x30db0#64) j + 64#64) = (slots j).marker := by
    rw [um,u9]; exact values
  obtain ⟨tail,t,last,tailEq,tpc,t23,tm,ts,tsp,kept⟩ := setup_and_scan_trace slots (um ▸ loaded) us upc scanStops uread uvalues
  refine ⟨_,t,first.append last,by simp only [tailEq,u9,pc,state,List.cons_append,List.nil_append],tpc,?_,tm.trans um,ts,tsp,?_⟩
  · simpa only [u9] using t23
  · intro r nr9 nr10 nr23 nr24 nr25
    exact (kept r nr9 nr10 nr23 nr24 nr25).trans (write_other s 9 r state (s.pc+4#64) nr9)


structure MissingScanReady (base stop : Address) (s : State) (slots : Nat → Discv5.SessionFind.Slot) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = sitePC base (18 : Site)
  stops : ∀ i : Site, 18 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop
  scratchRead : s.mem.canRead (s.readReg64 (.gpr 28)+8#64) 8 = true
  readable : ∀ j < 256, s.mem.canRead (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) 8 = true
  values : ∀ j < 256, s.mem.read64 (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) = (slots j).marker

theorem missing_scan_public_trace {base stop : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot}
    (ha : MissingScanReady base stop a aslots) (hb : MissingScanReady base stop b bslots)
    (ctx : a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (table : a.mem.read64 (a.readReg64 (.gpr 28)+8#64) = b.mem.read64 (b.readReg64 (.gpr 28)+8#64))
    (markers : ∀ i < 256, (aslots i).marker = (bslots i).marker) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (35 : Site) ∧ tb.pc = sitePC base (35 : Site) ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) := by
  obtain ⟨trace,ta,run,eq,tpc,ta23,_⟩ := missing_scan_trace aslots ha.loaded ha.running ha.pc ha.stops ha.scratchRead ha.readable ha.values
  obtain ⟨other,tb,run2,eq2,upc,tb23,_⟩ := missing_scan_trace bslots hb.loaded hb.running hb.pc hb.stops hb.scratchRead hb.readable hb.values
  have scanEq := scanEvents_marker_only_bounded base (b.mem.read64 (b.readReg64 (.gpr 28)+8#64)+0x30db0#64) aslots bslots markers 255 0 0 (by decide) (by decide)
  have same : trace = other := by rw [eq,eq2,table,ctx,scanEq]
  refine ⟨trace,ta,tb,run,?_,tpc,upc,?_⟩
  · rw [same]; exact run2
  · rw [ta23,tb23,table,choose_marker_only_bounded aslots bslots markers 256 0 0 (by decide) (by decide)]


theorem select_after_find_trace {base stop : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (16 : Site))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (scratchRead : s.readReg64 .x0 = 0#64 → s.mem.canRead (s.readReg64 (.gpr 28) + 8#64) 8 = true)
    (readable : s.readReg64 .x0 = 0#64 → ∀ j < 256, s.mem.canRead (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) j + 64#64) 8 = true)
    (values : s.readReg64 .x0 = 0#64 → ∀ j < 256, s.mem.read64 (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) j + 64#64) = (slots j).marker) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (16 : Site),none,none⟩,⟨sitePC base (17 : Site),none,none⟩] ++ (if s.readReg64 .x0 = 0#64 then [⟨sitePC base (18 : Site),some (s.readReg64 (.gpr 28)+8#64,8),none⟩] ++ setupEvents base 0 7 ++ scanEvents base (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) slots 255 0 0 else []) ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = (if s.readReg64 .x0 = 0#64 then
        scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64) + 0x30db0#64) (chooseFreeOrOldest slots 256 0 0)
        else s.readReg64 .x0) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let initial := writeAt s 23 (s.readReg64 .x0) (sitePC base (17 : Site))
  let dest := if s.readReg64 .x0 = 0#64 then sitePC base (18 : Site) else sitePC base (35 : Site)
  let u := initial.setPC dest
  have first := find_result_branch loaded running pc (stops 16 (by decide) (by decide)) (stops 17 (by decide) (by decide))
  have um : u.mem = s.mem := rfl
  have us : u.status = s.status := rfl
  have usp : u.sp = s.sp := rfl
  have u28 : u.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := write_other s 23 28 _ _ (by decide)
  by_cases missing : s.readReg64 .x0 = 0#64
  · have upc : u.pc = sitePC base (18 : Site) := by simp [u, dest, State.setPC, missing]
    have scanStops : ∀ i : Site, 18 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop := by
      intro i low high; exact stops i (by omega) high
    have sr : u.mem.canRead (u.readReg64 (.gpr 28)+8#64) 8 = true := by rw [um,u28]; exact scratchRead missing
    have rd : ∀ j < 256, u.mem.canRead (scanSlot (u.mem.read64 (u.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) 8 = true := by
      rw [um,u28]; exact readable missing
    have vs : ∀ j < 256, u.mem.read64 (scanSlot (u.mem.read64 (u.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) = (slots j).marker := by
      rw [um,u28]; exact values missing
    obtain ⟨tail,t,run,traceEq,tpc,t23,tm,ts,tsp,kept⟩ := missing_scan_trace slots (um ▸ loaded) (us.trans running) upc scanStops sr rd vs
    refine ⟨_,t,first.1.append run,by simp only [traceEq,if_pos missing,um,u28],tpc,?_,tm.trans um,ts.trans us,tsp.trans usp,?_⟩
    · simpa only [if_pos missing,um,u28] using t23
    · intro r nr9 nr10 nr23 nr24 nr25
      exact (kept r nr9 nr10 nr23 nr24 nr25).trans (write_other s 23 r _ _ nr23)
  · refine ⟨_,u,first.1,by simp only [if_neg missing,List.append_nil],?_,?_,um,us,usp,?_⟩
    · simp [u, dest, State.setPC, missing]
    · simpa only [if_neg missing] using first.2.1
    · intro r _ _ nr23 _ _
      exact write_other s 23 r _ _ nr23


structure SelectReady (base stop : Address) (s : State) (slots : Nat → Discv5.SessionFind.Slot) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = sitePC base (16 : Site)
  stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop
  scratchRead : s.readReg64 .x0 = 0#64 → s.mem.canRead (s.readReg64 (.gpr 28)+8#64) 8 = true
  readable : s.readReg64 .x0 = 0#64 → ∀ j < 256, s.mem.canRead (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) 8 = true
  values : s.readReg64 .x0 = 0#64 → ∀ j < 256, s.mem.read64 (scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) = (slots j).marker

theorem select_after_find_public_trace {base stop : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot}
    (ha : SelectReady base stop a aslots) (hb : SelectReady base stop b bslots)
    (result : a.readReg64 .x0 = b.readReg64 .x0)
    (ctx : a.readReg64 .x0 = 0#64 → a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (table : a.readReg64 .x0 = 0#64 → a.mem.read64 (a.readReg64 (.gpr 28)+8#64) = b.mem.read64 (b.readReg64 (.gpr 28)+8#64))
    (markers : a.readReg64 .x0 = 0#64 → ∀ i < 256, (aslots i).marker = (bslots i).marker) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (35 : Site) ∧ tb.pc = sitePC base (35 : Site) ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧
      ta.mem = a.mem ∧ tb.mem = b.mem ∧ ta.status = a.status ∧ tb.status = b.status ∧ ta.sp = a.sp ∧ tb.sp = b.sp ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        ta.readReg64 (.gpr r) = a.readReg64 (.gpr r) ∧ tb.readReg64 (.gpr r) = b.readReg64 (.gpr r)) := by
  obtain ⟨trace,ta,run,eq,tpc,ta23,am,ast,asp,akept⟩ := select_after_find_trace aslots ha.loaded ha.running ha.pc ha.stops ha.scratchRead ha.readable ha.values
  obtain ⟨other,tb,run2,eq2,upc,tb23,bm,bst,bsp,bkept⟩ := select_after_find_trace bslots hb.loaded hb.running hb.pc hb.stops hb.scratchRead hb.readable hb.values
  have same : trace = other := by
    rw [eq,eq2,← result]
    by_cases missing : a.readReg64 .x0 = 0#64
    · simp only [if_pos missing]
      rw [table missing,ctx missing,scanEvents_marker_only_bounded base (b.mem.read64 (b.readReg64 (.gpr 28)+8#64)+0x30db0#64) aslots bslots (markers missing) 255 0 0 (by decide) (by decide)]
    · simp only [if_neg missing]
  refine ⟨trace,ta,tb,run,?_,tpc,upc,?_,am,bm,ast,bst,asp,bsp,?_⟩
  · rw [same]; exact run2
  · rw [ta23,tb23,← result]
    by_cases missing : a.readReg64 .x0 = 0#64
    · simp only [if_pos missing]
      rw [table missing,choose_marker_only_bounded aslots bslots (markers missing) 256 0 0 (by decide) (by decide)]
    · simp only [if_neg missing]
  · intro r h9 h10 h23 h24 h25
    exact ⟨akept r h9 h10 h23 h24 h25, bkept r h9 h10 h23 h24 h25⟩

end Discv5.SessionPut.ARM64
