import Proofs.Discv5SessionPutARM64EntryLength
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (stack firstPushed pushed sp_aligned)

def saveEvents (s : State) : Nat → List Access
  | 0 => []
  | n+1 => saveEvents s n ++
      [⟨s.pc+BitVec.ofNat 64 (4*(n+2)),none,some ((stack s).base+BitVec.ofNat 64 (16*(n+1)),16)⟩]

theorem prologue_saves_trace (n : Nat) {base stop : Address} {s : State} (bound : n ≤ 5)
    (running : s.status = .Running) (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, 2 ≤ i.val → i.val ≤ 6 → sitePC base i ≠ stop)
    (loans : ∀ k, 0 < k → k < 6 → ImageLoaded base (pushed s k).mem ∧
      (pushed s k).spAligned = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)) 8 = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)+8#64) 8 = true) :
    Replay base stop (pushed s 1) (saveEvents s n) (pushed s (n+1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have first := ih (by omega)
    have grants := loans (n+1) (by omega) (by omega)
    have next := prologue_pair (n+1) (by omega) (by omega) grants.1 running pc
      (stops ⟨n+2,by omega⟩ (by change 2 ≤ n+2; omega) (by change n+2 ≤ 6; omega))
      grants.2.1 grants.2.2.1 grants.2.2.2
    simpa [saveEvents] using first.append next

def prologueEvents (s : State) (base : Address) : List Access :=
  [⟨s.pc,none,some (s.sp-96#64,16)⟩,⟨sitePC base (1 : Site),none,none⟩] ++ saveEvents s 5

theorem prologue_complete_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 6 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    Replay base stop s (prologueEvents s base) (pushed s 6) := by
  have sa : (stack s).base.toNat % 16 = 0 := by
    change (s.sp-96#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le lower]
    simp only [BitVec.toNat_ofNat]
    omega
  have loans := prologue_loans loaded separate sa writable
  have left : s.mem.canWrite (s.sp-96#64) 8 = true := by
    have w := writable 0 (by decide)
    simpa [stack] using w
  have right : s.mem.canWrite (s.sp-96#64+8#64) 8 = true := by
    have w := writable 1 (by decide)
    simpa [stack] using w
  have first := prologue_first loaded running pc (pc ▸ stops 0 (by decide)) (sp_aligned aligned) left right
  have fp := prologue_fp loans.1 running pc (stops 1 (by decide))
  have rest := prologue_saves_trace 5 (by decide) running pc (fun i _ hi => stops i hi) loans.2
  simpa [prologueEvents] using (first.append fp).append rest

theorem prologue_events_public {a b : State} {base : Address}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp) : prologueEvents a base = prologueEvents b base := by
  have saves : ∀ n, saveEvents a n = saveEvents b n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [saveEvents,ih,pc,stack,sp]
  simp [prologueEvents,pc,sp,saves]


def argEvents (base : Address) (start : Nat) : Nat → List Access
  | 0 => []
  | k+1 => ⟨base + BitVec.ofNat 64 (4*(7+start)),none,none⟩ :: argEvents base (start+1) k

theorem arg_run_trace (k : Nat) : ∀ (start : Nat) {base stop : Address} {s : State}
    (bound : start+k ≤ 8), ImageLoaded base s.mem → s.status = .Running →
    s.pc = sitePC base ⟨7+start,by omega⟩ →
    (∀ i : Site, 7 ≤ i.val → i.val ≤ 14 → sitePC base i ≠ stop) →
    ∃ t, Replay base stop s (argEvents base start k) t ∧ t.pc = sitePC base ⟨7+start+k,by omega⟩ ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t = argApply start k s := by
  induction k with
  | zero =>
    intro start base stop s bound loaded running pc stops
    exact ⟨s,.done _,by simpa [argEvents] using pc,rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    intro start base stop s bound loaded running pc stops
    let i : Fin 8 := ⟨start,by omega⟩
    let site : Site := ⟨7+start,by omega⟩
    let next : Site := ⟨7+(start+1),by omega⟩
    let op := argInstr i
    let u := argStep i s
    have dec : instructions[site.val]! = op := arg_decodes i
    have fetched : (program base).fetchMem s.mem s.pc = some op := by rw [pc]; simpa only [dec] using fetch_image loaded site
    have effect : (program base).evalInst op s = u := arg_step_effect base i s
    have frame := arg_step_frame i s
    have upc : u.pc = sitePC base next := by
      rw [frame.1,pc]
      simp only [sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
      congr 1
    have um : u.mem = s.mem := frame.2.1
    have us : u.status = s.status := frame.2.2.1
    have usp : u.sp = s.sp := frame.2.2.2
    obtain ⟨t,rest,tpc,tm,ts,tsp,teq⟩ := ih (start+1) (by omega) (um ▸ loaded) (us.trans running) upc stops
    have first : Replay base stop s [observe s op] u := by
      have h := Replay.next running (pc ▸ stops site (by change 7 ≤ 7+start; omega) (by change 7+start ≤ 14; omega)) fetched
        (Replay.done ((program base).evalInst op s))
      simpa only [effect] using h
    have event : observe s op = ⟨sitePC base site,none,none⟩ := by
      simp [op,argInstr,observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,pc,site]
    rw [event] at first
    refine ⟨t,?_,?_,tm.trans um,ts.trans us,tsp.trans usp,?_⟩
    · simpa [argEvents,site,sitePC] using first.append rest
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tpc
    · simpa [argApply,show start < 8 by omega] using teq


theorem entry_to_find_call_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ∃ t, Replay base stop s (prologueEvents s base ++ argEvents base 0 8) t ∧ t.pc = sitePC base (15 : Site) ∧
      t.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6) ∧
      t.sp = (Discv5.Bucket.ARM64.stack s).base ∧ t.status = s.status ∧
      t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 19) = s.readReg64 .x1 ∧
      t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧
      t.readReg64 (.gpr 21) = s.readReg64 .x3 ∧
      t.readReg64 (.gpr 22) = s.readReg64 .x4 ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
      t.readReg64 .x2 = s.readReg64 .x2 ∧
      ∀ k < 6,
        t.mem.read64 (Discv5.Bucket.ARM64.slot (Discv5.Bucket.ARM64.stack s).base (2*k)) =
          s.readReg64 (Discv5.Bucket.ARM64.saveOrder k).1 ∧
        t.mem.read64 (Discv5.Bucket.ARM64.slot (Discv5.Bucket.ARM64.stack s).base (2*k+1)) =
          s.readReg64 (Discv5.Bucket.ARM64.saveOrder k).2 := by
  have run := prologue_complete_trace loaded running pc (fun i hi => stops i (by omega)) lower aligned separate writable
  let u := Discv5.Bucket.ARM64.pushed s 6
  have image : ImageLoaded base u.mem := prologue_image_after 6 (by decide) loaded separate
  have live : u.status = .Running := running
  have upc : u.pc = sitePC base (7 : Site) := by
    have pc0 : s.pc = base := by simpa [sitePC] using pc
    simp [u,Discv5.Bucket.ARM64.pushed,State.setPC,pc0,sitePC]
    rfl
  have midStops : ∀ i : Site, 7 ≤ i.val → i.val ≤ 14 → sitePC base i ≠ stop := by
    intro i _ hi; exact stops i hi
  obtain ⟨t,rest,tpc,mem,status,sp,eq⟩ := arg_run_trace 8 0 (by decide) image live upc midStops
  have vals := arg_values u
  rw [← eq] at vals
  have values : t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 19) = s.readReg64 .x1 ∧ t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧
      t.readReg64 (.gpr 21) = s.readReg64 .x3 ∧ t.readReg64 (.gpr 22) = s.readReg64 .x4 ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 := by
    simpa [u,Discv5.Bucket.ARM64.pushed,State.readReg64,State.writeReg64,State.setPC,State.setMem,
      RegFile.read,RegFile.write] using vals
  obtain ⟨v28,v19,v20,v21,v22,v0,v1,v2⟩ := values
  refine ⟨t,Replay.append run rest,tpc,mem,sp,status,v28,v19,v20,v21,v22,v0,v1,v2,?_⟩
  intro k hk
  rw [mem]
  exact Discv5.Bucket.ARM64.saved_pair s 6 (by decide) hk



theorem entry_public_trace {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (0 : Site)) (pb : b.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lowerA : 96 ≤ a.sp.toNat) (lowerB : 96 ≤ b.sp.toNat)
    (alignedA : a.sp.toNat % 16 = 0) (alignedB : b.sp.toNat % 16 = 0)
    (separateA : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack a).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (separateB : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack b).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writableA : ∀ k < 12, a.mem.canWrite ((stack a).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (writableB : ∀ k < 12, b.mem.canWrite ((stack b).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (sp : a.sp = b.sp) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (15 : Site) ∧ tb.pc = sitePC base (15 : Site) ∧
      ta.sp = tb.sp ∧
      ta.readReg64 (.gpr 28) = a.readReg64 .x0 ∧ tb.readReg64 (.gpr 28) = b.readReg64 .x0 ∧
      ta.readReg64 (.gpr 19) = a.readReg64 .x1 ∧ tb.readReg64 (.gpr 19) = b.readReg64 .x1 ∧
      ta.readReg64 (.gpr 20) = a.readReg64 .x2 ∧ tb.readReg64 (.gpr 20) = b.readReg64 .x2 ∧
      ta.readReg64 (.gpr 21) = a.readReg64 .x3 ∧ tb.readReg64 (.gpr 21) = b.readReg64 .x3 ∧
      ta.readReg64 (.gpr 22) = a.readReg64 .x4 ∧ tb.readReg64 (.gpr 22) = b.readReg64 .x4 := by
  obtain ⟨ta,runA,tapc,_,tasp,_,a28,a19,a20,a21,a22,_,_,_,_⟩ :=
    entry_to_find_call_trace la ra pa stops lowerA alignedA separateA writableA
  obtain ⟨tb,runB,tbpc,_,tbsp,_,b28,b19,b20,b21,b22,_,_,_,_⟩ :=
    entry_to_find_call_trace lb rb pb stops lowerB alignedB separateB writableB
  have eq : prologueEvents a base = prologueEvents b base := prologue_events_public (pa.trans pb.symm) sp
  refine ⟨_,ta,tb,runA,?_,tapc,tbpc,?_,a28,b28,a19,b19,a20,b20,a21,b21,a22,b22⟩
  · rw [eq]; exact runB
  · simpa [stack,sp] using tasp.trans (by simpa [stack,sp] using tbsp.symm)

theorem entry_public_trace_state {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (0 : Site)) (pb : b.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lowerA : 96 ≤ a.sp.toNat) (lowerB : 96 ≤ b.sp.toNat)
    (alignedA : a.sp.toNat % 16 = 0) (alignedB : b.sp.toNat % 16 = 0)
    (separateA : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack a).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (separateB : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack b).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writableA : ∀ k < 12, a.mem.canWrite ((stack a).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (writableB : ∀ k < 12, b.mem.canWrite ((stack b).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (sp : a.sp = b.sp) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      trace = prologueEvents a base ++ argEvents base 0 8 ∧
      ta.pc = sitePC base (15 : Site) ∧ tb.pc = sitePC base (15 : Site) ∧
      ta.sp = tb.sp ∧
      ta.readReg64 (.gpr 28) = a.readReg64 .x0 ∧ tb.readReg64 (.gpr 28) = b.readReg64 .x0 ∧
      ta.readReg64 (.gpr 19) = a.readReg64 .x1 ∧ tb.readReg64 (.gpr 19) = b.readReg64 .x1 ∧
      ta.readReg64 (.gpr 20) = a.readReg64 .x2 ∧ tb.readReg64 (.gpr 20) = b.readReg64 .x2 ∧
      ta.readReg64 (.gpr 21) = a.readReg64 .x3 ∧ tb.readReg64 (.gpr 21) = b.readReg64 .x3 ∧
      ta.readReg64 (.gpr 22) = a.readReg64 .x4 ∧ tb.readReg64 (.gpr 22) = b.readReg64 .x4 ∧
      ta.mem = a.mem.writeBytes (stack a).base (Discv5.Bucket.ARM64.savedBytes a 6) ∧
      tb.mem = b.mem.writeBytes (stack b).base (Discv5.Bucket.ARM64.savedBytes b 6) ∧
      ta.sp = (stack a).base ∧ tb.sp = (stack b).base ∧ ta.status = a.status ∧ tb.status = b.status ∧
      ta.readReg64 .x0 = a.readReg64 .x0 ∧ tb.readReg64 .x0 = b.readReg64 .x0 ∧
      ta.readReg64 .x1 = a.readReg64 .x1 ∧ tb.readReg64 .x1 = b.readReg64 .x1 ∧
      ta.readReg64 .x2 = a.readReg64 .x2 ∧ tb.readReg64 .x2 = b.readReg64 .x2 := by
  obtain ⟨ta,runA,tapc,memA,tasp,statusA,a28,a19,a20,a21,a22,a0,a1,a2,_⟩ :=
    entry_to_find_call_trace la ra pa stops lowerA alignedA separateA writableA
  obtain ⟨tb,runB,tbpc,memB,tbsp,statusB,b28,b19,b20,b21,b22,b0,b1,b2,_⟩ :=
    entry_to_find_call_trace lb rb pb stops lowerB alignedB separateB writableB
  have eq : prologueEvents a base = prologueEvents b base := prologue_events_public (pa.trans pb.symm) sp
  refine ⟨_,ta,tb,runA,?_,rfl,tapc,tbpc,?_,a28,b28,a19,b19,a20,b20,a21,b21,a22,b22,memA,memB,tasp,tbsp,statusA,statusB,a0,b0,a1,b1,a2,b2⟩
  · rw [eq]; exact runB
  · simpa [stack,sp] using tasp.trans (by simpa [stack,sp] using tbsp.symm)


end Discv5.SessionPut.ARM64
