import Proofs.Discv5SessionPutARM64Args
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (stack savedBytes saved_length firstPushed pushed saveOrder wordBytes savePair save_first save_offset add_imm sp_aligned write64_bytes append_word_pair)
set_option maxHeartbeats 1000000

theorem prologue_saves_length (n : Nat) {base stop : Address} {s : State} (bound : n ≤ 5)
    (running : s.status = .Running) (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, 2 ≤ i.val → i.val ≤ 6 → sitePC base i ≠ stop)
    (loans : ∀ k, 0 < k → k < 6 → ImageLoaded base (pushed s k).mem ∧
      (pushed s k).spAligned = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)) 8 = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)+8#64) 8 = true) :
    ∃ trace, Replay base stop (pushed s 1) trace (pushed s (n+1)) ∧ trace.length = n := by
  induction n with
  | zero => exact ⟨[],.done _,rfl⟩
  | succ n ih =>
    obtain ⟨first,run,len⟩ := ih (by omega)
    have grants := loans (n+1) (by omega) (by omega)
    have next := prologue_pair (n+1) (by omega) (by omega) grants.1 running pc
      (stops ⟨n+2,by omega⟩ (by change 2 ≤ n+2; omega) (by change n+2 ≤ 6; omega))
      grants.2.1 grants.2.2.1 grants.2.2.2
    exact ⟨_,Replay.append run next,by simp [len]⟩



theorem prologue_saved_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 6 → sitePC base i ≠ stop)
    (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp-96#64) 8 = true)
    (right : s.mem.canWrite (s.sp-96#64+8#64) 8 = true)
    (afterFirst : ImageLoaded base (firstPushed s).mem)
    (loans : ∀ k, 0 < k → k < 6 → ImageLoaded base (pushed s k).mem ∧
      (pushed s k).spAligned = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)) 8 = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)+8#64) 8 = true) :
    ∃ trace, Replay base stop s trace (pushed s 6) ∧ trace.length = 7 := by
  have first := prologue_first loaded running pc (pc ▸ stops 0 (by decide)) aligned left right
  have fp := prologue_fp afterFirst running pc (stops 1 (by decide))
  obtain ⟨tail,rest,len⟩ := prologue_saves_length 5 (by decide) running pc
    (fun i _ hi => stops i hi) loans
  exact ⟨_,Replay.append (Replay.append first fp) rest,by simpa using len⟩




theorem prologue_complete_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 6 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ∃ trace, Replay base stop s trace (pushed s 6) ∧ trace.length = 7 := by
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
  exact prologue_saved_length loaded running pc stops (sp_aligned aligned) left right loans.1 loans.2



theorem arg_run_length (k : Nat) : ∀ (start : Nat) {base stop : Address} {s : State}
    (bound : start+k ≤ 8), ImageLoaded base s.mem → s.status = .Running →
    s.pc = sitePC base ⟨7+start,by omega⟩ →
    (∀ i : Site, 7 ≤ i.val → i.val ≤ 14 → sitePC base i ≠ stop) →
    ∃ trace t, Replay base stop s trace t ∧ trace.length = k ∧ t.pc = sitePC base ⟨7+start+k,by omega⟩ ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t = argApply start k s := by
  induction k with
  | zero =>
    intro start base stop s bound loaded running pc stops
    exact ⟨[],s,.done _,rfl,by simpa using pc,rfl,rfl,rfl,rfl⟩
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
    obtain ⟨tail,t,rest,len,tpc,tm,ts,tsp,teq⟩ := ih (start+1) (by omega) (um ▸ loaded) (us.trans running) upc stops
    have first : Replay base stop s [observe s op] u := by
      have h := Replay.next running (pc ▸ stops site (by change 7 ≤ 7+start; omega) (by change 7+start ≤ 14; omega)) fetched
        (Replay.done ((program base).evalInst op s))
      simpa only [effect] using h
    refine ⟨_,t,Replay.append first rest,by simp [len],?_,tm.trans um,ts.trans us,tsp.trans usp,?_⟩
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tpc
    · simpa [argApply,show start < 8 by omega] using teq



theorem entry_to_find_call_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ trace.length = 15 ∧ t.pc = sitePC base (15 : Site) ∧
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
  obtain ⟨first,run,firstlen⟩ := prologue_complete_length loaded running pc (fun i hi => stops i (by omega)) lower aligned separate writable
  let u := Discv5.Bucket.ARM64.pushed s 6
  have image : ImageLoaded base u.mem := prologue_image_after 6 (by decide) loaded separate
  have live : u.status = .Running := running
  have upc : u.pc = sitePC base (7 : Site) := by
    have pc0 : s.pc = base := by simpa [sitePC] using pc
    simp [u,Discv5.Bucket.ARM64.pushed,State.setPC,pc0,sitePC]
    rfl
  have midStops : ∀ i : Site, 7 ≤ i.val → i.val ≤ 14 → sitePC base i ≠ stop := by
    intro i _ hi; exact stops i hi
  obtain ⟨tail,t,rest,taillen,tpc,mem,status,sp,eq⟩ := arg_run_length 8 0 (by decide) image live upc midStops
  have vals := arg_values u
  rw [← eq] at vals
  have values : t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 19) = s.readReg64 .x1 ∧ t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧
      t.readReg64 (.gpr 21) = s.readReg64 .x3 ∧ t.readReg64 (.gpr 22) = s.readReg64 .x4 ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 := by
    simpa [u,Discv5.Bucket.ARM64.pushed,State.readReg64,State.writeReg64,State.setPC,State.setMem,
      RegFile.read,RegFile.write] using vals
  obtain ⟨v28,v19,v20,v21,v22,v0,v1,v2⟩ := values
  refine ⟨_,t,Replay.append run rest,by simp [firstlen,taillen],tpc,mem,sp,status,v28,v19,v20,v21,v22,v0,v1,v2,?_⟩
  intro k hk
  rw [mem]
  exact Discv5.Bucket.ARM64.saved_pair s 6 (by decide) hk


end Discv5.SessionPut.ARM64
