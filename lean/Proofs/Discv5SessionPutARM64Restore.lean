import Proofs.Discv5SessionPutARM64ClockWrite
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (loadPair load_offset load_last sp_aligned)
set_option linter.unusedSimpArgs false

def restoreOps : List Instr :=
  [.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)]

theorem restore_decodes (i : Fin 5) : instructions[53+i.val]! = restoreOps[i.val]! := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases h with h|h|h|h|h <;> simp [h,instructions,Image.arm64Words,restoreOps,decode] <;> decide +kernel

theorem restore_effect (s : State) (i : Fin 5)
    (aligned : s.spAligned = true)
    (readable : ∀ k < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8*k)) 8 = true) :
    let t := (program 0).evalInst restoreOps[i.val]! s
    t.pc = s.pc + 4#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 := by
  have al : s.sp &&& 15#64 = 0#64 := by
    apply beq_iff_eq.mp
    exact aligned
  have r0 := readable 0 (by decide)
  have r1 := readable 1 (by decide)
  have r2 := readable 2 (by decide)
  have r3 := readable 3 (by decide)
  have r4 := readable 4 (by decide)
  have r5 := readable 5 (by decide)
  have r6 := readable 6 (by decide)
  have r7 := readable 7 (by decide)
  have r8 := readable 8 (by decide)
  have r9 := readable 9 (by decide)
  have r10 := readable 10 (by decide)
  have r11 := readable 11 (by decide)
  simp only [Nat.reduceMul, BitVec.ofNat_eq_ofNat] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases h with h|h|h|h|h <;>
    simp [h,restoreOps,program,Program.evalInst,Program.ofWords,execInstWithSvc,execLdp,checkAddrSPAligned,
      checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.spAligned,al,State.readReg64,
      State.writeReg,State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,
      Memory.readSized,BitVec.add_assoc,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]

def restoreApply (base : Address) (start : Nat) : Nat → State → State
  | 0, s => s
  | k+1, s => restoreApply base (start+1) k ((program base).evalInst restoreOps[start]! s)

theorem restore_run (k : Nat) : ∀ (start : Nat) {base stop : Address} {s : State}
    (bound : start+k ≤ 5), ImageLoaded base s.mem → s.status = .Running →
    s.pc = sitePC base ⟨53+start, by omega⟩ →
    s.spAligned = true →
    (∀ j < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 = true) →
    (∀ i : Site, 53 ≤ i.val → i.val ≤ 57 → sitePC base i ≠ stop) →
    ∃ trace t, Replay base stop s trace t ∧
      t.pc = sitePC base ⟨53+start+k, by omega⟩ ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t = restoreApply base start k s := by
  induction k with
  | zero =>
    intro start base stop s bound loaded running pc aligned readable stops
    exact ⟨[],s,.done _,by simpa using pc,rfl,rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    intro start base stop s bound loaded running pc aligned readable stops
    let i : Fin 5 := ⟨start, by omega⟩
    let site : Site := ⟨53+start, by omega⟩
    let next : Site := ⟨53+(start+1), by omega⟩
    let op := restoreOps[i.val]!
    let u := (program base).evalInst op s
    have code : instructions[site.val]! = op := restore_decodes i
    have fetched : (program base).fetchMem s.mem s.pc = some op := by
      rw [pc]; simpa only [code] using fetch_image loaded site
    have frame : u.pc = s.pc + 4#64 ∧ u.mem = s.mem ∧ u.sp = s.sp ∧ u.status = s.status ∧
        u.readReg64 .x0 = s.readReg64 .x0 := restore_effect s i aligned readable
    have upc : u.pc = sitePC base next := by
      rw [frame.1, pc]
      simp only [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
    have um : u.mem = s.mem := frame.2.1
    have us : u.status = s.status := frame.2.2.2.1
    have usp : u.sp = s.sp := frame.2.2.1
    have ux0 : u.readReg64 .x0 = s.readReg64 .x0 := frame.2.2.2.2
    have ua : u.spAligned = true := by simpa [State.spAligned,usp] using aligned
    have ur : ∀ j < 12, u.mem.canRead (u.sp + BitVec.ofNat 64 (8*j)) 8 = true := by
      simpa only [um,usp] using readable
    obtain ⟨tail,t,rest,tpc,tm,ts,tsp,tx0,teq⟩ := ih (start+1) (by omega) (um ▸ loaded) (us.trans running) upc ua ur stops
    have first : Replay base stop s [observe s op] u :=
      .next running (pc ▸ stops site (by change 53 ≤ 53+start; omega) (by change 53+start ≤ 57; omega)) fetched (.done _)
    refine ⟨observe s op :: tail,t,first.append rest,?_,tm.trans um,ts.trans us,tsp.trans usp,tx0.trans ux0,?_⟩
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tpc
    · exact teq


theorem restore_apply_regs (base : Address) (s : State)
    (aligned : s.spAligned = true)
    (readable : ∀ j < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 = true) :
    let t := restoreApply base 0 5 s
    t.readReg64 (.gpr 19) = s.mem.read64 (s.sp + 16#64) ∧
    t.readReg64 (.gpr 20) = s.mem.read64 (s.sp + 24#64) ∧
    t.readReg64 (.gpr 21) = s.mem.read64 (s.sp + 32#64) ∧
    t.readReg64 (.gpr 22) = s.mem.read64 (s.sp + 40#64) ∧
    t.readReg64 (.gpr 23) = s.mem.read64 (s.sp + 48#64) ∧
    t.readReg64 (.gpr 24) = s.mem.read64 (s.sp + 56#64) ∧
    t.readReg64 (.gpr 25) = s.mem.read64 (s.sp + 64#64) ∧
    t.readReg64 (.gpr 26) = s.mem.read64 (s.sp + 72#64) ∧
    t.readReg64 (.gpr 27) = s.mem.read64 (s.sp + 80#64) ∧
    t.readReg64 (.gpr 28) = s.mem.read64 (s.sp + 88#64) := by
  have al : s.sp &&& 15#64 = 0#64 := by
    apply beq_iff_eq.mp
    exact aligned
  have r2 := readable 2 (by decide)
  have r3 := readable 3 (by decide)
  have r4 := readable 4 (by decide)
  have r5 := readable 5 (by decide)
  have r6 := readable 6 (by decide)
  have r7 := readable 7 (by decide)
  have r8 := readable 8 (by decide)
  have r9 := readable 9 (by decide)
  have r10 := readable 10 (by decide)
  have r11 := readable 11 (by decide)
  simp only [Nat.reduceMul] at r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  simp [restoreApply,restoreOps,program,Program.evalInst,Program.ofWords,execInstWithSvc,execLdp,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.spAligned,al,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,
    Memory.readSized,BitVec.add_assoc,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]

theorem restore_top_return {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (58 : Site))
    (stop58 : s.pc ≠ stop) (stop59 : sitePC base (59 : Site) ≠ stop)
    (aligned : s.spAligned = true) (rd0 : s.mem.canRead s.sp 8 = true)
    (rd1 : s.mem.canRead (s.sp+8#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = s.mem.read64 (s.sp+8#64) ∧
      t.sp = s.sp + 96#64 ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 29) = s.mem.read64 s.sp ∧
      t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
      t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
      t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) ∧
      t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26) ∧
      t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27) ∧
      t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  let a : Instr := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)
  let b : Instr := .ret .lr
  let u := (program base).evalInst a s
  let t := (program base).evalInst b u
  have da : instructions[58]! = a := by decide +kernel
  have db : instructions[59]! = b := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [da] using fetch_image loaded (58 : Site)
  have ue : u = (loadPair (s.writeReg64 .sp (s.sp+96#64)) s.sp (.gpr 29) .lr).advancePC := load_last base s aligned rd0 rd1
  have upc : u.pc = sitePC base (59 : Site) := by rw [ue]; simp [loadPair,State.writeReg64,State.advancePC,State.setPC,pc,sitePC]; bv_omega
  have um : u.mem = s.mem := by rw [ue]; rfl
  have us : u.status = .Running := by rw [ue]; exact running
  have f2 : (program base).fetchMem u.mem u.pc = some b := by rw [upc,um]; simpa only [db] using fetch_image loaded (59 : Site)
  have replay : Replay base stop s [observe s a,observe u b] t := .next running stop58 f1 (.next us (upc ▸ stop59) f2 (.done _))
  refine ⟨_,t,replay,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [t,b,ue,loadPair,program,Program.evalInst,execInstWithSvc,State.readReg64,State.writeReg64,
      State.advancePC,State.setPC,RegFile.read,RegFile.write]


theorem restore_and_return {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (53 : Site))
    (stops : ∀ i : Site, 53 ≤ i.val → i.val ≤ 59 → sitePC base i ≠ stop)
    (aligned : s.spAligned = true)
    (readable : ∀ j < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = s.mem.read64 (s.sp+8#64) ∧
      t.sp = s.sp + 96#64 ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 29) = s.mem.read64 s.sp ∧
      t.readReg64 (.gpr 19) = s.mem.read64 (s.sp + 16#64) ∧
      t.readReg64 (.gpr 20) = s.mem.read64 (s.sp + 24#64) ∧
      t.readReg64 (.gpr 21) = s.mem.read64 (s.sp + 32#64) ∧
      t.readReg64 (.gpr 22) = s.mem.read64 (s.sp + 40#64) ∧
      t.readReg64 (.gpr 23) = s.mem.read64 (s.sp + 48#64) ∧
      t.readReg64 (.gpr 24) = s.mem.read64 (s.sp + 56#64) ∧
      t.readReg64 (.gpr 25) = s.mem.read64 (s.sp + 64#64) ∧
      t.readReg64 (.gpr 26) = s.mem.read64 (s.sp + 72#64) ∧
      t.readReg64 (.gpr 27) = s.mem.read64 (s.sp + 80#64) ∧
      t.readReg64 (.gpr 28) = s.mem.read64 (s.sp + 88#64) := by
  have subStops : ∀ i : Site, 53 ≤ i.val → i.val ≤ 57 → sitePC base i ≠ stop := by
    intro i lo hi; exact stops i lo (by omega)
  obtain ⟨first,u,run,upc,mem,status,sp,x0,state⟩ := restore_run 5 0 (by decide) loaded running pc aligned readable subStops
  have regs := restore_apply_regs base s aligned readable
  rw [← state] at regs
  obtain ⟨r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ := regs
  have image : ImageLoaded base u.mem := mem ▸ loaded
  have urun : u.status = .Running := status.trans running
  have ua : u.spAligned = true := by simpa [State.spAligned,sp] using aligned
  have rd0 : u.mem.canRead u.sp 8 = true := by
    have h := readable 0 (by decide)
    simpa [mem,sp] using h
  have rd1 : u.mem.canRead (u.sp+8#64) 8 = true := by
    have h := readable 1 (by decide)
    simpa [mem,sp] using h
  obtain ⟨last,t,run2,tpc,tsp,tm,ts,tx0,fp,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28⟩ := restore_top_return image urun upc
    (upc ▸ stops 58 (by decide) (by decide)) (stops 59 (by decide) (by decide)) ua rd0 rd1
  exact ⟨_,t,Replay.append run run2,by simpa only [mem,sp] using tpc,
    by simpa only [sp] using tsp,tm.trans mem,ts.trans status,tx0.trans x0,
    by simpa only [mem,sp] using fp,q19.trans r19,q20.trans r20,q21.trans r21,q22.trans r22,q23.trans r23,q24.trans r24,q25.trans r25,q26.trans r26,q27.trans r27,q28.trans r28⟩

end Discv5.SessionPut.ARM64
