import Proofs.Discv5SessionPutARM64Calls
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

theorem key_pair_first {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (43 : Site))
    (stop43 : sitePC base (43 : Site) ≠ stop) (stop44 : sitePC base (44 : Site) ≠ stop)
    (rd0 : s.mem.canRead (s.readReg64 (.gpr 21)) 8 = true)
    (rd1 : s.mem.canRead (s.readReg64 (.gpr 21) + 8#64) 8 = true)
    (wr0 : s.mem.canWrite (s.readReg64 (.gpr 23) + 72#64) 8 = true)
    (wr1 : s.mem.canWrite (s.readReg64 (.gpr 23) + 72#64 + 8#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧
      trace = [⟨sitePC base (43 : Site), some (s.readReg64 (.gpr 21),16), none⟩,
        ⟨sitePC base (44 : Site), none, some (s.readReg64 (.gpr 23)+72#64,16)⟩] ∧
      t.pc = sitePC base (45 : Site) ∧
      t.mem = (s.mem.write64 (s.readReg64 (.gpr 23)+72#64) (s.mem.read64 (s.readReg64 (.gpr 21)))).write64
        (s.readReg64 (.gpr 23)+72#64+8#64) (s.mem.read64 (s.readReg64 (.gpr 21)+8#64)) ∧
      t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  simp [State.readReg64, RegFile.read] at rd0 rd1 wr0 wr1
  let a : Instr := .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 0)
  let b : Instr := .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 23) 72)
  let u := (program base).evalInst a s
  let t := (program base).evalInst b u
  have da : instructions[43]! = a := by decide +kernel
  have db : instructions[44]! = b := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [da] using fetch_image loaded (43 : Site)
  have ue : u = ((s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 (.gpr 21)))).writeReg64 (.gpr 10)
      (s.mem.read64 (s.readReg64 (.gpr 21)+8#64))).advancePC := by
    simp [u,a,program,Program.evalInst,execInstWithSvc,execLdp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
      State.readReg64,State.writeReg,RegFile.read,Memory.readSized,rd0,rd1]
  have upc : u.pc = sitePC base (44 : Site) := by rw [ue]; simp [State.advancePC,State.setPC,State.writeReg64,pc,sitePC]; bv_omega
  have um : u.mem = s.mem := by rw [ue]; rfl
  have us : u.status = .Running := by rw [ue]; exact running
  have f2 : (program base).fetchMem u.mem u.pc = some b := by rw [upc,um]; simpa only [db] using fetch_image loaded (44 : Site)
  have replay : Replay base stop s [observe s a, observe u b] t :=
    .next running (pc ▸ stop43) f1 (.next us (upc ▸ stop44) f2 (.done _))
  refine ⟨_,t,replay,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [observe, Discv5.SessionFind.ARM64.observe, Discv5.Bucket.ARM64.observe,
      a,b,ue,evalAddrMode,State.readReg64,State.writeReg64,State.advancePC,State.setPC,
      RegFile.read,RegFile.write,pc,sitePC]
    bv_omega
  all_goals
    simp [t,b,program,Program.evalInst,execInstWithSvc,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
      ue,State.readReg64,State.writeReg64,State.advancePC,State.setPC,State.setMem,
      RegFile.read,RegFile.write,Memory.writeSized,wr0,wr1,pc,sitePC] <;> try bv_omega
theorem key_pair_second {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (45 : Site))
    (stop45 : sitePC base (45 : Site) ≠ stop) (stop46 : sitePC base (46 : Site) ≠ stop)
    (rd0 : s.mem.canRead (s.readReg64 (.gpr 22)) 8 = true)
    (rd1 : s.mem.canRead (s.readReg64 (.gpr 22) + 8#64) 8 = true)
    (wr0 : s.mem.canWrite (s.readReg64 (.gpr 23) + 88#64) 8 = true)
    (wr1 : s.mem.canWrite (s.readReg64 (.gpr 23) + 88#64 + 8#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧
      trace = [⟨sitePC base (45 : Site), some (s.readReg64 (.gpr 22),16), none⟩,
        ⟨sitePC base (46 : Site), none, some (s.readReg64 (.gpr 23)+88#64,16)⟩] ∧
      t.pc = sitePC base (47 : Site) ∧
      t.mem = (s.mem.write64 (s.readReg64 (.gpr 23)+88#64) (s.mem.read64 (s.readReg64 (.gpr 22)))).write64
        (s.readReg64 (.gpr 23)+88#64+8#64) (s.mem.read64 (s.readReg64 (.gpr 22)+8#64)) ∧
      t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  simp [State.readReg64, RegFile.read] at rd0 rd1 wr0 wr1
  let a : Instr := .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 22) 0)
  let b : Instr := .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 23) 88)
  let u := (program base).evalInst a s
  let t := (program base).evalInst b u
  have da : instructions[45]! = a := by decide +kernel
  have db : instructions[46]! = b := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [da] using fetch_image loaded (45 : Site)
  have ue : u = ((s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 (.gpr 22)))).writeReg64 (.gpr 10)
      (s.mem.read64 (s.readReg64 (.gpr 22)+8#64))).advancePC := by
    simp [u,a,program,Program.evalInst,execInstWithSvc,execLdp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
      State.readReg64,State.writeReg,RegFile.read,Memory.readSized,rd0,rd1]
  have upc : u.pc = sitePC base (46 : Site) := by rw [ue]; simp [State.advancePC,State.setPC,State.writeReg64,pc,sitePC]; bv_omega
  have um : u.mem = s.mem := by rw [ue]; rfl
  have us : u.status = .Running := by rw [ue]; exact running
  have f2 : (program base).fetchMem u.mem u.pc = some b := by rw [upc,um]; simpa only [db] using fetch_image loaded (46 : Site)
  have replay : Replay base stop s [observe s a, observe u b] t :=
    .next running (pc ▸ stop45) f1 (.next us (upc ▸ stop46) f2 (.done _))
  refine ⟨_,t,replay,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [observe, Discv5.SessionFind.ARM64.observe, Discv5.Bucket.ARM64.observe,
      a,b,ue,evalAddrMode,State.readReg64,State.writeReg64,State.advancePC,State.setPC,
      RegFile.read,RegFile.write,pc,sitePC]
    bv_omega
  all_goals
    simp [t,b,program,Program.evalInst,execInstWithSvc,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
      ue,State.readReg64,State.writeReg64,State.advancePC,State.setPC,State.setMem,
      RegFile.read,RegFile.write,Memory.writeSized,wr0,wr1,pc,sitePC] <;> try bv_omega

theorem key_writes_image {base : Address} {mem : Memory} {a b x y : Address}
    (loaded : ImageLoaded base mem)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within a 8 (sitePC base i + BitVec.ofNat 64 j) ∧
      ¬Discv5.Zero.ARM64.Within b 8 (sitePC base i + BitVec.ofNat 64 j)) :
    ImageLoaded base ((mem.write64 a x).write64 b y) := by
  intro i
  obtain ⟨aligned,exec,word⟩ := loaded i
  refine ⟨aligned,?_,?_⟩
  · have perms : ((mem.write64 a x).write64 b y).perm = mem.perm := by
      funext p
      rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm,
        Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm]
    simpa [Memory.canExec,Memory.allPerm,perms] using exec
  · apply (Discv5.Bucket.ARM64.read32_agrees (before := mem) ?_).trans word
    intro j hj
    rw [Discv5.Bucket.ARM64.write64_outside _ _ _ _ (separate i j hj).2,
      Discv5.Bucket.ARM64.write64_outside _ _ _ _ (separate i j hj).1]

def firstKeyMem (s : State) : Memory :=
  (s.mem.write64 (s.readReg64 (.gpr 23)+72#64) (s.mem.read64 (s.readReg64 (.gpr 21)))).write64
    (s.readReg64 (.gpr 23)+72#64+8#64) (s.mem.read64 (s.readReg64 (.gpr 21)+8#64))

theorem both_key_pairs {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (43 : Site))
    (stops : ∀ i : Site, 43 ≤ i.val → i.val ≤ 46 → sitePC base i ≠ stop)
    (rd0 : s.mem.canRead (s.readReg64 (.gpr 21)) 8 = true)
    (rd1 : s.mem.canRead (s.readReg64 (.gpr 21) + 8#64) 8 = true)
    (wr0 : s.mem.canWrite (s.readReg64 (.gpr 23) + 72#64) 8 = true)
    (wr1 : s.mem.canWrite (s.readReg64 (.gpr 23) + 72#64 + 8#64) 8 = true)
    (codeSeparate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23) + 72#64) 8 (sitePC base i + BitVec.ofNat 64 j) ∧
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23) + 72#64 + 8#64) 8 (sitePC base i + BitVec.ofNat 64 j))
    (secondLoans :
      (firstKeyMem s).canRead (s.readReg64 (.gpr 22)) 8 = true ∧
      (firstKeyMem s).canRead (s.readReg64 (.gpr 22)+8#64) 8 = true ∧
      (firstKeyMem s).canWrite (s.readReg64 (.gpr 23)+88#64) 8 = true ∧
      (firstKeyMem s).canWrite (s.readReg64 (.gpr 23)+88#64+8#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (47 : Site) ∧
      trace = [⟨sitePC base (43 : Site), some (s.readReg64 (.gpr 21),16), none⟩,
        ⟨sitePC base (44 : Site), none, some (s.readReg64 (.gpr 23)+72#64,16)⟩,
        ⟨sitePC base (45 : Site), some (s.readReg64 (.gpr 22),16), none⟩,
        ⟨sitePC base (46 : Site), none, some (s.readReg64 (.gpr 23)+88#64,16)⟩] ∧
      t.mem = ((firstKeyMem s).write64 (s.readReg64 (.gpr 23)+88#64) ((firstKeyMem s).read64 (s.readReg64 (.gpr 22)))).write64
        (s.readReg64 (.gpr 23)+88#64+8#64) ((firstKeyMem s).read64 (s.readReg64 (.gpr 22)+8#64)) ∧
      t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  dsimp only [firstKeyMem] at secondLoans ⊢
  obtain ⟨first,u,run,tr,upc,mem,status,usp,_,r22,r23,r28⟩ :=
    key_pair_first loaded running pc (stops 43 (by decide) (by decide)) (stops 44 (by decide) (by decide)) rd0 rd1 wr0 wr1
  have image : ImageLoaded base u.mem := mem ▸ key_writes_image loaded codeSeparate
  have urun : u.status = .Running := status.trans running
  have r0 : u.mem.canRead (u.readReg64 (.gpr 22)) 8 = true := by rw [mem,r22]; exact secondLoans.1
  have r1 : u.mem.canRead (u.readReg64 (.gpr 22)+8#64) 8 = true := by rw [mem,r22]; exact secondLoans.2.1
  have w0 : u.mem.canWrite (u.readReg64 (.gpr 23)+88#64) 8 = true := by rw [mem,r23]; exact secondLoans.2.2.1
  have w1 : u.mem.canWrite (u.readReg64 (.gpr 23)+88#64+8#64) 8 = true := by rw [mem,r23]; exact secondLoans.2.2.2
  obtain ⟨last,v,run2,tr2,vpc,vmem,vs,vsp,_,_,v23,v28⟩ := key_pair_second image urun upc
    (stops 45 (by decide) (by decide)) (stops 46 (by decide) (by decide)) r0 r1 w0 w1
  refine ⟨_,v,Replay.append run run2,vpc,?_,?_,vs.trans status,vsp.trans usp,v23.trans r23,v28.trans r28⟩
  · rw [tr,tr2,r22,r23]; rfl
  · simpa only [mem,r22,r23] using vmem

theorem counter_store {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (47 : Site)) (outside : s.pc ≠ stop)
    (wr : s.mem.canWrite (s.readReg64 (.gpr 23)+104#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (48 : Site) ∧
      trace = [⟨sitePC base (47 : Site),none,some (s.readReg64 (.gpr 23)+104#64,8)⟩] ∧
      t.mem = s.mem.write64 (s.readReg64 (.gpr 23)+104#64) 0#64 ∧
      t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  let a : Instr := .str .X64 .xzr (.Offset (.gpr 23) 104)
  let t := (program base).evalInst a s
  have da : instructions[47]! = a := by decide +kernel
  have f : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [da] using fetch_image loaded (47 : Site)
  have run : Replay base stop s [observe s a] t := .next running outside f (.done _)
  simp [State.readReg64,RegFile.read] at wr
  refine ⟨_,t,run,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp [t,a,observe,program,Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,evalAddrMode,State.readReg64,State.writeReg64,State.advancePC,State.setPC,State.setMem,
      RegFile.read,RegFile.write,Memory.writeSized,wr,pc,sitePC] <;> try bv_omega

end Discv5.SessionPut.ARM64
