import Proofs.Discv5SessionPutARM64Prologue
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_move)
set_option linter.unusedSimpArgs false

def argMoves : List (BitVec 5 × BitVec 5) :=
  [(28,0),(19,1),(20,2),(21,3),(22,4),(0,28),(1,19),(2,20)]
def argInstr (i : Fin 8) : Instr :=
  .logicalShift .W64 .ORR (.gpr (argMoves[i.val]!).1) .xzr (.gpr (argMoves[i.val]!).2) .LSL 0
def argStep (i : Fin 8) (s : State) : State :=
  writeAt s (argMoves[i.val]!).1 (s.readReg64 (.gpr (argMoves[i.val]!).2)) (s.pc+4#64)
def argApply (start : Nat) : Nat → State → State
  | 0,s => s
  | k+1,s => if h : start < 8 then argApply (start+1) k (argStep ⟨start,h⟩ s) else s

theorem arg_decodes (i : Fin 8) : instructions[7+i.val]! = argInstr i := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> simp only [argInstr,h] <;> rfl

theorem arg_step_effect (base : Address) (i : Fin 8) (s : State) :
    (program base).evalInst (argInstr i) s = argStep i s := by
  have dstOK : (argMoves[i.val]!).1 ≠ 31#5 := by
    have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
    rcases h with h|h|h|h|h|h|h|h <;> simp [h,argMoves]
  exact eval_move s _ _ dstOK

theorem arg_step_frame (i : Fin 8) (s : State) :
    (argStep i s).pc = s.pc+4#64 ∧ (argStep i s).mem = s.mem ∧
    (argStep i s).status = s.status ∧ (argStep i s).sp = s.sp := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> simp [h,argStep,argMoves,writeAt,State.setPC,State.writeReg64]

theorem arg_run (k : Nat) : ∀ (start : Nat) {base stop : Address} {s : State}
    (bound : start+k ≤ 8), ImageLoaded base s.mem → s.status = .Running →
    s.pc = sitePC base ⟨7+start,by omega⟩ →
    (∀ i : Site, 7 ≤ i.val → i.val ≤ 14 → sitePC base i ≠ stop) →
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base ⟨7+start+k,by omega⟩ ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t = argApply start k s := by
  induction k with
  | zero =>
    intro start base stop s bound loaded running pc stops
    exact ⟨[],s,.done _,by simpa using pc,rfl,rfl,rfl,rfl⟩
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
    obtain ⟨tail,t,rest,tpc,tm,ts,tsp,teq⟩ := ih (start+1) (by omega) (um ▸ loaded) (us.trans running) upc stops
    have first : Replay base stop s [observe s op] u := by
      have h := Replay.next running (pc ▸ stops site (by change 7 ≤ 7+start; omega) (by change 7+start ≤ 14; omega)) fetched
        (Replay.done ((program base).evalInst op s))
      simpa only [effect] using h
    refine ⟨_,t,Replay.append first rest,?_,tm.trans um,ts.trans us,tsp.trans usp,?_⟩
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tpc
    · simpa [argApply,show start < 8 by omega] using teq

theorem arg_values (s : State) :
    let t := argApply 0 8 s
    t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
    t.readReg64 (.gpr 19) = s.readReg64 .x1 ∧
    t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧
    t.readReg64 (.gpr 21) = s.readReg64 .x3 ∧
    t.readReg64 (.gpr 22) = s.readReg64 .x4 ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 .x2 = s.readReg64 .x2 := by
  simp [argApply,argStep,argMoves,writeAt,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write]


theorem entry_to_find_call {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (15 : Site) ∧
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
  obtain ⟨first,run⟩ := prologue_complete loaded running pc (fun i hi => stops i (by omega)) lower aligned separate writable
  let u := Discv5.Bucket.ARM64.pushed s 6
  have image : ImageLoaded base u.mem := prologue_image_after 6 (by decide) loaded separate
  have live : u.status = .Running := running
  have upc : u.pc = sitePC base (7 : Site) := by
    have pc0 : s.pc = base := by simpa [sitePC] using pc
    simp [u,Discv5.Bucket.ARM64.pushed,State.setPC,pc0,sitePC]
    rfl
  have midStops : ∀ i : Site, 7 ≤ i.val → i.val ≤ 14 → sitePC base i ≠ stop := by
    intro i _ hi; exact stops i hi
  obtain ⟨tail,t,rest,tpc,mem,status,sp,eq⟩ := arg_run 8 0 (by decide) image live upc midStops
  have vals := arg_values u
  rw [← eq] at vals
  have values : t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 19) = s.readReg64 .x1 ∧ t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧
      t.readReg64 (.gpr 21) = s.readReg64 .x3 ∧ t.readReg64 (.gpr 22) = s.readReg64 .x4 ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 := by
    simpa [u,Discv5.Bucket.ARM64.pushed,State.readReg64,State.writeReg64,State.setPC,State.setMem,
      RegFile.read,RegFile.write] using vals
  obtain ⟨v28,v19,v20,v21,v22,v0,v1,v2⟩ := values
  refine ⟨_,t,Replay.append run rest,tpc,mem,sp,status,v28,v19,v20,v21,v22,v0,v1,v2,?_⟩
  intro k hk
  rw [mem]
  exact Discv5.Bucket.ARM64.saved_pair s 6 (by decide) hk

end Discv5.SessionPut.ARM64
