import Proofs.Discv5OnAddNodeARM64Prepare

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation write64_bytes add_imm)
open Discv5.Copy.ARM64 (writeBytes_allPerm)
open Discv5.Action.ARM64 (add_gpr move_gpr)

set_option maxRecDepth 6500
set_option maxHeartbeats 800000

def preparedMemory (l : Layout) (m : Memory) :=
  let a := m.write64 (l.record.base + BitVec.ofNat 64 16) l.lengthWord
  let b := a.write64 (l.record.base + BitVec.ofNat 64 0) 328#64
  b.write64 (l.record.base + BitVec.ofNat 64 8) 24#64

theorem header_effect {l : Layout} (v : l.Valid) (m : Memory) :
    Header l (preparedMemory l m).read8 ∧
    (∀ p, ¬l.record.Contains p → (preparedMemory l m).cells p = m.cells p) ∧
    ∀ p, (preparedMemory l m).perm p = m.perm p := by
  let a := m.write64 (l.record.base + BitVec.ofNat 64 16) l.lengthWord
  let b := a.write64 (l.record.base + BitVec.ofNat 64 0) 328#64
  have first := store_effect l m 16 (by decide) l.lengthWord
  have second := store_effect l a 0 (by decide) 328#64
  have third := store_effect l b 8 (by decide) 24#64
  dsimp only [b,a] at first second third
  dsimp only [preparedMemory]
  exact ⟨stored_header first.1 second.1 third.1,
    fun p out => (third.2.1 p out v).trans ((second.2.1 p out v).trans (first.2.1 p out v)),
    fun p => (third.2.2 p).trans ((second.2.2 p).trans (first.2.2 p))⟩

theorem update_mem (s : State) (d : BitVec 5) (v pc : Address) : (update s d v pc).mem = s.mem := rfl
theorem put_mem (s : State) (pc a v : Address) : (putWord s pc a v).mem = s.mem.write64 a v := rfl

def prepareTrace (l : Layout) (base : Address) : List Access :=
  [mark base 12,mark base 13,⟨sitePC base 14,none,some (l.record.base + BitVec.ofNat 64 16,8)⟩,
   mark base 15,⟨sitePC base 16,none,some (l.record.base + BitVec.ofNat 64 0,8)⟩,
   mark base 17,⟨sitePC base 18,none,some (l.record.base + BitVec.ofNat 64 8,8)⟩,
   mark base 19,mark base 20,mark base 21,mark base 22]

def handoff (l : Layout) (base : Address) (s : State) :=
  let a := (s.writeReg64 (.gpr 21) 10688).writeReg64 (.gpr 21) l.record.base
  let b := (a.writeReg64 (.gpr 17) 328).writeReg64 (.gpr 17) 24
  let c := (b.writeReg64 .x0 (l.record.base+24#64)).writeReg64 .x1 (l.event.base+24#64)
  let d := (c.writeReg64 .x2 l.lengthWord).writeReg64 .lr (sitePC base 23)
  (d.setMem (preparedMemory l s.mem)).setPC (childPC base .copy)

theorem write_grant {m : Memory} {a x addr : Address} (h : m.canWrite addr 8 = true) :
    (m.write64 a x).canWrite addr 8 = true := by
  rw [write64_bytes]
  unfold Memory.canWrite
  rw [writeBytes_allPerm]
  exact h

theorem prepare_run {initial s : State} {l : Layout} (v : l.Valid) (entry : SaveEntry initial)
    (start : Cursor initial 12 s) (work : s.readReg64 (.gpr 28) = l.workspace.base)
    (src : s.readReg64 (.gpr 19) = l.event.base) (len : s.readReg64 (.gpr 20) = l.lengthWord)
    (sep : l.record.Disjoint (callerCode initial))
    (grant : ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (l.record.base + BitVec.ofNat 64 off) 8 = true) :
    Replay initial.pc (continuation initial) s (prepareTrace l initial.pc) (handoff l initial.pc s) := by
  have outside (off : Nat) (fit : off+8 ≤ 24) (z : Nat) (hz : z < 8) :=
    sep _ (store_inside v fit hz)
  obtain ⟨r12,c13⟩ := start.reg (j := 13) entry 21 10688 rfl rfl rfl
  obtain ⟨r13,c14⟩ := c13.reg (j := 14) entry 21 l.record.base (by
    refine (add_gpr initial.pc _ (.gpr 21) (.gpr 28) (.gpr 21)).trans ?_
    exact congrArg (fun v => ((update s 21 10688 (sitePC initial.pc 13)).writeReg64
      (.gpr 21) (v+10688#64)).advancePC) work) rfl rfl
  obtain ⟨r14,c15⟩ := c14.store (j := 15) entry 20 21 16 (l.record.base + BitVec.ofNat 64 16) l.lengthWord
    rfl len rfl rfl (grant 16 (by decide)) (outside 16 (by decide))
  obtain ⟨r15,c16⟩ := c15.reg (j := 16) entry 17 328 rfl rfl rfl
  have g0 := write_grant (a := l.record.base + BitVec.ofNat 64 16) (x := l.lengthWord) (grant 0 (by decide))
  have g8 := write_grant (a := l.record.base + BitVec.ofNat 64 0) (x := 328#64)
    (write_grant (a := l.record.base + BitVec.ofNat 64 16) (x := l.lengthWord) (grant 8 (by decide)))
  obtain ⟨r16,c17⟩ := c16.store (j := 17) entry 17 21 0 (l.record.base + BitVec.ofNat 64 0) 328#64
    rfl rfl rfl rfl (by simp only [update_mem, put_mem]; exact g0) (outside 0 (by decide))
  obtain ⟨r17,c18⟩ := c17.reg (j := 18) entry 17 24 rfl rfl rfl
  obtain ⟨r18,c19⟩ := c18.store (j := 19) entry 17 21 8 (l.record.base + BitVec.ofNat 64 8) 24#64
    rfl rfl rfl rfl (by simp only [update_mem, put_mem]; exact g8) (outside 8 (by decide))
  obtain ⟨r19,c20⟩ := c19.reg (j := 20) entry 0 (l.record.base+24#64)
    (add_imm initial.pc _ .x0 (.gpr 21) 24) rfl rfl
  obtain ⟨r20,c21⟩ := c20.reg (j := 21) entry 1 (l.event.base+24#64) (by
    rw [← src]
    exact add_imm initial.pc _ .x1 (.gpr 19) 24) rfl rfl
  obtain ⟨r21,c22⟩ := c21.reg (j := 22) entry 2 l.lengthWord (by
    exact (move_gpr initial.pc _ .x2 (.gpr 20)).trans
      (congrArg (fun value => (State.writeReg64 _ .x2 value).advancePC) len)) rfl rfl
  have r22 := c22.call (j := 23) entry .copy (-17704) rfl rfl rfl
  have full := r12.append (r13.append (r14.append (r15.append (r16.append (r17.append
    (r18.append (r19.append (r20.append (r21.append r22)))))))))
  simp only [handoff,preparedMemory,update,putWord,State.setPC,State.setMem,State.writeReg64] at full ⊢
  exact full

end Discv5.OnAddNode.ARM64
