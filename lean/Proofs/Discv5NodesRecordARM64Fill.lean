import Proofs.Discv5NodesRecordARM64Prepare

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation write64_bytes add_imm)
open Discv5.Copy.ARM64 (writeBytes_allPerm)
open Discv5.Action.ARM64 (add_gpr move_gpr)

set_option maxRecDepth 6500
set_option maxHeartbeats 800000

def preparedMemory (l : Layout) (size : Address) (m : Memory) :=
  let a := m.write64 (l.record.base + BitVec.ofNat 64 16) size
  let b := a.write64 (l.record.base + BitVec.ofNat 64 0) 328#64
  b.write64 (l.record.base + BitVec.ofNat 64 8) 24#64

theorem header_effect {l : Layout} (v : l.Valid) (size : Address) (m : Memory) :
    Header l (preparedMemory l size m).read8 size ∧
    (∀ p, ¬l.record.Contains p → (preparedMemory l size m).cells p = m.cells p) ∧
    ∀ p, (preparedMemory l size m).perm p = m.perm p := by
  let a := m.write64 (l.record.base + BitVec.ofNat 64 16) size
  let b := a.write64 (l.record.base + BitVec.ofNat 64 0) 328#64
  have first := store_effect l m 16 (by decide) size
  have second := store_effect l a 0 (by decide) 328#64
  have third := store_effect l b 8 (by decide) 24#64
  dsimp only [b,a] at first second third
  dsimp only [preparedMemory]
  exact ⟨stored_header first.1 second.1 third.1,
    fun p out => (third.2.1 p out v).trans ((second.2.1 p out v).trans (first.2.1 p out v)),
    fun p => (third.2.2 p).trans ((second.2.2 p).trans (first.2.2 p))⟩

theorem update_mem (s : State) (d : BitVec 5) (v pc : Address) : (update s d v pc).mem = s.mem := rfl
theorem put_mem (s : State) (pc a v : Address) : (putWord s pc a v).mem = s.mem.write64 a v := rfl

theorem write_grant {m : Memory} {a x addr : Address} (h : m.canWrite addr 8 = true) :
    (m.write64 a x).canWrite addr 8 = true := by
  rw [write64_bytes]
  unfold Memory.canWrite
  rw [writeBytes_allPerm]
  exact h

def headerTrace (l : Layout) (base : Address) : List Access :=
  [mark base 26,mark base 27,⟨sitePC base 28,none,some (l.record.base + BitVec.ofNat 64 16,8)⟩,
   mark base 29,⟨sitePC base 30,none,some (l.record.base + BitVec.ofNat 64 0,8)⟩,
   mark base 31,⟨sitePC base 32,none,some (l.record.base + BitVec.ofNat 64 8,8)⟩]

def headerState (l : Layout) (size base : Address) (s : State) :=
  let a := (s.writeReg64 (.gpr 22) 10688).writeReg64 (.gpr 22) l.record.base
  let b := (a.writeReg64 (.gpr 17) 328).writeReg64 (.gpr 17) 24
  (b.setMem (preparedMemory l size s.mem)).setPC (sitePC base 33)

theorem header_run {initial s : State} {l : Layout} {size : Address} (v : l.Valid) (entry : SaveEntry initial)
    (start : Cursor initial 26 s) (work : s.readReg64 (.gpr 28) = l.workspace.base)
    (len : s.readReg64 (.gpr 24) = size) (sep : l.record.Disjoint (callerCode initial))
    (grant : ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (l.record.base + BitVec.ofNat 64 off) 8 = true) :
    Replay initial.pc (continuation initial) s (headerTrace l initial.pc) (headerState l size initial.pc s) ∧
    Cursor initial 33 (headerState l size initial.pc s) := by
  have outside (off : Nat) (fit : off+8 ≤ 24) (z : Nat) (hz : z < 8) :=
    sep _ (store_inside v fit hz)
  obtain ⟨r26,c27⟩ := start.reg (j := 27) entry 22 10688 rfl rfl rfl
  obtain ⟨r27,c28⟩ := c27.reg (j := 28) entry 22 l.record.base (by
    refine (add_gpr initial.pc _ (.gpr 22) (.gpr 28) (.gpr 22)).trans ?_
    exact congrArg (fun v => ((update s 22 10688 (sitePC initial.pc 27)).writeReg64
      (.gpr 22) (v+10688#64)).advancePC) work) rfl rfl
  obtain ⟨r28,c29⟩ := c28.store (j := 29) entry 24 22 16 (l.record.base + BitVec.ofNat 64 16) size
    rfl len rfl rfl (grant 16 (by decide)) (outside 16 (by decide))
  obtain ⟨r29,c30⟩ := c29.reg (j := 30) entry 17 328 rfl rfl rfl
  have g0 := write_grant (a := l.record.base + BitVec.ofNat 64 16) (x := size) (grant 0 (by decide))
  have g8 := write_grant (a := l.record.base + BitVec.ofNat 64 0) (x := 328#64)
    (write_grant (a := l.record.base + BitVec.ofNat 64 16) (x := size) (grant 8 (by decide)))
  obtain ⟨r30,c31⟩ := c30.store (j := 31) entry 17 22 0 (l.record.base + BitVec.ofNat 64 0) 328#64
    rfl rfl rfl rfl (by simp only [update_mem, put_mem]; exact g0) (outside 0 (by decide))
  obtain ⟨r31,c32⟩ := c31.reg (j := 32) entry 17 24 rfl rfl rfl
  obtain ⟨r32,c33⟩ := c32.store (j := 33) entry 17 22 8 (l.record.base + BitVec.ofNat 64 8) 24#64
    rfl rfl rfl rfl (by simp only [update_mem, put_mem]; exact g8) (outside 8 (by decide))
  have full := r26.append (r27.append (r28.append (r29.append (r30.append (r31.append r32)))))
  simp only [headerState,preparedMemory,update,putWord,State.setPC,State.setMem,State.writeReg64] at full c33 ⊢
  exact ⟨full,c33⟩

end Discv5.NodesRecord.ARM64
