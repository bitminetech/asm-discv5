import Proofs.Discv5NodesRecordX86_64Prepare

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def preparedMemory (l : Layout) (size : Address) (m : Mem) :=
  let a := m.writeSize .q (l.record.base + BitVec.ofNat 64 16) size
  let b := a.writeSize .q (l.record.base + BitVec.ofNat 64 0) 328#64
  b.writeSize .q (l.record.base + BitVec.ofNat 64 8) 24#64

theorem header_effect {l : Layout} (v : l.Valid) (size : Address) (m : Mem) :
    Header l (preparedMemory l size m).read size ∧
    (∀ p, ¬l.record.Contains p → (preparedMemory l size m).read p = m.read p) := by
  let a := m.writeSize .q (l.record.base + BitVec.ofNat 64 16) size
  let b := a.writeSize .q (l.record.base + BitVec.ofNat 64 0) 328#64
  obtain ⟨count,f⟩ := store_effect l m 16 (by decide) size
  obtain ⟨capacity,g⟩ := store_effect l a 0 (by decide) 328#64
  obtain ⟨offset,h⟩ := store_effect l b 8 (by decide) 24#64
  exact ⟨stored_header count capacity offset,
    fun p out => (h p out v).trans ((g p out v).trans (f p out v))⟩

def headerTrace (l : Layout) (base sp : Address) : List Access :=
  [⟨sitePC base 24,4,none,some (sp,8)⟩,event base 25,
   ⟨sitePC base 26,4,none,some (l.record.base + BitVec.ofNat 64 16,8)⟩,
   ⟨sitePC base 27,8,none,some (l.record.base + BitVec.ofNat 64 0,8)⟩,
   ⟨sitePC base 28,8,none,some (l.record.base + BitVec.ofNat 64 8,8)⟩]

def localMemory (s : Cpu) (size : Address) := s.mem.writeSize .q s.regs.rsp size

def headerState (l : Layout) (size base : Address) (s : Cpu) : Cpu :=
  {s with mem := preparedMemory l size (localMemory s size), regs := {s.regs with
    r13 := l.record.base}, rip := sitePC base 29}

theorem header_run {initial s : Cpu} {l : Layout} {size : Address} (v : l.Valid) (entry : SaveEntry initial)
    (start : Cursor initial 24 s) (work : s.regs.r15 = l.workspace.base) (len : s.regs.rax = size)
    (sep : l.record.Disjoint (callerCode initial))
    (privateSlot : ∀ z < 8, ¬(callerCode initial).Contains (s.regs.rsp + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (headerTrace l initial.rip s.regs.rsp)
      (headerState l size initial.rip s) ∧ Cursor initial 29 (headerState l size initial.rip s) := by
  have outside (off : Nat) (fit : off+8 ≤ 24) (z : Nat) (hz : z < 8) :=
    sep _ (store_inside v fit hz)
  obtain ⟨r24,c25⟩ := start.store (j := 25) entry .rsp 0 s.regs.rsp size 4
    (BitVec.add_zero _) (.inr ⟨.rax,rfl,len⟩) rfl privateSlot
  have step := c25.leaAt (j := 26) entry .r13 .r15 10688 7 rfl rfl
  dsimp only at step
  have eq : (putWord s (sitePC initial.rip 25) s.regs.rsp size).regs.get .r15 + 10688 = l.record.base := by
    change s.regs.r15 + 10688#64 = _
    rw [work]; rfl
  rw [eq] at step
  obtain ⟨r25,c26⟩ := step
  obtain ⟨r26,c27⟩ := c26.store (j := 27) entry .r13 16 (l.record.base + BitVec.ofNat 64 16) size 4
    rfl (.inr ⟨.rax,rfl,by simp only [movePC,putWord,Regs.get,Regs.set,len]⟩) rfl (outside 16 (by decide))
  obtain ⟨r27,c28⟩ := c27.store (j := 28) entry .r13 0 (l.record.base + BitVec.ofNat 64 0) 328 8
    rfl (.inl rfl) rfl (outside 0 (by decide))
  obtain ⟨r28,c29⟩ := c28.store (j := 29) entry .r13 8 (l.record.base + BitVec.ofNat 64 8) 24 8
    rfl (.inl rfl) rfl (outside 8 (by decide))
  have path := r24.append (r25.append (r26.append (r27.append r28)))
  simp only [headerState,preparedMemory,localMemory,putWord,movePC,Regs.set] at path c29 ⊢
  exact ⟨path,c29⟩

end Discv5.NodesRecord.X86_64
