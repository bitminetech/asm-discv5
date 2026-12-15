import Proofs.Discv5OnAddNodeX86_64Prepare

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 6500
set_option maxHeartbeats 800000

def preparedMemory (l : Layout) (m : Mem) :=
  let a := m.writeSize .q (l.record.base + BitVec.ofNat 64 16) l.lengthWord
  let b := a.writeSize .q (l.record.base + BitVec.ofNat 64 0) 328#64
  b.writeSize .q (l.record.base + BitVec.ofNat 64 8) 24#64

theorem header_effect {l : Layout} (v : l.Valid) (m : Mem) :
    Header l (preparedMemory l m).read ∧
    (∀ p, ¬l.record.Contains p → (preparedMemory l m).read p = m.read p) := by
  let a := m.writeSize .q (l.record.base + BitVec.ofNat 64 16) l.lengthWord
  let b := a.writeSize .q (l.record.base + BitVec.ofNat 64 0) 328#64
  obtain ⟨count,f⟩ := store_effect l m 16 (by decide) l.lengthWord
  obtain ⟨capacity,g⟩ := store_effect l a 0 (by decide) 328#64
  obtain ⟨offset,h⟩ := store_effect l b 8 (by decide) 24#64
  exact ⟨stored_header count capacity offset,
    fun p out => (h p out v).trans ((g p out v).trans (f p out v))⟩

def prepareTrace (l : Layout) (base sp : Address) : List Access :=
  [event base 12,⟨sitePC base 13,5,none,some (l.record.base + BitVec.ofNat 64 16,8)⟩,
   ⟨sitePC base 14,8,none,some (l.record.base + BitVec.ofNat 64 0,8)⟩,
   ⟨sitePC base 15,9,none,some (l.record.base + BitVec.ofNat 64 8,8)⟩,event base 16,event base 17,event base 18,
   ⟨sitePC base 19,5,none,some (sp-8#64,8)⟩]

def beforeCall (l : Layout) (s : Cpu) : Cpu :=
  {s with mem := preparedMemory l s.mem, regs := {s.regs with
      r12 := l.record.base, rdi := l.record.base+24#64, rsi := l.event.base+24#64, rdx := l.lengthWord}}

def handoff (l : Layout) (base : Address) (s : Cpu) :=
  ((beforeCall l s).push .q (sitePC base 20)).setRip (childPC base .copy)

theorem prepare_run {initial s : Cpu} {l : Layout} (v : l.Valid) (entry : SaveEntry initial)
    (start : Cursor initial 12 s) (work : s.regs.r15 = l.workspace.base)
    (src : s.regs.rbx = l.event.base) (len : s.regs.rbp = l.lengthWord)
    (sep : l.record.Disjoint (callerCode initial)) (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (prepareTrace l initial.rip s.regs.rsp)
      (handoff l initial.rip s) := by
  have outside (off : Nat) (fit : off+8 ≤ 24) (z : Nat) (hz : z < 8) :=
    sep _ (store_inside v fit hz)
  have step := start.leaAt (j := 13) entry .r12 .r15 10688 7 rfl rfl
  dsimp only at step
  rw [show s.regs.get .r15 + 10688 = l.record.base by
    change s.regs.r15 + 10688#64 = _
    rw [work]; rfl] at step
  obtain ⟨r12,c13⟩ := step
  have val : (movePC s .r12 l.record.base (sitePC initial.rip 13)).regs.get .rbp = l.lengthWord := by
    simp only [movePC,Regs.get,Regs.set,len]
  obtain ⟨r13,c14⟩ := c13.store (j := 14) entry .r12 16 (l.record.base + BitVec.ofNat 64 16) l.lengthWord 5
    rfl (.inr ⟨.rbp,rfl,val⟩) rfl (outside 16 (by decide))
  obtain ⟨r14,c15⟩ := c14.store (j := 15) entry .r12 0 (l.record.base + BitVec.ofNat 64 0) 328 8
    rfl (.inl rfl) rfl (outside 0 (by decide))
  obtain ⟨r15,c16⟩ := c15.store (j := 16) entry .r12 8 (l.record.base + BitVec.ofNat 64 8) 24 9
    rfl (.inl rfl) rfl (outside 8 (by decide))
  obtain ⟨r16,c17⟩ := c16.leaAt (j := 17) entry .rdi .r12 24 5 rfl rfl
  obtain ⟨r17,c18⟩ := c17.leaAt (j := 18) entry .rsi .rbx 24 4 rfl rfl
  obtain ⟨r18,c19⟩ := c18.moveAt (j := 19) entry .rdx .rbp 3 rfl rfl
  have r19 := c19.call (j := 20) entry .copy (-16543) rfl rfl rfl valid
  have full := r12.append (r13.append (r14.append (r15.append (r16.append (r17.append (r18.append r19))))))
  simp only [handoff,beforeCall,preparedMemory,movePC,putWord,Regs.get,Regs.set,src,len] at full ⊢
  exact full

end Discv5.OnAddNode.X86_64
