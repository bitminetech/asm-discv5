import Proofs.Discv5SendMessageX86_64Branch

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def probeHeaderTrace (base work : Address) : List Access :=
  [event base 54,⟨sitePC base 55,9,none,some (work+13096+16,8)⟩,
   ⟨sitePC base 56,8,none,some (work+13096+0,8)⟩,
   ⟨sitePC base 57,9,none,some (work+13096+8,8)⟩]

def probeHeader (base work : Address) (s : Cpu) :=
  let a := movePC s .r12 (work+13096) (sitePC base 55)
  let b := putWord a (sitePC base 56) (work+13096+16) 4
  let c := putWord b (sitePC base 57) (work+13096+0) 48
  putWord c (sitePC base 58) (work+13096+8) 24

theorem probe_header {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 54 s)
    {work : Address} (scratch : s.regs.r15 = work)
    (outside : ∀ off : Nat, off+8 ≤ 24 → ∀ j < 8,
      ¬(callerCode initial).Contains (work+13096+BitVec.ofNat 64 off+BitVec.ofNat 64 j)) :
    Replay initial.rip (continuation initial) s (probeHeaderTrace initial.rip work) (probeHeader initial.rip work s) ∧
    Cursor initial 58 (probeHeader initial.rip work s) := by
  have step := cursor.leaAt (j := 55) entry .r12 .r15 13096 7 rfl rfl
  simp only [Regs.get,scratch] at step
  obtain ⟨ra,ca⟩ := step
  obtain ⟨rb,cb⟩ := ca.store (j := 56) entry .r12 16 (work+13096+16) 4 9
    rfl (.inl rfl) rfl (outside 16 (by decide))
  obtain ⟨rc,cc⟩ := cb.store (j := 57) entry .r12 0 (work+13096+0) 48 8
    rfl (.inl rfl) rfl (outside 0 (by decide))
  obtain ⟨rd,cd⟩ := cc.store (j := 58) entry .r12 8 (work+13096+8) 24 9
    rfl (.inl rfl) rfl (outside 8 (by decide))
  exact ⟨ra.append (rb.append (rc.append rd)),cd⟩

def outputHeaderTrace (base work : Address) : List Access :=
  [event base 65,⟨sitePC base 66,8,none,some (work+6776+16,8)⟩,
   ⟨sitePC base 67,7,none,some (work+6776+0,8)⟩,
   ⟨sitePC base 68,8,none,some (work+6776+8,8)⟩]

def outputHeader (base work : Address) (s : Cpu) :=
  let a := movePC s .r8 (work+6776) (sitePC base 66)
  let b := putWord a (sitePC base 67) (work+6776+16) 0
  let c := putWord b (sitePC base 68) (work+6776+0) 1304
  putWord c (sitePC base 69) (work+6776+8) 24

theorem output_header {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 65 s)
    {work : Address} (scratch : s.regs.r15 = work)
    (outside : ∀ off : Nat, off+8 ≤ 24 → ∀ j < 8,
      ¬(callerCode initial).Contains (work+6776+BitVec.ofNat 64 off+BitVec.ofNat 64 j)) :
    Replay initial.rip (continuation initial) s (outputHeaderTrace initial.rip work) (outputHeader initial.rip work s) ∧
    Cursor initial 69 (outputHeader initial.rip work s) := by
  have step := cursor.leaAt (j := 66) entry .r8 .r15 6776 7 rfl rfl
  simp only [Regs.get,scratch] at step
  obtain ⟨ra,ca⟩ := step
  obtain ⟨rb,cb⟩ := ca.store (j := 67) entry .r8 16 (work+6776+16) 0 8
    rfl (.inl rfl) rfl (outside 16 (by decide))
  obtain ⟨rc,cc⟩ := cb.store (j := 68) entry .r8 0 (work+6776+0) 1304 7
    rfl (.inl rfl) rfl (outside 0 (by decide))
  obtain ⟨rd,cd⟩ := cc.store (j := 69) entry .r8 8 (work+6776+8) 24 8
    rfl (.inl rfl) rfl (outside 8 (by decide))
  exact ⟨ra.append (rb.append (rc.append rd)),cd⟩

end Discv5.SendMessage.X86_64
