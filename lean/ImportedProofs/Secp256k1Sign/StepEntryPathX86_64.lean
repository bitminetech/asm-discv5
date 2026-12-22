import ImportedProofs.Secp256k1Sign.StepAddressPathX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

theorem Frame.trans {s t u : Cpu} (h : Frame s t) (k : Frame t u) : Frame s u :=
  ⟨k.live,k.direction.trans h.direction,k.memory.trans h.memory,k.stack.trans h.stack,
    k.node.trans h.node,k.tick.trans h.tick,k.events.trans h.events,k.scratch.trans h.scratch,
    k.actions.trans h.actions,k.cursor.trans h.cursor⟩

def Probed (s t : Cpu) (base : Word) : Probe → Prop
  | .localResult ok => t.rip = base+(if ok then 478 else 710) ∧ Guarded s t
  | .owned key len => t.rip = base+406 ∧ t.regs.rdi = key ∧
      t.regs.rsi = BitVec.ofNat 64 len ∧ Frame s t

def entryPath (size len value : Word) :=
  if len = 0 then keyEmpty
  else if 16 < len then keyEmpty ++ keyCap
  else if 64 < value then keyEmpty ++ keyCap ++ valueCap
  else if size + (-48) < value then
    keyEmpty ++ keyCap ++ valueCap ++ valueFit
  else
    keyEmpty ++ keyCap ++ valueCap ++ valueFit ++
      keySetup

theorem entry_path (s : Cpu) (base : Word) (pc : s.rip = base+349)
    (live : s.ms = none)
    (bad : canonical (base+710) = true) :
    Probed s (execute (entryPath (s.regs.rdx) (s.mem.readSize .q (position s+16)) (s.mem.readSize .q (position s+40))) s)
      base (entryResult (position s) (s.regs.rdx) (s.mem.readSize .q (position s+16)) (s.mem.readSize .q (position s+40))) := by
  obtain ⟨a,len,g⟩ := keyEmpty_effect s base pc live bad
  unfold entryPath entryResult
  by_cases empty : s.mem.readSize .q (position s+16) = 0
  · rw [if_pos empty] at a
    rw [if_pos empty,if_pos empty]
    exact ⟨a,g⟩
  rw [if_neg empty] at a
  rw [if_neg empty,if_neg empty]
  obtain ⟨b,len',h⟩ := keyCap_effect _ base a g.live bad
  rw [len] at b len'
  have gh := g.trans h
  by_cases long : 16 < s.mem.readSize .q (position s+16)
  · rw [if_pos long] at b
    rw [if_pos long,if_pos long,execute_append]
    exact ⟨b,gh⟩
  rw [if_neg long] at b
  rw [if_neg long,if_neg long]
  obtain ⟨c,v,len'',k⟩ := valueCap_effect _ base b h.live bad
  rw [gh.memory,gh.position] at c v
  rw [len'] at len''
  have ghk := gh.trans k
  by_cases cap : 64 < s.mem.readSize .q (position s+40)
  · rw [if_pos cap] at c
    rw [if_pos cap,if_pos cap,execute_append,execute_append]
    exact ⟨c,ghk⟩
  rw [if_neg cap] at c
  rw [if_neg cap,if_neg cap]
  obtain ⟨d,len''',l⟩ := valueFit_effect _ base c k.live bad
  rw [ghk.size,v] at d
  rw [len''] at len'''
  have ghkl := ghk.trans l
  by_cases fit : s.regs.rdx + (-48) < s.mem.readSize .q (position s+40)
  · rw [if_pos fit] at d
    rw [if_pos fit,if_pos fit,execute_append,execute_append,execute_append]
    exact ⟨d,ghkl⟩
  rw [if_neg fit] at d
  rw [if_neg fit,if_neg fit,execute_append,execute_append,execute_append,execute_append]
  obtain ⟨e,ptr,length,m⟩ := keySetup_effect _ base d l.live
  rw [ghkl.position] at ptr
  rw [len'''] at length
  exact ⟨e,ptr,by simpa using length,ghkl.toFrame.trans m⟩

end Discv5.Step.X86_64
