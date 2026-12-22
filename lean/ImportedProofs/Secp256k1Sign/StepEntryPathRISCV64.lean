import ImportedProofs.Secp256k1Sign.StepAddressPathRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

theorem Frame.trans {s t u : CPU} (h : Frame s t) (k : Frame t u) : Frame s u :=
  ⟨k.memory.trans h.memory,k.stack.trans h.stack,k.node.trans h.node,
    fun r a b => (k.args r a b).trans (h.args r a b)⟩

def Probed (s t : CPU) (base : Word) : Probe → Prop
  | .localResult ok => t.pc = base+(if ok then 348 else 530) ∧ Guarded s t
  | .owned key len => t.pc = base+300 ∧ t.reg 10 = key ∧
      t.reg 11 = BitVec.ofNat 64 len ∧ Frame s t

def entryPath (size len value : Word) :=
  if len = 0 then (keyEmpty.map ordinary)
  else if 16 < len then (keyEmpty.map ordinary) ++ (keyCap.map ordinary)
  else if 64 < value then (keyEmpty.map ordinary) ++ (keyCap.map ordinary) ++ (valueCap.map ordinary)
  else if size + (-48) < value then
    (keyEmpty.map ordinary) ++ (keyCap.map ordinary) ++ (valueCap.map ordinary) ++ (valueFit.map ordinary)
  else
    (keyEmpty.map ordinary) ++ (keyCap.map ordinary) ++ (valueCap.map ordinary) ++ (valueFit.map ordinary) ++
      (keySetup.map ordinary)

theorem entry_path (s : CPU) (base : Word) (pc : s.pc = base+260) :
    Probed s (execute (entryPath (s.reg 6) (s.mem.read64 (s.reg 22+16)) (s.mem.read64 (s.reg 22+40))) s)
      base (entryResult (s.reg 22) (s.reg 6) (s.mem.read64 (s.reg 22+16)) (s.mem.read64 (s.reg 22+40))) := by
  obtain ⟨a,len,g⟩ := keyEmpty_effect s base pc
  unfold entryPath entryResult
  by_cases empty : s.mem.read64 (s.reg 22+16) = 0
  · rw [if_pos empty] at a
    rw [if_pos empty,if_pos empty]
    exact ⟨a,g⟩
  rw [if_neg empty] at a
  rw [if_neg empty,if_neg empty]
  obtain ⟨b,len',h⟩ := keyCap_effect _ base a
  rw [len] at b len'
  have gh := g.trans h
  by_cases long : 16 < s.mem.read64 (s.reg 22+16)
  · rw [if_pos long] at b
    rw [if_pos long,if_pos long,run_append]
    exact ⟨b,gh⟩
  rw [if_neg long] at b
  rw [if_neg long,if_neg long]
  obtain ⟨c,v,len'',k⟩ := valueCap_effect _ base b
  rw [gh.memory,gh.position] at c v
  rw [len'] at len''
  have ghk := gh.trans k
  by_cases cap : 64 < s.mem.read64 (s.reg 22+40)
  · rw [if_pos cap] at c
    rw [if_pos cap,if_pos cap,run_append,run_append]
    exact ⟨c,ghk⟩
  rw [if_neg cap] at c
  rw [if_neg cap,if_neg cap]
  obtain ⟨d,len''',l⟩ := valueFit_effect _ base c
  rw [ghk.size,v] at d
  rw [len''] at len'''
  have ghkl := ghk.trans l
  by_cases fit : s.reg 6 + (-48) < s.mem.read64 (s.reg 22+40)
  · rw [if_pos fit] at d
    rw [if_pos fit,if_pos fit,run_append,run_append,run_append]
    exact ⟨d,ghkl⟩
  rw [if_neg fit] at d
  rw [if_neg fit,if_neg fit,run_append,run_append,run_append,run_append]
  obtain ⟨e,ptr,length,m⟩ := keySetup_effect _ base d
  rw [ghkl.position] at ptr
  rw [len'''] at length
  exact ⟨e,ptr,by simpa using length,ghkl.toFrame.trans m⟩

end Discv5.Step.RISCV64
