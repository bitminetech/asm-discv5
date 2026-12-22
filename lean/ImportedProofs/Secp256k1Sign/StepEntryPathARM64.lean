import ImportedProofs.Secp256k1Sign.StepAddressPathARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

theorem Frame.trans {s t u : State} (h : Frame s t) (k : Frame t u) : Frame s u :=
  ⟨k.live.trans h.live,k.stack.trans h.stack,k.memory.trans h.memory,
    fun r a => (k.args r a).trans (h.args r a)⟩

def Probed (s t : State) (base : Word) : Probe → Prop
  | .localResult ok => t.pc = base+(if ok then 444 else 680) ∧ Guarded s t
  | .owned key len => t.pc = base+380 ∧ t.readReg64 .x0 = key ∧
      t.readReg64 .x1 = BitVec.ofNat 64 len ∧ Frame s t

def entryPath (size len value : Word) :=
  if len = 0 then keyEmpty
  else if 16 < len then keyEmpty ++ keyCap
  else if 64 < value then keyEmpty ++ keyCap ++ valueCap
  else if size + (-48) < value then
    keyEmpty ++ keyCap ++ valueCap ++ valueFit
  else
    keyEmpty ++ keyCap ++ valueCap ++ valueFit ++
      keySetup

theorem entry_path (s : State) (base : Word) (pc : s.pc = base+332)
    (r16 : s.mem.canRead (position s+16) 8 = true)
    (r40 : s.mem.canRead (position s+40) 8 = true) :
    Probed s (runDecoded (entryPath (s.readReg64 .x10) (s.mem.read64 (position s+16)) (s.mem.read64 (position s+40))) s)
      base (entryResult (position s) (s.readReg64 .x10) (s.mem.read64 (position s+16)) (s.mem.read64 (position s+40))) := by
  obtain ⟨a,len,g⟩ := keyEmpty_effect s base pc r16
  unfold entryPath entryResult
  by_cases empty : s.mem.read64 (position s+16) = 0
  · rw [if_pos empty] at a
    rw [if_pos empty,if_pos empty]
    exact ⟨a,g⟩
  rw [if_neg empty] at a
  rw [if_neg empty,if_neg empty]
  obtain ⟨b,len',h⟩ := keyCap_effect _ base a
  rw [len] at b len'
  have gh := g.trans h
  by_cases long : 16 < s.mem.read64 (position s+16)
  · rw [if_pos long] at b
    rw [if_pos long,if_pos long,run_append]
    exact ⟨b,gh⟩
  rw [if_neg long] at b
  rw [if_neg long,if_neg long]
  obtain ⟨c,v,len'',k⟩ := valueCap_effect _ base b (by rw [gh.position,gh.memory]; exact r40)
  rw [gh.memory,gh.position] at c v
  rw [len'] at len''
  have ghk := gh.trans k
  by_cases cap : 64 < s.mem.read64 (position s+40)
  · rw [if_pos cap] at c
    rw [if_pos cap,if_pos cap,run_append,run_append]
    exact ⟨c,ghk⟩
  rw [if_neg cap] at c
  rw [if_neg cap,if_neg cap]
  obtain ⟨d,len''',l⟩ := valueFit_effect _ base c
  rw [BitVec.sub_eq_add_neg,ghk.size,v] at d
  rw [len''] at len'''
  have ghkl := ghk.trans l
  by_cases fit : s.readReg64 .x10 + (-48) < s.mem.read64 (position s+40)
  · rw [if_pos fit] at d
    rw [if_pos fit,if_pos fit,run_append,run_append,run_append]
    exact ⟨d,ghkl⟩
  rw [if_neg fit] at d
  rw [if_neg fit,if_neg fit,run_append,run_append,run_append,run_append]
  obtain ⟨e,ptr,length,m⟩ := keySetup_effect _ base d
  rw [ghkl.position] at ptr
  rw [len'''] at length
  exact ⟨e,ptr,by simpa using length,ghkl.toFrame.trans m⟩

end Discv5.Step.ARM64
