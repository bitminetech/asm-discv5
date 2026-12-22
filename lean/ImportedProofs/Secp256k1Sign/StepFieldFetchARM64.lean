import ImportedProofs.Secp256k1Sign.StepHeaderFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


theorem packet_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+160)
    (r48 : s.mem.canRead (position s+48) 8 = true)
    (r24 : s.mem.canRead (position s+24) 8 = true) :
    Fragment l base s (packetPath (s.readReg64 .x10) (s.mem.read64 (position s+48)) (s.mem.read64 (position s+24))) := by
  have f₀ := Fragment.atIndex (base := base) l 40 packetCap rfl (by decide +kernel) pc
  obtain ⟨a,len,g⟩ := packetCap_effect s base pc r48
  unfold packetPath
  split
  · exact f₀
  next h =>
    rw [if_neg h] at a
    have f₁ := f₀.extend 43 packetFit rfl (by decide +kernel) a
    obtain ⟨b,g'⟩ := packetFit_effect _ base a
    rw [BitVec.sub_eq_add_neg,g.size,len] at b
    split
    · exact f₁
    next h =>
      rw [if_neg h] at b
      have f₂ := f₁.extend 46 packetV4 rfl (by decide +kernel) (by simp only [run_append]; exact b)
      have k := g.trans g'
      obtain ⟨c,f,_⟩ := packetV4_effect _ base b (by rw [k.position,k.memory]; exact r24)
      rw [k.memory,k.position] at c f
      split
      · exact f₂
      next h =>
        rw [if_neg h] at c
        have f₃ := f₂.extend 49 packetV6 rfl (by decide +kernel) (by simp only [run_append]; exact c)
        obtain ⟨d,_⟩ := packetV6_effect _ base c
        rw [f] at d
        split
        · exact f₃
        next h =>
          rw [if_neg h] at d
          exact f₃.extend 51 rejectFamily rfl (by decide +kernel) (by simp only [run_append]; exact d)

theorem entry_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+332)
    (r16 : s.mem.canRead (position s+16) 8 = true)
    (r40 : s.mem.canRead (position s+40) 8 = true) :
    Fragment l base s (entryPath (s.readReg64 .x10) (s.mem.read64 (position s+16)) (s.mem.read64 (position s+40))) := by
  have f₀ := Fragment.atIndex (base := base) l 83 keyEmpty rfl (by decide +kernel) pc
  obtain ⟨a,len,g⟩ := keyEmpty_effect s base pc r16
  unfold entryPath
  split
  · exact f₀
  next h =>
    rw [if_neg h] at a
    have f₁ := f₀.extend 85 keyCap rfl (by decide +kernel) a
    obtain ⟨b,len',g'⟩ := keyCap_effect _ base a
    rw [len] at b len'
    split
    · exact f₁
    next h =>
      rw [if_neg h] at b
      have f₂ := f₁.extend 87 valueCap rfl (by decide +kernel) (by simp only [run_append]; exact b)
      have k := g.trans g'
      obtain ⟨c,v,_,k'⟩ := valueCap_effect _ base b (by rw [k.position,k.memory]; exact r40)
      rw [k.memory,k.position] at c v
      split
      · exact f₂
      next h =>
        rw [if_neg h] at c
        have f₃ := f₂.extend 90 valueFit rfl (by decide +kernel) (by simp only [run_append]; exact c)
        obtain ⟨d,_,_⟩ := valueFit_effect _ base c
        rw [BitVec.sub_eq_add_neg,(k.trans k').size,v] at d
        split
        · exact f₃
        next h =>
          rw [if_neg h] at d
          exact f₃.extend 93 keySetup rfl (by decide +kernel) (by simp only [run_append]; exact d)

theorem node_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+224)
    (r16 : s.mem.canRead (position s+16) 8 = true) :
    Fragment l base s (nodePath (s.readReg64 .x10) (s.mem.read64 (position s+16))) := by
  have f₀ := Fragment.atIndex (base := base) l 56 nodeFit rfl (by decide +kernel) pc
  obtain ⟨a,_⟩ := nodeFit_effect s base pc r16
  rw [BitVec.sub_eq_add_neg] at a
  unfold nodePath
  split
  · exact f₀
  next h =>
    rw [if_neg h] at a
    exact f₀.extend 60 nodeDone rfl (by decide +kernel) a

theorem port_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+300)
    (r16 : s.mem.canRead (position s+16) 8 = true) :
    Fragment l base s (portPath (s.mem.read64 (position s+16))) := by
  have f₀ := Fragment.atIndex (base := base) l 75 portFit rfl (by decide +kernel) pc
  obtain ⟨a,_⟩ := portFit_effect s base pc r16
  unfold portPath
  split
  · exact f₀
  next h =>
    rw [if_neg h] at a
    exact f₀.extend 78 endpointDone rfl (by decide +kernel) a

end Discv5.Step.ARM64
