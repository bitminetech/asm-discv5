import ImportedProofs.Secp256k1Sign.StepHeaderFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


theorem packet_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+124) :
    Fragment l base s (packetPath (s.reg 6) (s.mem.read64 (s.reg 22+48)) (s.mem.read64 (s.reg 22+24))) := by
  unfold packetPath
  have f0 := Fragment.atIndex (base := base) l 44 124 (packetCap.map ordinary) rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ pc
  obtain ⟨a,len,g⟩ := packetCap_effect s base pc
  split
  · exact f0
  rename_i cap
  rw [if_neg cap] at a
  have f1 := f0.extend 47 136 (packetFit.map ordinary) rfl ⟨fun _ => rfl,trivial⟩ a
  obtain ⟨b,h⟩ := packetFit_effect _ base a
  rw [g.size,len] at b
  have gh := g.trans h
  split
  · exact f1
  rename_i fit
  rw [if_neg fit] at b
  have f2 := f1.extend 49 144 (packetV4.map ordinary) rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ (by simp only [run_append]; exact b)
  obtain ⟨c,f,k⟩ := packetV4_effect _ base b
  rw [gh.memory,gh.position] at c f
  split
  · exact f2
  rename_i four
  rw [if_neg four] at c
  have f3 := f2.extend 52 154 (packetV6.map ordinary) rfl ⟨fun _ => rfl,trivial⟩ (by simp only [run_append]; exact c)
  obtain ⟨d,_⟩ := packetV6_effect _ base c
  rw [f] at d
  split
  · exact f3
  rename_i six
  rw [if_neg six] at d
  exact f3.extend 54 160 (rejectFamily.map ordinary) rfl trivial (by simp only [run_append]; exact d)

theorem entry_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+260) :
    Fragment l base s (entryPath (s.reg 6) (s.mem.read64 (s.reg 22+16)) (s.mem.read64 (s.reg 22+40))) := by
  unfold entryPath
  have f0 := Fragment.atIndex (base := base) l 85 260 (keyEmpty.map ordinary) rfl ⟨fun _ => rfl,trivial⟩ pc
  obtain ⟨a,len,g⟩ := keyEmpty_effect s base pc
  split
  · exact f0
  rename_i empty
  rw [if_neg empty] at a
  have f1 := f0.extend 87 268 (keyCap.map ordinary) rfl ⟨fun _ => rfl,trivial⟩ a
  obtain ⟨b,_,h⟩ := keyCap_effect _ base a
  rw [len] at b
  have gh := g.trans h
  split
  · exact f1
  rename_i long
  rw [if_neg long] at b
  have f2 := f1.extend 89 274 (valueCap.map ordinary) rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ (by simp only [run_append]; exact b)
  obtain ⟨c,v,_,k⟩ := valueCap_effect _ base b
  rw [gh.memory,gh.position] at c v
  have ghk := gh.trans k
  split
  · exact f2
  rename_i cap
  rw [if_neg cap] at c
  have f3 := f2.extend 92 286 (valueFit.map ordinary) rfl ⟨fun _ => rfl,trivial⟩ (by simp only [run_append]; exact c)
  obtain ⟨d,_,_⟩ := valueFit_effect _ base c
  rw [ghk.size,v] at d
  split
  · exact f3
  rename_i fit
  rw [if_neg fit] at d
  exact f3.extend 94 294 (keySetup.map ordinary) rfl ⟨fun _ => rfl,trivial⟩ (by simp only [run_append]; exact d)

theorem node_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+174) :
    Fragment l base s (nodePath (s.reg 6) (s.mem.read64 (s.reg 22+16))) := by
  unfold nodePath
  have f0 := Fragment.atIndex (base := base) l 59 174 (nodeFit.map ordinary) rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ pc
  obtain ⟨a,_⟩ := nodeFit_effect s base pc
  split
  · exact f0
  rename_i fit
  rw [if_neg fit] at a
  exact f0.extend 62 186 (nodeDone.map ordinary) rfl trivial a

theorem port_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+234) :
    Fragment l base s (portPath (s.mem.read64 (s.reg 22+16))) := by
  unfold portPath
  have f0 := Fragment.atIndex (base := base) l 77 234 (portFit.map ordinary) rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ pc
  obtain ⟨a,_⟩ := portFit_effect s base pc
  split
  · exact f0
  rename_i fit
  rw [if_neg fit] at a
  exact f0.extend 80 244 (endpointDone.map ordinary) rfl trivial a



end Discv5.Step.RISCV64
