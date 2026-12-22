import ImportedProofs.Secp256k1Sign.StepHeaderFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


theorem packet_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+160)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true) :
    Fragment l base s (packetPath (s.regs.rdx) (s.mem.readSize .q (position s+48)) (s.mem.readSize .q (position s+24))) := by
  have m : Matches l guardSites := guards_decoded l
  unfold packetPath
  have f0 := Fragment.atOffset (base := base) 160 packetCap (m.slice 0 _ _ rfl) (by decide +kernel) pc
  obtain ⟨a,len,g⟩ := packetCap_effect s base pc live bad
  split
  · exact f0
  rename_i cap
  rw [if_neg cap] at a
  have f1 := f0.extend 177 packetFit (m.slice 3 _ _ rfl) (by decide +kernel) a
  obtain ⟨b,h⟩ := packetFit_effect _ base a g.live bad
  rw [g.size,len] at b
  have gh := g.trans h
  split
  · exact f1
  rename_i fit
  rw [if_neg fit] at b
  have f2 := f1.extend 190 packetV4 (m.slice 6 _ _ rfl) (by decide +kernel) (by simp only [execute_append]; exact b)
  obtain ⟨c,f,k⟩ := packetV4_effect _ base b gh.live ok
  rw [gh.memory,gh.position] at c f
  split
  · exact f2
  rename_i four
  rw [if_neg four] at c
  have f3 := f2.extend 204 packetV6 (m.slice 9 _ _ rfl) (by decide +kernel) (by simp only [execute_append]; exact c)
  obtain ⟨d,_⟩ := packetV6_effect _ base c k.live ok
  rw [f] at d
  split
  · exact f3
  rename_i six
  rw [if_neg six] at d
  exact f3.extend 214 rejectFamily (m.slice 11 _ _ rfl) (by decide +kernel) (by simp only [execute_append]; exact d)

theorem entry_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+349)
    (live : s.ms = none)
    (bad : canonical (base+710) = true) :
    Fragment l base s (entryPath (s.regs.rdx) (s.mem.readSize .q (position s+16)) (s.mem.readSize .q (position s+40))) := by
  have m : Matches l guardSites := guards_decoded l
  unfold entryPath
  have f0 := Fragment.atOffset (base := base) 349 keyEmpty (m.slice 25 _ _ rfl) (by decide +kernel) pc
  obtain ⟨a,len,g⟩ := keyEmpty_effect s base pc live bad
  split
  · exact f0
  rename_i empty
  rw [if_neg empty] at a
  have f1 := f0.extend 362 keyCap (m.slice 28 _ _ rfl) (by decide +kernel) a
  obtain ⟨b,_,h⟩ := keyCap_effect _ base a g.live bad
  rw [len] at b
  have gh := g.trans h
  split
  · exact f1
  rename_i long
  rw [if_neg long] at b
  have f2 := f1.extend 372 valueCap (m.slice 30 _ _ rfl) (by decide +kernel) (by simp only [execute_append]; exact b)
  obtain ⟨c,v,_,k⟩ := valueCap_effect _ base b h.live bad
  rw [gh.memory,gh.position] at c v
  have ghk := gh.trans k
  split
  · exact f2
  rename_i cap
  rw [if_neg cap] at c
  have f3 := f2.extend 386 valueFit (m.slice 33 _ _ rfl) (by decide +kernel) (by simp only [execute_append]; exact c)
  obtain ⟨d,_,_⟩ := valueFit_effect _ base c k.live bad
  rw [ghk.size,v] at d
  split
  · exact f3
  rename_i fit
  rw [if_neg fit] at d
  exact f3.extend 399 keySetup (m.slice 36 _ _ rfl) (by decide +kernel) (by simp only [execute_append]; exact d)

theorem node_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+235)
    (live : s.ms = none)
    (bad : canonical (base+710) = true) :
    Fragment l base s (nodePath (s.regs.rdx) (s.mem.readSize .q (position s+16))) := by
  have m : Matches l guardSites := guards_decoded l
  unfold nodePath
  have f0 := Fragment.atOffset (base := base) 235 nodeFit (m.slice 12 _ _ rfl) (by decide +kernel) pc
  obtain ⟨a,_⟩ := nodeFit_effect s base pc live bad
  split
  · exact f0
  rename_i fit
  rw [if_neg fit] at a
  exact f0.extend 252 nodeDone (m.slice 16 _ _ rfl) (by decide +kernel) a

theorem port_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+314)
    (live : s.ms = none)
    (bad : canonical (base+710) = true) :
    Fragment l base s (portPath (s.mem.readSize .q (position s+16))) := by
  have m : Matches l guardSites := guards_decoded l
  unfold portPath
  have f0 := Fragment.atOffset (base := base) 314 portFit (m.slice 22 _ _ rfl) (by decide +kernel) pc
  obtain ⟨a,_⟩ := portFit_effect s base pc live bad
  split
  · exact f0
  rename_i fit
  rw [if_neg fit] at a
  exact f0.extend 328 endpointDone (m.slice 24 _ _ rfl) (by decide +kernel) a

end Discv5.Step.X86_64
