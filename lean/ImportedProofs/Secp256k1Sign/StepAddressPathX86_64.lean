import ImportedProofs.Secp256k1Sign.StepPacketPathX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def nodePath (size len : Word) :=
  if size + (-24) < len then nodeFit
  else nodeFit ++ nodeDone

theorem node_path (s : Cpu) (base : Word) (pc : s.rip = base+235)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true) :
    let t := execute (nodePath (s.regs.rdx) (s.mem.readSize .q (position s+16))) s
    t.rip = base+(if nodeOK (s.regs.rdx) (s.mem.readSize .q (position s+16)) then 478 else 710) ∧
    Guarded s t := by
  obtain ⟨a,g⟩ := nodeFit_effect s base pc live bad
  unfold nodePath nodeOK
  by_cases fit : s.regs.rdx + (-24) < s.mem.readSize .q (position s+16)
  · rw [if_pos fit] at a
    rw [if_pos fit,if_pos fit]
    exact ⟨a,g⟩
  rw [if_neg fit] at a
  rw [if_neg fit,if_neg fit,execute_append]
  obtain ⟨b,h⟩ := nodeDone_effect _ base a g.live ok
  exact ⟨b,g.trans h⟩

def portPath (port : Word) :=
  if 65536 ≤ port then portFit
  else portFit ++ endpointDone

theorem port_path (s : Cpu) (base : Word) (pc : s.rip = base+314)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true) :
    let t := execute (portPath (s.mem.readSize .q (position s+16))) s
    t.rip = base+(if 65536 ≤ s.mem.readSize .q (position s+16) then 710 else 478) ∧
    Guarded s t := by
  obtain ⟨a,g⟩ := portFit_effect s base pc live bad
  unfold portPath
  by_cases fit : 65536 ≤ s.mem.readSize .q (position s+16)
  · rw [if_pos fit] at a
    rw [if_pos fit,if_pos fit]
    exact ⟨a,g⟩
  rw [if_neg fit] at a
  rw [if_neg fit,if_neg fit,execute_append]
  obtain ⟨b,h⟩ := endpointDone_effect _ base a g.live ok
  exact ⟨b,g.trans h⟩

def endpointPath (family port : Word) :=
  if family = 4 then endpointV4 ++ portPath port
  else if family ≠ 6 then endpointV4 ++ endpointV6
  else endpointV4 ++ endpointV6 ++ portPath port

theorem endpoint_path (s : Cpu) (base : Word) (pc : s.rip = base+294)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true) :
    let t := execute (endpointPath (s.mem.readSize .q (position s+24)) (s.mem.readSize .q (position s+16))) s
    t.rip = base+(if endpointOK (s.mem.readSize .q (position s+24)) (s.mem.readSize .q (position s+16))
      then 478 else 710) ∧ Guarded s t := by
  have finish (t : Cpu) (atPort : t.rip = base+314) (k : Guarded s t) :
      let u := execute (portPath (s.mem.readSize .q (position s+16))) t
      u.rip = base+(if 65536 ≤ s.mem.readSize .q (position s+16) then 710 else 478) ∧
      Guarded s u := by
    have h := port_path t base atPort k.live bad ok
    rw [k.memory,k.position] at h
    exact ⟨h.1,k.trans h.2⟩
  obtain ⟨a,f,g⟩ := endpointV4_effect s base pc live port
  unfold endpointPath endpointOK
  let invalid := s.mem.readSize .q (position s+24) ≠ 4 ∧ s.mem.readSize .q (position s+24) ≠ 6
  by_cases four : s.mem.readSize .q (position s+24) = 4
  · rw [if_pos four] at a
    rw [if_pos four,if_neg (show ¬invalid from fun h => h.1 four),execute_append]
    obtain ⟨p,m⟩ := finish _ a g
    refine ⟨?_,m⟩
    rw [p]
    split <;> rfl
  rw [if_neg four] at a
  rw [if_neg four]
  obtain ⟨b,h⟩ := endpointV6_effect _ base a g.live bad
  rw [f] at b
  have gh := g.trans h
  by_cases six : s.mem.readSize .q (position s+24) ≠ 6
  · rw [if_pos six] at b
    rw [if_pos six,if_pos (show invalid from ⟨four,six⟩),execute_append]
    exact ⟨b,gh⟩
  rw [if_neg six] at b
  rw [if_neg six,if_neg (show ¬invalid from fun h => six h.2),execute_append,execute_append]
  obtain ⟨p,m⟩ := finish _ b gh
  refine ⟨?_,m⟩
  rw [p]
  split <;> rfl

end Discv5.Step.X86_64
