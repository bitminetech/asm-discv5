import ImportedProofs.Secp256k1Sign.StepPacketPathRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def nodePath (size len : Word) :=
  if size + (-24) < len then (nodeFit.map ordinary)
  else (nodeFit.map ordinary) ++ (nodeDone.map ordinary)

theorem node_path (s : CPU) (base : Word) (pc : s.pc = base+174) :
    let t := execute (nodePath (s.reg 6) (s.mem.read64 (s.reg 22+16))) s
    t.pc = base+(if nodeOK (s.reg 6) (s.mem.read64 (s.reg 22+16)) then 348 else 530) ∧
    Guarded s t := by
  obtain ⟨a,g⟩ := nodeFit_effect s base pc
  unfold nodePath nodeOK
  by_cases fit : s.reg 6 + (-24) < s.mem.read64 (s.reg 22+16)
  · rw [if_pos fit] at a
    rw [if_pos fit,if_pos fit]
    exact ⟨a,g⟩
  rw [if_neg fit] at a
  rw [if_neg fit,if_neg fit,run_append]
  obtain ⟨b,h⟩ := nodeDone_effect _ base a
  exact ⟨b,g.trans h⟩

def portPath (port : Word) :=
  if 65536 ≤ port then (portFit.map ordinary)
  else (portFit.map ordinary) ++ (endpointDone.map ordinary)

theorem port_path (s : CPU) (base : Word) (pc : s.pc = base+234) :
    let t := execute (portPath (s.mem.read64 (s.reg 22+16))) s
    t.pc = base+(if 65536 ≤ s.mem.read64 (s.reg 22+16) then 530 else 348) ∧
    Guarded s t := by
  obtain ⟨a,g⟩ := portFit_effect s base pc
  unfold portPath
  by_cases fit : 65536 ≤ s.mem.read64 (s.reg 22+16)
  · rw [if_pos fit] at a
    rw [if_pos fit,if_pos fit]
    exact ⟨a,g⟩
  rw [if_neg fit] at a
  rw [if_neg fit,if_neg fit,run_append]
  obtain ⟨b,h⟩ := endpointDone_effect _ base a
  exact ⟨b,g.trans h⟩

def endpointPath (family port : Word) :=
  if family = 4 then (endpointV4.map ordinary) ++ portPath port
  else if family ≠ 6 then (endpointV4.map ordinary) ++ (endpointV6.map ordinary)
  else (endpointV4.map ordinary) ++ (endpointV6.map ordinary) ++ portPath port

theorem endpoint_path (s : CPU) (base : Word) (pc : s.pc = base+218) :
    let t := execute (endpointPath (s.mem.read64 (s.reg 22+24)) (s.mem.read64 (s.reg 22+16))) s
    t.pc = base+(if endpointOK (s.mem.read64 (s.reg 22+24)) (s.mem.read64 (s.reg 22+16))
      then 348 else 530) ∧ Guarded s t := by
  have finish (t : CPU) (atPort : t.pc = base+234) (k : Guarded s t) :
      let u := execute (portPath (s.mem.read64 (s.reg 22+16))) t
      u.pc = base+(if 65536 ≤ s.mem.read64 (s.reg 22+16) then 530 else 348) ∧
      Guarded s u := by
    have h := port_path t base atPort
    rw [k.memory,k.position] at h
    exact ⟨h.1,k.trans h.2⟩
  obtain ⟨a,f,g⟩ := endpointV4_effect s base pc
  unfold endpointPath endpointOK
  let invalid := s.mem.read64 (s.reg 22+24) ≠ 4 ∧ s.mem.read64 (s.reg 22+24) ≠ 6
  by_cases four : s.mem.read64 (s.reg 22+24) = 4
  · rw [if_pos four] at a
    rw [if_pos four,if_neg (show ¬invalid from fun h => h.1 four),run_append]
    obtain ⟨p,m⟩ := finish _ a g
    refine ⟨?_,m⟩
    rw [p]
    split <;> rfl
  rw [if_neg four] at a
  rw [if_neg four]
  obtain ⟨b,h⟩ := endpointV6_effect _ base a
  rw [f] at b
  have gh := g.trans h
  by_cases six : s.mem.read64 (s.reg 22+24) ≠ 6
  · rw [if_pos six] at b
    rw [if_pos six,if_pos (show invalid from ⟨four,six⟩),run_append]
    exact ⟨b,gh⟩
  rw [if_neg six] at b
  rw [if_neg six,if_neg (show ¬invalid from fun h => six h.2),run_append,run_append]
  obtain ⟨p,m⟩ := finish _ b gh
  refine ⟨?_,m⟩
  rw [p]
  split <;> rfl

end Discv5.Step.RISCV64
