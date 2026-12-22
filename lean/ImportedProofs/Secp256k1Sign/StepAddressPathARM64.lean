import ImportedProofs.Secp256k1Sign.StepPacketPathARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def nodePath (size len : Word) :=
  if size + (-24) < len then nodeFit
  else nodeFit ++ nodeDone

theorem node_path (s : State) (base : Word) (pc : s.pc = base+224)
    (r16 : s.mem.canRead (position s+16) 8 = true) :
    let t := runDecoded (nodePath (s.readReg64 .x10) (s.mem.read64 (position s+16))) s
    t.pc = base+(if nodeOK (s.readReg64 .x10) (s.mem.read64 (position s+16)) then 444 else 680) ∧
    Guarded s t := by
  obtain ⟨a,g⟩ := nodeFit_effect s base pc r16
  rw [BitVec.sub_eq_add_neg] at a
  unfold nodePath nodeOK
  by_cases fit : s.readReg64 .x10 + (-24) < s.mem.read64 (position s+16)
  · rw [if_pos fit] at a
    rw [if_pos fit,if_pos fit]
    exact ⟨a,g⟩
  rw [if_neg fit] at a
  rw [if_neg fit,if_neg fit,run_append]
  obtain ⟨b,h⟩ := nodeDone_effect _ base a
  exact ⟨b,g.trans h⟩

def portPath (port : Word) :=
  if 65536 ≤ port then portFit
  else portFit ++ endpointDone

theorem port_path (s : State) (base : Word) (pc : s.pc = base+300)
    (r16 : s.mem.canRead (position s+16) 8 = true) :
    let t := runDecoded (portPath (s.mem.read64 (position s+16))) s
    t.pc = base+(if 65536 ≤ s.mem.read64 (position s+16) then 680 else 444) ∧
    Guarded s t := by
  obtain ⟨a,g⟩ := portFit_effect s base pc r16
  unfold portPath
  by_cases fit : 65536 ≤ s.mem.read64 (position s+16)
  · rw [if_pos fit] at a
    rw [if_pos fit,if_pos fit]
    exact ⟨a,g⟩
  rw [if_neg fit] at a
  rw [if_neg fit,if_neg fit,run_append]
  obtain ⟨b,h⟩ := endpointDone_effect _ base a
  exact ⟨b,g.trans h⟩

def endpointPath (family port : Word) :=
  if family = 4 then endpointV4 ++ portPath port
  else if family ≠ 6 then endpointV4 ++ endpointV6
  else endpointV4 ++ endpointV6 ++ portPath port

theorem endpoint_path (s : State) (base : Word) (pc : s.pc = base+280)
    (r24 : s.mem.canRead (position s+24) 8 = true)
    (r16 : s.mem.canRead (position s+16) 8 = true) :
    let t := runDecoded (endpointPath (s.mem.read64 (position s+24)) (s.mem.read64 (position s+16))) s
    t.pc = base+(if endpointOK (s.mem.read64 (position s+24)) (s.mem.read64 (position s+16))
      then 444 else 680) ∧ Guarded s t := by
  have finish (t : State) (atPort : t.pc = base+300) (k : Guarded s t) :
      let u := runDecoded (portPath (s.mem.read64 (position s+16))) t
      u.pc = base+(if 65536 ≤ s.mem.read64 (position s+16) then 680 else 444) ∧
      Guarded s u := by
    have h := port_path t base atPort (by rw [k.position,k.memory]; exact r16)
    rw [k.memory,k.position] at h
    exact ⟨h.1,k.trans h.2⟩
  obtain ⟨a,f,g⟩ := endpointV4_effect s base pc r24
  unfold endpointPath endpointOK
  let invalid := s.mem.read64 (position s+24) ≠ 4 ∧ s.mem.read64 (position s+24) ≠ 6
  by_cases four : s.mem.read64 (position s+24) = 4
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
  by_cases six : s.mem.read64 (position s+24) ≠ 6
  · rw [if_pos six] at b
    rw [if_pos six,if_pos (show invalid from ⟨four,six⟩),run_append]
    exact ⟨b,gh⟩
  rw [if_neg six] at b
  rw [if_neg six,if_neg (show ¬invalid from fun h => six h.2),run_append,run_append]
  obtain ⟨p,m⟩ := finish _ b gh
  refine ⟨?_,m⟩
  rw [p]
  split <;> rfl

end Discv5.Step.ARM64
