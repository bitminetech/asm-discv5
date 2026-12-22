import ImportedProofs.Secp256k1Sign.StepDecisions
import ImportedProofs.Secp256k1Sign.StepEntryGuardRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

theorem Guarded.position {s t : CPU} (h : Guarded s t) :
    t.reg 22 = s.reg 22 :=
  h.args 22 (by decide) (by decide)

def packetPath (size len family : Word) :=
  if 1280 < len then (packetCap.map ordinary)
  else if size + (-56) < len then (packetCap.map ordinary) ++ (packetFit.map ordinary)
  else if family = 4 then (packetCap.map ordinary) ++ (packetFit.map ordinary) ++ (packetV4.map ordinary)
  else if family = 6 then
    (packetCap.map ordinary) ++ (packetFit.map ordinary) ++ (packetV4.map ordinary) ++ (packetV6.map ordinary)
  else
    (packetCap.map ordinary) ++ (packetFit.map ordinary) ++ (packetV4.map ordinary) ++ (packetV6.map ordinary) ++
      (rejectFamily.map ordinary)

theorem packet_path (s : CPU) (base : Word) (pc : s.pc = base+124) :
    let t := execute (packetPath (s.reg 6) (s.mem.read64 (s.reg 22+48)) (s.mem.read64 (s.reg 22+24))) s
    t.pc = base+(if packetOK (s.reg 6) (s.mem.read64 (s.reg 22+48)) (s.mem.read64 (s.reg 22+24))
      then 348 else 530) ∧ Guarded s t := by
  obtain ⟨a,len,g⟩ := packetCap_effect s base pc
  unfold packetPath packetOK
  by_cases cap : 1280 < s.mem.read64 (s.reg 22+48)
  · rw [if_pos cap] at a
    rw [if_pos cap,if_pos cap]
    exact ⟨a,g⟩
  rw [if_neg cap] at a
  rw [if_neg cap,if_neg cap]
  obtain ⟨b,h⟩ := packetFit_effect _ base a
  rw [g.size,len] at b
  have gh := g.trans h
  by_cases fit : s.reg 6 + (-56) < s.mem.read64 (s.reg 22+48)
  · rw [if_pos fit] at b
    rw [if_pos fit,if_pos fit,run_append]
    exact ⟨b,gh⟩
  rw [if_neg fit] at b
  rw [if_neg fit,if_neg fit]
  obtain ⟨c,f,k⟩ := packetV4_effect _ base b
  rw [gh.memory,gh.position] at c f
  have ghk := gh.trans k
  by_cases four : s.mem.read64 (s.reg 22+24) = 4
  · rw [if_pos four] at c
    rw [if_pos four,if_pos four,run_append,run_append]
    exact ⟨c,ghk⟩
  rw [if_neg four] at c
  rw [if_neg four,if_neg four]
  obtain ⟨d,l⟩ := packetV6_effect _ base c
  rw [f] at d
  have ghkl := ghk.trans l
  by_cases six : s.mem.read64 (s.reg 22+24) = 6
  · rw [if_pos six] at d
    rw [if_pos six,decide_eq_true six,run_append,run_append,run_append]
    exact ⟨d,ghkl⟩
  rw [if_neg six] at d
  rw [if_neg six,decide_eq_false six,run_append,run_append,run_append,run_append]
  obtain ⟨e,r⟩ := rejectFamily_effect _ base d
  exact ⟨e,ghkl.trans r⟩

end Discv5.Step.RISCV64
