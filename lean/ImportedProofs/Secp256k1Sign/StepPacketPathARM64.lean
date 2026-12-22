import ImportedProofs.Secp256k1Sign.StepDecisions
import ImportedProofs.Secp256k1Sign.StepEntryGuardARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

theorem Guarded.position {s t : State} (h : Guarded s t) :
    ARM64.position t = ARM64.position s :=
  h.args 24 (by decide)

def packetPath (size len family : Word) :=
  if 1280 < len then packetCap
  else if size + (-56) < len then packetCap ++ packetFit
  else if family = 4 then packetCap ++ packetFit ++ packetV4
  else if family = 6 then
    packetCap ++ packetFit ++ packetV4 ++ packetV6
  else
    packetCap ++ packetFit ++ packetV4 ++ packetV6 ++
      rejectFamily

theorem packet_path (s : State) (base : Word) (pc : s.pc = base+160)
    (r48 : s.mem.canRead (position s+48) 8 = true)
    (r24 : s.mem.canRead (position s+24) 8 = true) :
    let t := runDecoded (packetPath (s.readReg64 .x10) (s.mem.read64 (position s+48)) (s.mem.read64 (position s+24))) s
    t.pc = base+(if packetOK (s.readReg64 .x10) (s.mem.read64 (position s+48)) (s.mem.read64 (position s+24))
      then 444 else 680) ∧ Guarded s t := by
  obtain ⟨a,len,g⟩ := packetCap_effect s base pc r48
  unfold packetPath packetOK
  by_cases cap : 1280 < s.mem.read64 (position s+48)
  · rw [if_pos cap] at a
    rw [if_pos cap,if_pos cap]
    exact ⟨a,g⟩
  rw [if_neg cap] at a
  rw [if_neg cap,if_neg cap]
  obtain ⟨b,h⟩ := packetFit_effect _ base a
  rw [BitVec.sub_eq_add_neg,g.size,len] at b
  have gh := g.trans h
  by_cases fit : s.readReg64 .x10 + (-56) < s.mem.read64 (position s+48)
  · rw [if_pos fit] at b
    rw [if_pos fit,if_pos fit,run_append]
    exact ⟨b,gh⟩
  rw [if_neg fit] at b
  rw [if_neg fit,if_neg fit]
  obtain ⟨c,f,k⟩ := packetV4_effect _ base b (by rw [gh.position,gh.memory]; exact r24)
  rw [gh.memory,gh.position] at c f
  have ghk := gh.trans k
  by_cases four : s.mem.read64 (position s+24) = 4
  · rw [if_pos four] at c
    rw [if_pos four,if_pos four,run_append,run_append]
    exact ⟨c,ghk⟩
  rw [if_neg four] at c
  rw [if_neg four,if_neg four]
  obtain ⟨d,l⟩ := packetV6_effect _ base c
  rw [f] at d
  have ghkl := ghk.trans l
  by_cases six : s.mem.read64 (position s+24) = 6
  · rw [if_pos six] at d
    rw [if_pos six,decide_eq_true six,run_append,run_append,run_append]
    exact ⟨d,ghkl⟩
  rw [if_neg six] at d
  rw [if_neg six,decide_eq_false six,run_append,run_append,run_append,run_append]
  obtain ⟨e,r⟩ := rejectFamily_effect _ base d
  exact ⟨e,ghkl.trans r⟩

end Discv5.Step.ARM64
