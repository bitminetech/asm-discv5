import ImportedProofs.Secp256k1Sign.StepDecisions
import ImportedProofs.Secp256k1Sign.StepEntryGuardX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

theorem Guarded.position {s t : Cpu} (h : Guarded s t) :
    X86_64.position t = X86_64.position s :=
  h.cursor

def packetPath (size len family : Word) :=
  if 1280 < len then packetCap
  else if size + (-56) < len then packetCap ++ packetFit
  else if family = 4 then packetCap ++ packetFit ++ packetV4
  else if family = 6 then
    packetCap ++ packetFit ++ packetV4 ++ packetV6
  else
    packetCap ++ packetFit ++ packetV4 ++ packetV6 ++
      rejectFamily

theorem packet_path (s : Cpu) (base : Word) (pc : s.rip = base+160)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true) :
    let t := execute (packetPath (s.regs.rdx) (s.mem.readSize .q (position s+48)) (s.mem.readSize .q (position s+24))) s
    t.rip = base+(if packetOK (s.regs.rdx) (s.mem.readSize .q (position s+48)) (s.mem.readSize .q (position s+24))
      then 478 else 710) ∧ Guarded s t := by
  obtain ⟨a,len,g⟩ := packetCap_effect s base pc live bad
  unfold packetPath packetOK
  by_cases cap : 1280 < s.mem.readSize .q (position s+48)
  · rw [if_pos cap] at a
    rw [if_pos cap,if_pos cap]
    exact ⟨a,g⟩
  rw [if_neg cap] at a
  rw [if_neg cap,if_neg cap]
  obtain ⟨b,h⟩ := packetFit_effect _ base a g.live bad
  rw [g.size,len] at b
  have gh := g.trans h
  by_cases fit : s.regs.rdx + (-56) < s.mem.readSize .q (position s+48)
  · rw [if_pos fit] at b
    rw [if_pos fit,if_pos fit,execute_append]
    exact ⟨b,gh⟩
  rw [if_neg fit] at b
  rw [if_neg fit,if_neg fit]
  obtain ⟨c,f,k⟩ := packetV4_effect _ base b gh.live ok
  rw [gh.memory,gh.position] at c f
  have ghk := gh.trans k
  by_cases four : s.mem.readSize .q (position s+24) = 4
  · rw [if_pos four] at c
    rw [if_pos four,if_pos four,execute_append,execute_append]
    exact ⟨c,ghk⟩
  rw [if_neg four] at c
  rw [if_neg four,if_neg four]
  obtain ⟨d,l⟩ := packetV6_effect _ base c k.live ok
  rw [f] at d
  have ghkl := ghk.trans l
  by_cases six : s.mem.readSize .q (position s+24) = 6
  · rw [if_pos six] at d
    rw [if_pos six,decide_eq_true six,execute_append,execute_append,execute_append]
    exact ⟨d,ghkl⟩
  rw [if_neg six] at d
  rw [if_neg six,decide_eq_false six,execute_append,execute_append,execute_append,execute_append]
  obtain ⟨e,r⟩ := rejectFamily_effect _ base d l.live bad
  exact ⟨e,ghkl.trans r⟩

end Discv5.Step.X86_64
