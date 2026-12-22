import ImportedProofs.Secp256k1Sign.DatagramPhaseRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

structure MiddleAccess (s : CPU) : Prop where
  family : SafeOperands s .family
  clear : familyWord s = 4#64 → SafeOperands (applyArgs familyTest s) .clear
  packet : SafeOperands (normalized s) .packet

def Runtime.packetTick (r : Runtime layout ordinary) (tick : Nat) (s : CPU) :=
  tick + r.width .family + if familyWord s = 4#64 then r.width .clear else 0

def Runtime.middle (r : Runtime layout ordinary) (tick : Nat) (m : RegisterMachine)
    (s : CPU) (o : RegisterMachine) :=
  ∃ n z, r.localRun tick m s .family n ∧
    (if familyWord s = 4#64 then
      r.localRun (tick + r.width .family) n (applyArgs familyTest s) .clear z
     else z = n) ∧
    r.phase (r.packetTick tick s) z (normalized s) .packet .copyPacket o

theorem Running.middle (h : Running r m s) (tick : Nat)
    (pc : s.pc = r.initial.pc+48) (ok : MiddleAccess s) :
    ∃ o, r.middle tick m s o ∧ Running r o (toPayload r.link r.initial.pc (normalized s)) := by
  obtain ⟨u,read,first⟩ := h.block tick .family pc ok.family
  have branch : ∃ z, (if familyWord s = 4#64 then
      r.localRun (tick + r.width .family) u (applyArgs familyTest s) .clear z
     else z = u) ∧ Running r z (normalized s) := by
    by_cases four : familyWord s = 4#64
    · have next := (family_effect s _ pc).1
      rw [if_pos four] at next
      obtain ⟨z,writes,done⟩ := first.block (tick + r.width .family) .clear next (ok.clear four)
      exact ⟨z,by rw [if_pos four]; exact writes,by rw [normalized,if_pos four]; exact done⟩
    · exact ⟨u,by rw [if_neg four],by rw [normalized,if_neg four]; exact first⟩
  obtain ⟨z,writes,done⟩ := branch
  have ip := (normalize_effect s _ pc).1
  have call := (packet_effect (normalized s)).1
  rw [ip,BitVec.add_assoc] at call
  obtain ⟨o,stage,last⟩ := done.advance (r.packetTick tick s) .packet .copyPacket ip ok.packet call
  exact ⟨o,⟨u,z,read,writes,stage⟩,last⟩

theorem Running.decode (h : Running r m s) (tick : Nat)
    (pc : s.pc = r.initial.pc+112) (ok : SafeOperands s .decode) :
    ∃ o, r.phase tick m s .decode .packetDecode o ∧
      Running r o (toDecoder r.link r.initial.pc s) := by
  have call := (decode_effect s).1
  rw [pc,BitVec.add_assoc] at call
  exact h.advance tick .decode .packetDecode pc ok call

end Discv5.OnDatagram.RISCV64
