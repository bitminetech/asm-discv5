import ImportedProofs.Discv5SendWhoareyouRISCV64.Footprint

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

variable {g : Program} {s t : CPU} {m n : RegisterMachine} {actual : Nat} {challenge : Challenge}

variable {plan : Schedule g} {k : RegisterMachine}

theorem tail_preserves {j ops queue leave} {entered : RegisterMachine}
    (entry : NativeEntry g s entered actual challenge)
    (tail : TailPath g.binary g.base g.layout g.place s actual plan.tail m j queue ops leave n) :
    Preserved plan s actual m n := by
  obtain ⟨child, _, out, branch, _, _, pre, ptr, q, _, done, rfl, _, _, path⟩ := tail
  have beginCall : Branch plan s .sendPacket m child := ⟨j, branch⟩
  have checked := Discv5.SendPacket.RISCV64.execution_facts RISCV64.discv5_action.equal
    RISCV64.discv5_copy.equal pre done
  have kept := RISCV64.discv5_send_packet.equal.effects _ _ _ _ _ _ pre done
  have queueResult : Preserved plan s actual child out := by
    refine ⟨⟨kept.effects, kept.tags, kept.choices, kept.cycles⟩, ?_⟩
    refine ⟨?_, checked.1.frame.stable.2.present⟩
    intro phys outside
    apply checked.1.frame.outside
    rintro ⟨a, writable, eq⟩
    have same := (entry.space.mapping a).symm.trans eq.symm
    apply outside
    refine .inl ⟨a, ?_, same⟩
    rcases writable with stack | buffer
    · exact .inr (.inl (ptr.stack_inside entry.space.lower stack).1)
    · exact .inr (.inr (q.region ▸ buffer))
  refine ((beginCall.preserves entry).trans queueResult).trans
    ((history_preserves _ ?_).trans (native_preserves entry path ?_))
  · rintro rfl a hit
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hit)
    rfl
  · rintro rfl a hit
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hit
    rfl

theorem Execution.preserves {tr : Observation} (run : Execution plan s actual challenge m n tr)
    (entry : NativeEntry g s m actual challenge) : Preserved plan s actual m n := by
  obtain ⟨_, _, _, _, front, _, mid, tail⟩ := run
  exact ((front.preserves entry).trans (mid.preserves entry)).trans (tail_preserves entry tail)

theorem Execution.serial_frame {tr : Observation}
    (run : Execution (serial g) s actual challenge m n tr) (entry : NativeEntry g s m actual challenge) :
    RAMFrame (writablePhysical g.layout s actual) m n := by
  refine ⟨?_,(run.preserves entry).frame.present⟩
  intro a outside
  apply (run.preserves entry).frame.outside
  rintro (write | peer)
  · exact outside write
  · exact peer.1 rfl

theorem Execution.protected_frame {tr : Observation} (run : Execution plan s actual challenge m n tr)
    (entry : NativeEntry g s m actual challenge)
    (a : Addr) (seen : g.layout.observed a)
    (outside : ¬writablePhysical g.layout s actual (g.layout.backing a)) :
    n.mem[(g.layout.backing a).toNat]? = m.mem[(g.layout.backing a).toNat]? := by
  apply (run.preserves entry).frame.outside
  rintro (write | ⟨_, peer, hit⟩)
  · exact outside write
  · exact peer.apart a seen hit.symm

end Discv5.SendWhoareyou.RISCV64
