import Proofs.Discv5ShellNowLinuxRISCV64Observations

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

theorem patch_stable {place : Placement} {initial s : Machine} {a : Address}
    (peer : Peer place initial a) (b : BitVec 8) : Stable place (pc initial) s (patch s a b) := by
  refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, MetadataFrame.insert peer.1 _, ?_⟩
  intro v pinned
  have different : a.toNat ≠ (place.backing v).toNat :=
    fun eq => peer.2.1 v pinned (BitVec.eq_of_toNat_eq eq.symm)
  simp [patch, Std.ExtHashMap.getElem?_insert, different]

theorem Entry.patched {place : Placement} {s : Machine} (entry : Entry place s)
    (a : Address) (b : BitVec 8) (peer : Peer place s a) : Entry place (patch s a b) := by
  refine { entry with ram := ?_ }
  have compatible {t : Machine} (live : Stable place (pc s) (patch s a b) t) :
      Stable place (pc s) s t := (patch_stable peer b).trans live
  refine { entry.ram with profile := ?_, fetchRAM := ?_, stackRAM := ?_, unmasked := ?_, dataProfile := ?_ }
  · exact fun t live => entry.ram.profile t (compatible live)
  · exact fun t live => entry.ram.fetchRAM t (compatible live)
  · exact fun t live => entry.ram.stackRAM t (compatible live)
  · exact fun t live => entry.ram.unmasked t (compatible live)
  · exact fun t live => entry.ram.dataProfile t (compatible live)

private theorem insert_comm {mem : Std.ExtHashMap Nat (BitVec 8)}
    {a p : Nat} {aValue pValue : BitVec 8} (apart : p ≠ a) :
    (mem.insert a aValue).insert p pValue = (mem.insert p pValue).insert a aValue := by
  apply Std.ExtHashMap.ext_getElem?
  intro q
  simp only [Std.ExtHashMap.getElem?_insert]
  by_cases same : q = p
  · subst q
    simp [Ne.symm apart]
  · by_cases peer : q = a
    · subst q
      simp [apart]
    · simp [Ne.symm same, Ne.symm peer]

theorem peer_clock_commute {place : Placement} {s : Machine} (entry : Entry place s)
    (a : Address) (b : BitVec 8) (peer : Peer place s a) (writes : List (Fin 16 × BitVec 8))
    (mem : Std.ExtHashMap Nat (BitVec 8)) :
    clockWrites place (timespec (sp s)).base writes (mem.insert a.toNat b) =
      (clockWrites place (timespec (sp s)).base writes mem).insert a.toNat b := by
  induction writes generalizing mem with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨i, v⟩ := pair
    let addr := place.backing ((timespec (sp s)).base + BitVec.ofNat 64 i.val)
    have apart : addr.toNat ≠ a.toNat := fun same =>
      peer.2.2 ⟨_, offset_in_region entry.stackExtent i.isLt, BitVec.eq_of_toNat_eq same⟩
    unfold clockWrites
    rw [List.foldl_cons, List.foldl_cons]
    change clockWrites place (timespec (sp s)).base tail ((mem.insert a.toNat b).insert addr.toNat v) =
      (clockWrites place (timespec (sp s)).base tail (mem.insert addr.toNat v)).insert a.toNat b
    rw [insert_comm apart, ih]

theorem peer_outcome {place : Placement} {c : ClockCompletion} {s t : Machine} {events : List Observation}
    (entry : Entry place s) (done : finished place c s t events) (a : Address) (b : BitVec 8) (peer : Peer place s a) :
    ∃ after, finished place c (patch s a b) after events ∧
      after.regs.get? .x10 = t.regs.get? .x10 ∧ after.regs.get? .x2 = t.regs.get? .x2 ∧
      Kept t after ∧ after.mem = (patch t a b).mem := by
  obtain ⟨original, exactTrace⟩ := exact_completed entry done
  obtain ⟨t', differ⟩ := run_verified (entry.patched a b peer) c
  have trace : programTrace (pc (patch s a b)) (sp (patch s a b)) c = events := exactTrace.symm
  have frame : t'.mem = (patch t a b).mem := by
    rw [differ.memory]
    change clockWrites place (timespec (sp s)).base c.bytes (s.mem.insert a.toNat b) = t.mem.insert a.toNat b
    rw [peer_clock_commute entry a b peer, original.memory]
  refine ⟨t', trace ▸ differ.finished, differ.value.trans original.value.symm,
    differ.stack.trans original.stack.symm, ?_, frame⟩
  exact ⟨fun r keep => (differ.kept.registers r keep).trans (original.kept.registers r keep).symm,
    differ.kept.tags.trans original.kept.tags.symm, differ.kept.output.trans original.kept.output.symm,
    differ.kept.counter.trans original.kept.counter.symm, differ.kept.choice.trans original.kept.choice.symm⟩

end Discv5.ShellNow.LinuxRISCV64
