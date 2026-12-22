import Requirements.Discv5ShellCloseLinuxRISCV64
import Proofs.Discv5ShellCloseLinuxRISCV64Memory

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (GPR Registers agrees pc link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option linter.unusedSimpArgs false

theorem patch_preserves {place : Placement} {initial s : Machine} {a : Address}
    (b : BitVec 8) (peer : Peer place initial a) :
    Stable place (pc initial) s (patch s a b) := by
  refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, MetadataFrame.insert peer.1 _, ?_⟩
  intro v borrowed
  have apart : (place.backing v).toNat ≠ a.toNat :=
    fun eq => peer.2.1 v borrowed (BitVec.eq_of_toNat_eq eq)
  simp [patch, Std.ExtHashMap.getElem?_insert, Ne.symm apart]

private theorem insertIndependently (s : Machine) (p a : Address) (v b : BitVec 8) (apart : p ≠ a) :
    (patch (patch s p v) a b).mem = (patch (patch s a b) p v).mem := by
  unfold patch
  apply Std.ExtHashMap.ext_getElem?
  intro q
  have different : p.toNat ≠ a.toNat := fun h => apart (BitVec.eq_of_toNat_eq h)
  simp only [Std.ExtHashMap.getElem?_insert]
  by_cases left : q = p.toNat
  · subst q
    simp [different, Ne.symm different]
  · by_cases right : q = a.toNat
    · subst q
      simp [different, Ne.symm different]
    · simp [Ne.symm left, Ne.symm right]

theorem writeRAM_peer (s : Machine) (p a : Address) (b : BitVec 8) (w : Nat)
    (data : BitVec (8 * w)) (away : ∀ i < w, p + BitVec.ofNat 64 i ≠ a) :
    (writeRAM (patch s a b) p w data).mem = (patch (writeRAM s p w data) a b).mem := by
  have valid (i : Nat) (present : i ∈ List.range w) := away i (List.mem_range.mp present)
  unfold writeRAM
  change (List.range w).foldl _ (patch s a b).mem = ((List.range w).foldl _ s.mem).insert a.toNat b
  generalize eq : List.range w = indices at valid ⊢
  clear eq away
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons]
    let x := p + BitVec.ofNat 64 i
    let byte := (data >>> (8 * i)).setWidth 8
    have same := insertIndependently s x a byte b (valid i (List.mem_cons_self ..))
    change tail.foldl _ (patch (patch s a b) x byte).mem =
      (tail.foldl _ (patch s x byte).mem).insert a.toNat b
    rw [← same]
    exact ih (patch s x byte) (fun j member => valid j (List.mem_cons_of_mem _ member))


theorem word_patch {place : Placement} {initial s : Machine} {a : Address}
    {byte : BitVec 8} (peer : Peer place initial a)
    {origin : Address} (inside : Span (context (input initial)) origin 8) :
    found place (patch s a byte) origin = found place s origin := by
  have same (v : Address) (owned : (context (input initial)).Contains v) :
      (contextView place (patch s a byte)).byteAt v = (contextView place s).byteAt v := by
    have different : a.toNat ≠ (place.backing v).toNat :=
      fun eq => peer.2.2.1 v owned (BitVec.eq_of_toNat_eq eq).symm
    simp [contextView, patch, Std.ExtHashMap.getElem?_insert, different]
  have mapped (v : Address) (n : Nat) (bounds : Span (context (input initial)) v n) :
      mappedBytes (contextView place (patch s a byte)) v n = mappedBytes (contextView place s) v n := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      have low := same v (by simpa using bounds 0 (by omega))
      cases n with
      | zero => exact low
      | succ n =>
        have tail : Span (context (input initial)) (v + 1#64) (n + 1) := by
          intro i fits
          rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
          exact bounds (1 + i) (by omega)
        change (mappedBytes (contextView place (patch s a byte)) (v + 1#64) (n + 1) ++
          (contextView place (patch s a byte)).byteAt v) =
          (mappedBytes (contextView place s) (v + 1#64) (n + 1) ++ (contextView place s).byteAt v)
        rw [low, ih _ tail]
  exact mapped origin 8 inside

theorem patch_cursor {place : Placement} {initial s : Machine} {i : Slot} {rf : Registers} {a : Address}
    (atSite : Cursor place initial i rf s) (byte : BitVec 8) (peer : Peer place initial a) :
    Cursor place initial i rf (patch s a byte) :=
  ⟨atSite.stable.trans (patch_preserves byte peer), atSite.known, atSite.atPC⟩

theorem patch_ram_word {place : Placement} {initial s : Machine} {a : Address} {owned : Option Socket}
    {table : DescriptorTable} (entry : Entry place owned table initial) (byte : BitVec 8)
    (peer : Peer place initial a) (data : BitVec 64) :
    writeRAM (patch s a byte) (place.backing (input initial)) 8 data =
      patch (writeRAM s (place.backing (input initial)) 8 data) a byte := by
  have memory := writeRAM_peer s (place.backing (input initial)) a byte 8 data (fun i fits equal =>
    peer.2.2.1 _ (offset_in_region entry.contextValid (by change i < 64; omega))
      ((entry.ram.contiguous i fits).trans equal))
  cases s
  simp only [writeRAM, patch] at memory ⊢
  rw [memory]

end Discv5.ShellClose.LinuxRISCV64
