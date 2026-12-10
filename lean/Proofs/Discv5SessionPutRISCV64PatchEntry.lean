import Proofs.Discv5SessionPutRISCV64PublicSelection
import Proofs.Discv5SessionPutRISCV64CodeRegions
import Proofs.Discv5CopyRISCV64Contract
import Proofs.Discv5SessionFindRISCV64Loans

namespace Discv5.SessionPut.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SessionFind.RISCV64 (slotData request endpointBytes mappedBytes_equal)
open Discv5.SessionFind (slotCount)

theorem patch_stable {p : Placement} {s u : Machine} {base phys : Address}
    (stable : Discv5.SessionFind.RISCV64.Stable p s u) (peer : Peer p s base phys) (b : BitVec 8) :
    Discv5.SessionFind.RISCV64.Stable p s (patchRAM u phys b) :=
  ⟨stable.1.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    stable.2.trans (RAMFrame.insert peer.ordinary b)⟩

theorem patch_byte {p : Placement} {t : Machine} {phys addr : Address} (b : BitVec 8)
    (apart : p.physical addr ≠ phys) : (view p (patchRAM t phys b)).byteAt addr = (view p t).byteAt addr := by
  change ((patchRAM t phys b).mem[(p.physical addr).toNat]?).getD 0 = _
  rw [Discv5.Copy.RISCV64.patchRAM_outside]
  · rfl
  · exact fun eq => apart (BitVec.eq_of_toNat_eq eq)

private theorem patch_table {p : Placement} {s : Machine} {base phys : Address}
    (entry : Entry p s base) (peer : Peer p s base phys) (b : BitVec 8) :
    table p (patchRAM s phys b) = table p s := by
  apply congrArg (· + 0x30db0#64)
  change mappedBytes (view p (patchRAM s phys b)) (Discv5.SessionFind.RISCV64.context s) 8 =
    mappedBytes (view p s) (Discv5.SessionFind.RISCV64.context s) 8
  exact mappedBytes_equal _ _ _ _ (fun i hi => patch_byte b
    (peer.read _ (.inl (.inl (context_span entry i hi)))))

theorem patch_public {p : Placement} {s : Machine} {base phys : Address}
    (entry : Entry p s base) (peer : Peer p s base phys) (b : BitVec 8) :
    PublicEq p p s (patchRAM s phys b) := by
  have tab := patch_table entry peer b
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, tab.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i fits
    exact (patch_byte b (peer.read _ (.inl (.inr (.inr (.inl
      (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.needleValid i fits))))))).symm
  · intro i fits
    exact (patch_byte b (peer.read _ (.inl (.inr (.inr (.inr (.inl
      (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.endpointValid i fits)))))))).symm
  · intro j fits
    unfold slotData
    change mappedBytes (view p s) _ 8 = mappedBytes (view p (patchRAM s phys b)) _ 8
    rw [show Discv5.SessionFind.RISCV64.table p (patchRAM s phys b) = _ from tab]
    exact (mappedBytes_equal _ _ _ _ (fun i hi => patch_byte b
      (peer.read _ (.inr (.inl (table_field entry fits (offset := 64) (width := 8) (by decide) i hi)))))).symm
  · intro j fits live i hi
    unfold slotData
    rw [show Discv5.SessionFind.RISCV64.table p (patchRAM s phys b) = _ from tab]
    exact (patch_byte b (peer.read _ (.inr (.inl (table_field entry fits
      (offset := 0) (width := 32) (by decide) i hi))))).symm
  · intro j fits live i hi
    unfold slotData
    rw [show Discv5.SessionFind.RISCV64.table p (patchRAM s phys b) = _ from tab]
    exact (patch_byte b (peer.read _ (.inr (.inl (table_field entry fits
      (offset := 32) (width := 32) (by decide) i hi))))).symm

theorem patch_entry {p : Placement} {s : Machine} {base phys : Address}
    (entry : Entry p s base) (peer : Peer p s base phys) (b : BitVec 8) :
    Entry p (patchRAM s phys b) base := by
  let next := patchRAM s phys b
  have contextBytes := patch_table entry peer b
  have selected := (public_selection (patch_public entry peer b)).symm
  have tableRegion : tableLoan p next = tableLoan p s := congrArg
    (fun a => (⟨a, Discv5.SessionFind.slotCount * Discv5.SessionFind.slotSize⟩ : Region)) contextBytes
  have output : outputSlot p next = outputSlot p s :=
    congrArg (fun a => (⟨a, Discv5.SessionFind.slotSize⟩ : Region)) selected
  have frozen : ∀ t, Discv5.SessionFind.RISCV64.Stable p next t →
      Discv5.SessionFind.RISCV64.Stable p s t :=
    fun t env => ⟨(patch_stable ⟨.refl s, .refl _ _⟩ peer b).1.trans env.1,
      (RAMFrame.insert peer.ordinary b).trans env.2⟩
  have imm (a : Address) : ImmutableData p next a = ImmutableData p s a := by
    unfold ImmutableData
    rw [tableRegion, output]
    rfl
  have rd (a : Address) : Readable p next a = Readable p s a := by
    unfold Readable
    rw [imm, tableRegion]
    rfl
  have wr (a : Address) : Writable p next a = Writable p s a := by
    unfold Writable
    rw [output]
    rfl
  have platform : Boundary p next base := {
    user := entry.platform.user
    profile := fun t kept => entry.platform.profile t
      (((patch_stable ⟨.refl s, .refl _ _⟩ peer b).1).trans kept)
    dataProfile := fun t ok => entry.platform.dataProfile t (frozen t ok)
    fetchRAM := fun t ok addr width kind span => entry.platform.fetchRAM t (frozen t ok) addr width kind span
    bytesRAM := fun t ok addr allowed => entry.platform.bytesRAM t (frozen t ok) addr (rd addr ▸ allowed)
    wordRAM := fun t ok addr span aligned => entry.platform.wordRAM t (frozen t ok) addr
      (fun i hi => rd _ ▸ span i hi) aligned
    writeByte := fun t ok addr span => entry.platform.writeByte t (frozen t ok) addr (output ▸ span)
    writeWord := fun t ok addr span aligned => entry.platform.writeWord t (frozen t ok) addr
      (fun i hi => wr _ ▸ span i hi) aligned
    address := fun t ok a allowed => entry.platform.address t (frozen t ok) a (rd a ▸ allowed)
    execGrant := entry.platform.execGrant
    readGrant := fun a owned => entry.platform.readGrant a (rd a ▸ owned)
    writeGrant := fun a owned => entry.platform.writeGrant a (wr a ▸ owned)
    ordinary := fun a owned => entry.platform.ordinary a
      (owned.elim Or.inl (fun data => data.elim (fun r => .inr (.inl (rd a ▸ r))) (fun w => .inr (.inr (wr a ▸ w)))))
    contiguous := fun addr span aligned i hi => entry.platform.contiguous addr (fun j hj => wr _ ▸ span j hj) aligned i hi
    immutable := fun a c thing writes => entry.platform.immutable a c (thing.elim Or.inl
      (fun immutable => .inr (imm a ▸ immutable))) (wr c ▸ writes)
    distinct := fun a c ay cy eq => entry.platform.distinct a c (wr a ▸ ay) (wr c ▸ cy) eq
  }
  have statePointerEqual : Discv5.SessionFind.RISCV64.statePointer p next =
      Discv5.SessionFind.RISCV64.statePointer p s := by
    have h := congrArg (· - 0x30db0#64) contextBytes
    change Discv5.SessionFind.RISCV64.statePointer p next + 0x30db0#64 - 0x30db0#64 =
      Discv5.SessionFind.RISCV64.statePointer p s + 0x30db0#64 - 0x30db0#64 at h
    simpa only [BitVec.add_sub_cancel] using h
  refine {
    pc := entry.pc
    aligned := entry.aligned
    below := entry.below
    callerValid := entry.callerValid
    callerLoaded := ?_
    findLoaded := ?_
    equalLoaded := ?_
    copyLoaded := ?_
    stackReg := entry.stackReg
    stackAligned := entry.stackAligned
    stackLower := entry.stackLower
    scratchReg := entry.scratchReg
    needleReg := entry.needleReg
    endpointReg := entry.endpointReg
    readKeyReg := entry.readKeyReg
    writeKeyReg := entry.writeKeyReg
    contextValid := entry.contextValid
    tableValid := statePointerEqual.symm ▸ entry.tableValid
    needleValid := entry.needleValid
    endpointValid := entry.endpointValid
    writeKeyValid := entry.writeKeyValid
    readKeyValid := entry.readKeyValid
    scratchAligned := entry.scratchAligned
    tableAligned := contextBytes.symm ▸ entry.tableAligned
    writeKeyAligned := entry.writeKeyAligned
    readKeyAligned := entry.readKeyAligned
    stackApart := ?_
    linkReg := entry.linkReg
    linkAligned := entry.linkAligned
    linkExecutable := entry.linkExecutable
    linkApart := entry.linkApart
    saved := entry.saved
    platform := platform
  }
  · intro i fits
    have index : i < 208 := by change i < 204 at fits; omega
    exact (patch_byte b (peer.code _ (.inl (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _
      entry.callerValid i index)))).trans (entry.callerLoaded i fits)
  · intro i fits
    have index : i < 140 := by change i < 138 at fits; omega
    exact (patch_byte b (peer.code _ (.inr (.inl (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _
      (find_geometry entry).1 i index))))).trans (entry.findLoaded i fits)
  · intro i fits
    have index : i < 36 := by change i < 34 at fits; omega
    exact (patch_byte b (peer.code _ (.inr (.inr (.inl (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _
      (find_geometry entry).2.1 i index)))))).trans (entry.equalLoaded i fits)
  · refine Discv5.Copy.RISCV64.patch_keeps_code_physical entry.copyLoaded ?_ b
    intro i
    have index : i.val < 20 := by have h := i.isLt; change i.val < 20 at h; exact h
    exact peer.code _ (.inr (.inr (.inr (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _
      (copy_code_valid entry) i index))))
  · intro addr stackAddress
    have apart := entry.stackApart addr stackAddress
    refine ⟨apart.1, ?_, apart.2.2⟩
    intro touched
    apply apart.2.1
    rcases touched with context | cell | id | ep
    · exact .inl context
    · exact .inr (.inl (Eq.mp (congrArg (fun r : Region => r.Contains addr) tableRegion) cell))
    · exact .inr (.inr (.inl id))
    · exact .inr (.inr (.inr ep))

theorem patch_mapped_word {p : Placement} {s : Machine} {a phys : Address}
    (b : BitVec 8) (inside : ∀ i < 8, p.physical (a + BitVec.ofNat 64 i) ≠ phys) :
    mappedBytes (view p (patchRAM s phys b)) a 8 = mappedBytes (view p s) a 8 :=
  mappedBytes_equal _ _ _ _ (fun i hi => patch_byte b (inside i hi))

private theorem write_two {s : Machine} {p a : Address} {value b : BitVec 8} (apart : p ≠ a) :
    patchRAM (patchRAM s p value) a b = patchRAM (patchRAM s a b) p value := by
  unfold patchRAM
  congr 1
  apply Std.ExtHashMap.ext_getElem?
  intro q
  have different : p.toNat ≠ a.toNat := fun eq => apart (BitVec.eq_of_toNat_eq eq)
  simp only [Std.ExtHashMap.getElem?_insert]
  by_cases left : q = p.toNat
  · subst q
    simp [Ne.symm different]
  · by_cases right : q = a.toNat
    · subst q
      simp [different]
    · simp [Ne.symm left, Ne.symm right]

theorem patch_word_commutes {p : Placement} {s u : Machine} {base addr phys value : Address}
    (entry : Entry p s base) (peer : Peer p s base phys)
    (span : SpanOf (Writable p s) addr 8) (aligned : addr.toNat % 8 = 0) (b : BitVec 8) :
    Discv5.Bucket.RISCV64.patchWord (patchRAM u phys b) (p.physical addr) value =
      patchRAM (Discv5.Bucket.RISCV64.patchWord u (p.physical addr) value) phys b := by
  let write := fun (m : Machine) (i : Nat) =>
    patchRAM m (p.physical addr + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)
  have outside (i : Nat) (listed : i ∈ List.range 8) : p.physical addr + BitVec.ofNat 64 i ≠ phys := by
    have fits := List.mem_range.mp listed
    rw [← entry.platform.contiguous addr span aligned i fits]
    exact peer.write _ (span i fits)
  change (List.range 8).foldl write (patchRAM u phys b) = patchRAM ((List.range 8).foldl write u) phys b
  generalize List.range 8 = offsets at *
  induction offsets generalizing u with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons]
    have step := write_two (s := u) (value := (value >>> (8 * i)).setWidth 8) (b := b)
      (outside i (List.mem_cons_self ..))
    change patchRAM (write u i) phys b = write (patchRAM u phys b) i at step
    rw [← step]
    exact ih (fun j member => outside j (List.mem_cons_of_mem _ member))

end Discv5.SessionPut.RISCV64
