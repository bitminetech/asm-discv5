import Proofs.Discv5NodeAddRISCV64Fetch
import Proofs.Discv5SetEndpointRISCV64Endpoint
import Models.Discv5NodeAddRISCV64Contract

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem patch_stable {p : Placement} {s t : Machine} {peer : Address}
    (stable : Stable p s t) (ordinary : p.ordinary peer) (byte : BitVec 8) :
    Stable p s (patch t peer byte) :=
  ⟨⟨stable.1.registers,stable.1.tags,stable.1.effects,stable.1.cycles,stable.1.choices⟩, stable.2.trans (RAMFrame.insert ordinary byte)⟩

theorem patch_loan_byte {p : Placement} {s t : Machine} {base peer addr : Address} {byte : BitVec 8}
    (outside : PeerOutside p s base peer)
    (loan : Text base addr ∨ Readable p s addr ∨ Writable p s addr) :
    (view p (patch t peer byte)).byteAt addr = (view p t).byteAt addr := by
  have apart : (p.physical addr).toNat ≠ peer.toNat :=
    fun eq => outside.2 addr loan (BitVec.eq_of_toNat_eq eq)
  change ((t.mem.insert peer.toNat byte)[(p.physical addr).toNat]?).getD 0 =
    (t.mem[(p.physical addr).toNat]?).getD 0
  rw [Std.ExtHashMap.getElem?_insert]
  simp [Ne.symm apart]

theorem patch_loan_bytes {p : Placement} {s t : Machine} {base peer addr : Address}
    {width : Nat} {byte : BitVec 8} (outside : PeerOutside p s base peer)
    (loan : SpanOf (fun a => Text base a ∨ Readable p s a ∨ Writable p s a) addr width) :
    mappedBytes (view p (patch t peer byte)) addr width = mappedBytes (view p t) addr width :=
  Discv5.SetEndpoint.RISCV64.mappedBytes_congr_at _ _ (fun i fit => patch_loan_byte outside (loan i fit))

theorem caller_fetch_patch {p : Placement} {s t : Machine} {base peer : Address} {byte : BitVec 8}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (outside : PeerOutside p s base peer) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run (patch t peer byte) = .ok (siteAt i).encoding.fetchResult (patch t peer byte) := by
  apply fetch_loaded entry (patch_stable frame.1 outside.1 byte) _ i pc
  intro j fit
  have inside : Text base (base + BitVec.ofNat 64 j) := by
    refine ⟨callerCode base,by simp [codeRegions],?_⟩
    apply offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions]))
    have len : linkedBytes.length = 354 := by decide +kernel
    rw [len] at fit
    change j < 356
    omega
  exact (patch_loan_byte outside (.inl inside)).trans (caller_loaded entry frame j fit)

theorem caller_read_patch {p : Placement} {s t : Machine} {base peer addr : Address}
    {width : Nat} {byte : BitVec 8} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (frame : Frame p s t) (outside : PeerOutside p s base peer)
    (size : width = 1 ∨ width = 4 ∨ width = 8) (aligned : addr.toNat % width = 0)
    (loan : SpanOf (Readable p s) addr width) :
    ReadAt (view p t) (patch t peer byte) addr (p.physical addr) width (.Load .Data) := by
  have read := entry.platform.readRAM _ (patch_stable frame.1 outside.1 byte) addr width size loan aligned
  have same := patch_loan_bytes (t := t) (byte := byte) outside fun i fit => .inr (.inl (loan i fit))
  exact ⟨read.1, by rw [← same]; exact read.2⟩

private theorem insert_peer {s : Machine} {address peer : Address} {value byte : BitVec 8}
    (apart : address ≠ peer) : patch (patch s address value) peer byte = patch (patch s peer byte) address value := by
  have memory : (s.mem.insert address.toNat value).insert peer.toNat byte =
      (s.mem.insert peer.toNat byte).insert address.toNat value := by
    apply Std.ExtHashMap.ext_getElem?
    intro a
    have distinct : address.toNat ≠ peer.toNat := fun eq => apart (BitVec.eq_of_toNat_eq eq)
    simp only [Std.ExtHashMap.getElem?_insert]
    by_cases left : a = address.toNat
    · subst a
      simp [Ne.symm distinct]
    by_cases right : a = peer.toNat
    · subst a
      simp [distinct]
    simp [Ne.symm left,Ne.symm right]
  simp [patch,memory]

theorem writeRAM_patch (s : Machine) (address peer : Address) (byte : BitVec 8)
    (width : Nat) (word : BitVec (8 * width))
    (apart : ∀ i < width, address + BitVec.ofNat 64 i ≠ peer) :
    Discv5.ENREndpoint.RISCV64.writeRAM (patch s peer byte) address width word =
      patch (Discv5.ENREndpoint.RISCV64.writeRAM s address width word) peer byte := by
  have memory : (Discv5.ENREndpoint.RISCV64.writeRAM (patch s peer byte) address width word).mem =
      (patch (Discv5.ENREndpoint.RISCV64.writeRAM s address width word) peer byte).mem := by
    have valid (i : Nat) (inside : i ∈ List.range width) := apart i (List.mem_range.mp inside)
    unfold Discv5.ENREndpoint.RISCV64.writeRAM
    change (List.range width).foldl _ (patch s peer byte).mem =
      ((List.range width).foldl _ s.mem).insert peer.toNat byte
    generalize (List.range width) = indices at valid ⊢
    clear apart
    induction indices generalizing s with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      let first := address + BitVec.ofNat 64 i
      let value := (word >>> (8 * i)).setWidth 8
      have same : (patch (patch s first value) peer byte).mem =
          (patch (patch s peer byte) first value).mem :=
        congrArg (·.mem) (insert_peer (s := s) (value := value) (byte := byte)
          (valid i (List.mem_cons_self ..)))
      change rest.foldl _ (patch (patch s peer byte) first value).mem =
        (rest.foldl _ (patch s first value).mem).insert peer.toNat byte
      rw [← same]
      exact ih (patch s first value) (fun j inside => valid j (List.mem_cons_of_mem _ inside))
  exact congrArg (fun mem => {s with mem := mem}) memory

end Discv5.NodeAdd.RISCV64
