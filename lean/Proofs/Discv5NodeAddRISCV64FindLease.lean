import Proofs.Discv5NodeAddRISCV64FindGeometry

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem find_data_read {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FindLoans p s t)
    (data : Discv5.NodeFind.RISCV64.InputData p t a) : Readable p s a := by
  rcases find_data_in entry loans data with context | needle | table
  · exact ⟨scratch s, by simp [readRegions], context⟩
  · exact ⟨enrInput s, by simp [readRegions], needle⟩
  · exact ⟨tableLoan p s, by simp [readRegions], table⟩

theorem find_stack_not_input {p : Placement} {s t : Machine} {base addr : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FindLoans p s t)
    (stacked : (Discv5.NodeFind.RISCV64.stack t).Contains addr) :
    ¬Discv5.NodeFind.RISCV64.InputData p t addr := by
  intro same
  have rootStack := find_stack_in loans stacked
  rcases find_data_in entry loans same with context | needle | table
  · exact entry.stackApart (scratch s) (by simp) addr rootStack context
  · exact entry.stackApart (enrInput s) (by simp) addr rootStack needle
  · exact entry.stackApart (tableLoan p s) (by simp) addr rootStack table

theorem find_stack_not_code {p : Placement} {s t : Machine} {base addr : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FindLoans p s t)
    (stacked : (Discv5.NodeFind.RISCV64.stack t).Contains addr) :
    ¬Discv5.NodeFind.RISCV64.InputCode (childPC base .find) addr := by
  intro same
  obtain ⟨r, inCode, belongs⟩ := find_code_in same
  exact entry.stackApart r (List.mem_append_right _ inCode) addr (find_stack_in loans stacked) belongs

theorem find_boundary {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (loans : FindLoans p s t) (contextSpan : SpanOf (Readable p s) (Discv5.NodeFind.RISCV64.context t) 8)
    (aligned : (Discv5.NodeFind.RISCV64.context t).toNat % 8 = 0) :
    Discv5.NodeFind.RISCV64.Boundary p t (childPC base .find) := by
  have stable (u : Machine) (child : Discv5.NodeFind.RISCV64.Stable p t u) : Stable p s u :=
    ⟨frame.1.1.trans (find_kept child.1), frame.1.2.trans child.2⟩
  have stackRead {a : Address} (inside : (Discv5.NodeFind.RISCV64.stack t).Contains a) : Readable p s a :=
    ⟨stack s, by simp [readRegions], find_stack_in loans inside⟩
  have stackWrite {a : Address} (inside : (Discv5.NodeFind.RISCV64.stack t).Contains a) : Writable p s a :=
    ⟨stack s, by simp [writeRegions], find_stack_in loans inside⟩
  have read {a : Address} (access : Discv5.NodeFind.RISCV64.InputData p t a ∨ (Discv5.NodeFind.RISCV64.stack t).Contains a) :
      Readable p s a := access.elim (find_data_read entry loans) stackRead
  refine {
    user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
    profile := fun u child => entry.platform.profile u (stable u child).1
    fetchRam := ?_
    bytesRam := ?_
    contextRam := fun u child => entry.platform.readRAM u (stable u child) _ 8 (.inr (.inr rfl)) contextSpan aligned
    stackReadRam := fun u child a span align => entry.platform.readRAM u (stable u child) a 8 (.inr (.inr rfl))
      (fun j hj => stackRead (span j hj)) align
    stackWriteRam := ?_
    readAddress := fun u child a access => entry.platform.addressUnmasked u (stable u child) a (read access)
    dataProfile := fun u child => entry.platform.dataProfile u (stable u child)
    execGrant := fun a access => (entry.platform.execGrant a (find_code_in access)).1
    readGrant := fun a access => (entry.platform.readGrant a (read access)).1
    writeGrant := fun a inside => (entry.platform.writeGrant a (stackWrite inside)).1
    normal := fun a inside => (entry.platform.writeGrant a (stackWrite inside)).2
    contiguous := fun a span align => entry.platform.writeContiguous a 8 (.inr rfl)
      (fun j hj => stackWrite (span j hj)) align
    disjoint := ?_
    distinct := ?_
  }
  · intro u child a w width granule
    exact entry.platform.fetchRAM u (stable u child) a w width (fun j hj =>
      find_code_in (granule.elim (fun caller => .inl (caller j hj)) (fun callee => .inr (callee j hj))))
  · intro u child a data
    have span : SpanOf (Readable p s) a 1 := by
      intro j hj
      have eq : j = 0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using find_data_read entry loans (.inr data)
    exact entry.platform.readRAM u (stable u child) a 1 (.inl rfl) span (Nat.mod_one _)
  · intro u child a span align
    have ram := entry.platform.writeRAM u (stable u child) a 8 (.inr (.inr rfl))
      (fun j hj => stackWrite (span j hj)) align
    exact ⟨ram.trans, ram.permit, ram.data, ram.unmasked, ram.mstatus, ram.user, ram.translationMode⟩
  · intro a b access written alias
    rcases access with code | data
    · exact entry.platform.codeSeparate b a (stackWrite written) (find_code_in code) alias.symm
    · have distinct : b ≠ a := fun equal => find_stack_not_input entry loans (equal ▸ written) data
      exact entry.platform.backingSeparate b a distinct (stackWrite written) (.inl (read (.inl data))) alias.symm
  · intro a b left right alias
    apply Classical.byContradiction
    intro neq
    exact entry.platform.backingSeparate a b neq (stackWrite left) (.inr (stackWrite right)) alias

end Discv5.NodeAdd.RISCV64
