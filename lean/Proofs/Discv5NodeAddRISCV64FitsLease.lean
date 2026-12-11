import Proofs.Discv5NodeAddRISCV64Fits
import Proofs.Discv5NodeAddRISCV64FindGeometry

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64 (aligned_add)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

structure FitsLoans (p : Placement) (s t : Machine) : Prop where
  context : Discv5.IPFits.RISCV64.context t = scratchBase s + 8#64
  candidate : Discv5.IPFits.RISCV64.candidateBase t = (endpointBuffer s).base
  state : Discv5.IPFits.RISCV64.stateBase p t = stateBase p s
  table : Discv5.IPFits.RISCV64.tableLoan p t = tableLoan p s
  stack : (Discv5.IPFits.RISCV64.stack t).base = (stack s).base

theorem fits_loans {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (ctx : t.regs.get? .x10 = some (scratchBase s))
    (candidate : t.regs.get? .x11 = some (endpointBuffer s).base) : FitsLoans p s t := by
  have context : Discv5.IPFits.RISCV64.context t = scratchBase s + 8#64 := by
    simp [Discv5.IPFits.RISCV64.context,ctx]
  have candidateBase : Discv5.IPFits.RISCV64.candidateBase t = (endpointBuffer s).base := by
    simp [Discv5.IPFits.RISCV64.candidateBase,candidate]
  have state : Discv5.IPFits.RISCV64.stateBase p t = stateBase p s := by
    unfold Discv5.IPFits.RISCV64.stateBase
    rw [context]
    exact state_pointer entry frame
  have table : Discv5.IPFits.RISCV64.tableLoan p t = tableLoan p s := by
    simp only [Discv5.IPFits.RISCV64.tableLoan,Discv5.IPFits.RISCV64.tableBase,state]
    rfl
  refine ⟨context,candidateBase,state,table,?_⟩
  change ((t.regs.get? .x2).getD 0) - 112#64 = stackPointer s - 256#64
  rw [sp]
  change stackPointer s - 144#64 - 112#64 = stackPointer s - 256#64
  rw [BitVec.sub_sub]
  rfl

theorem fits_code_in {a base : Address}
    (inside : Discv5.IPFits.RISCV64.InputCode (childPC base .fits) a) : Text base a := by
  rcases inside with main | lan | prefixLoan
  · exact ⟨childCode base .fits,by simp [codeRegions],main⟩
  · exact ⟨lanCode base,by simp [codeRegions],lan⟩
  · exact ⟨prefixCode base,by simp [codeRegions],prefixLoan⟩

theorem fits_stack_in {p : Placement} {s t : Machine} {a : Address}
    (loans : FitsLoans p s t) (inside : (Discv5.IPFits.RISCV64.stack t).Contains a) :
    (stack s).Contains a := by
  change (Discv5.IPFits.RISCV64.stack t).base.toNat ≤ a.toNat ∧
    a.toNat < (Discv5.IPFits.RISCV64.stack t).base.toNat + 112 at inside
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 256
  rw [loans.stack] at inside
  omega

private theorem toNat_add_within (a : Address) (off : Nat) (room : a.toNat + off < 2^64) :
    (a + BitVec.ofNat 64 off).toNat = a.toNat + off := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt room]

theorem fits_data_in {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FitsLoans p s t)
    (owned : Discv5.IPFits.RISCV64.InputData p t a) :
    (scratch s).Contains a ∨ (endpointBuffer s).Contains a ∨
      (stateHeader p s).Contains a ∨ (tableLoan p s).Contains a := by
  rcases owned with context | candidate | policy | table
  · have valid := entry.readValid (scratch s) (by simp [readRegions])
    change (scratchBase s).toNat + 32 ≤ 2^64 at valid
    change (Discv5.IPFits.RISCV64.context t).toNat ≤ a.toNat ∧
      a.toNat < (Discv5.IPFits.RISCV64.context t).toNat + 8 at context
    have offs := toNat_add_within (scratchBase s) 8 (by omega)
    rw [loans.context,show (8#64) = BitVec.ofNat 64 8 from rfl,offs] at context
    left
    change (scratchBase s).toNat ≤ a.toNat ∧ a.toNat < (scratchBase s).toNat + 32
    omega
  · have valid := (endpoint_buffer_geometry entry).1
    change (endpointBuffer s).base.toNat + 32 ≤ 2^64 at valid
    change (Discv5.IPFits.RISCV64.candidateBase t + 8#64).toNat ≤ a.toNat ∧
      a.toNat < (Discv5.IPFits.RISCV64.candidateBase t + 8#64).toNat + 24 at candidate
    have offs := toNat_add_within (endpointBuffer s).base 8 (by omega)
    rw [loans.candidate,show (8#64) = BitVec.ofNat 64 8 from rfl,offs] at candidate
    right; left
    change (endpointBuffer s).base.toNat ≤ a.toNat ∧ a.toNat < (endpointBuffer s).base.toNat + 32
    omega
  · have valid := entry.stateExtent
    change (Discv5.IPFits.RISCV64.stateBase p t + 2056#64).toNat ≤ a.toNat ∧
      a.toNat < (Discv5.IPFits.RISCV64.stateBase p t + 2056#64).toNat + 40 at policy
    have offs := toNat_add_within (stateBase p s) 2056 (by omega)
    rw [loans.state,show (2056#64) = BitVec.ofNat 64 2056 from rfl,offs] at policy
    right; right; left
    change (stateBase p s).toNat ≤ a.toNat ∧ a.toNat < (stateBase p s).toNat + 2096
    omega
  · exact .inr (.inr (.inr (loans.table ▸ table)))

theorem fits_data_readable {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FitsLoans p s t)
    (owned : Discv5.IPFits.RISCV64.InputData p t a) : Readable p s a := by
  rcases fits_data_in entry loans owned with scratchLoan | output | state | table
  · exact ⟨scratch s,by simp [readRegions],scratchLoan⟩
  · exact ⟨stack s,by simp [readRegions],(endpoint_buffer_geometry entry).2.2 _ output⟩
  · exact ⟨stateHeader p s,by simp [readRegions],state⟩
  · exact ⟨tableLoan p s,by simp [readRegions],table⟩

theorem fits_data_apart {p : Placement} {s t : Machine} {base a b : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FitsLoans p s t)
    (input : Discv5.IPFits.RISCV64.InputData p t a)
    (inside : (Discv5.IPFits.RISCV64.stack t).Contains b) : a ≠ b := by
  intro equal
  subst b
  have lower := fits_stack_in loans inside
  rcases fits_data_in entry loans input with ctx | ep | policy | table
  · exact entry.stackApart (scratch s) (by simp) _ lower ctx
  · have bottom := inside.2
    change a.toNat < (Discv5.IPFits.RISCV64.stack t).base.toNat + 112 at bottom
    rw [loans.stack,stack_nat entry] at bottom
    have first := ep.1
    change ((localStack s).base + 112#64).toNat ≤ a.toNat at first
    have localNat := local_stack_nat entry
    have valid := local_stack_valid entry
    change (localStack s).base.toNat + 144 ≤ 2^64 at valid
    rw [show (112#64) = BitVec.ofNat 64 112 from rfl,
      toNat_add_within (localStack s).base 112 (by omega),localNat] at first
    have sp := entry.stackBelow
    omega
  · exact entry.stackApart (stateHeader p s) (by simp) _ lower policy
  · exact entry.stackApart (tableLoan p s) (by simp) _ lower table

theorem fits_stable {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (child : Discv5.IPFits.RISCV64.Stable p t u) : Stable p s u := by
  have childKept : Kept t u := by
    refine ⟨?_,child.1.tags,child.1.effects,child.1.cycles,child.1.nondeterminism⟩
    intro r kept
    apply child.1.registers
    cases r <;> first | rfl | contradiction
  exact ⟨frame.1.1.trans childKept,frame.1.2.trans child.2⟩

theorem fits_input_aligned {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (loans : FitsLoans p s t) (u : Machine) (stable : Discv5.IPFits.RISCV64.Stable p t u)
    (addr : Address) (width : Nat) (accepted : width = 1 ∨ width = 8)
    (inside : ∀ i < width, Discv5.IPFits.RISCV64.InputData p t (addr + BitVec.ofNat 64 i))
    (aligned : addr.toNat % width = 0) : ReadAt (view p u) u addr (p.physical addr) width (.Load .Data) :=
  entry.platform.readRAM u (fits_stable frame stable) addr width
    (accepted.elim .inl (fun h => .inr (.inr h)))
    (fun i hi => fits_data_readable entry loans (inside i hi)) aligned

theorem fits_boundary {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (loans : FitsLoans p s t) :
    Discv5.IPFits.RISCV64.Boundary p t (childPC base .fits) := by
  have read {a : Address} (allowed : Discv5.IPFits.RISCV64.InputData p t a ∨
      (Discv5.IPFits.RISCV64.stack t).Contains a) : Readable p s a := by
    rcases allowed with data | st
    · exact fits_data_readable entry loans data
    · exact ⟨stack s,by simp [readRegions],fits_stack_in loans st⟩
  have write {a : Address} (allowed : (Discv5.IPFits.RISCV64.stack t).Contains a) : Writable p s a :=
    ⟨stack s,by simp [writeRegions],fits_stack_in loans allowed⟩
  refine {
    user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
    profile := fun u st => entry.platform.profile u (fits_stable frame st).1
    fetchRam := ?_
    inputRam := fun u stable addr width accepted aligned inside =>
      fits_input_aligned entry frame loans u stable addr width accepted inside aligned
    stackReadRam := ?_
    stackWriteRam := ?_
    readAddress := fun u st a allowed => entry.platform.addressUnmasked u (fits_stable frame st) a (read allowed)
    dataProfile := fun u st => entry.platform.dataProfile u (fits_stable frame st)
    execGrant := fun a allowed => (entry.platform.execGrant a (fits_code_in allowed)).1
    readGrant := fun a allowed => (entry.platform.readGrant a (read allowed)).1
    writeGrant := fun a allowed => (entry.platform.writeGrant a (write allowed)).1
    normal := fun a allowed => (entry.platform.writeGrant a (write allowed)).2
    contiguous := fun a allowed align =>
      entry.platform.writeContiguous a 8 (.inr rfl) (fun i fit => write (allowed i fit)) align
    disjoint := ?_
    distinct := ?_
  }
  · intro u st a w accepted spans
    apply entry.platform.fetchRAM u (fits_stable frame st) a w accepted
    intro i fit
    rcases spans with main | lan | pre
    · exact fits_code_in (.inl (main i fit))
    · exact fits_code_in (.inr (.inl (lan i fit)))
    · exact fits_code_in (.inr (.inr (pre i fit)))
  · intro u st a allowed align
    exact entry.platform.readRAM u (fits_stable frame st) a 8 (.inr (.inr rfl))
      (fun i fit => read (.inr (allowed i fit))) align
  · intro u st a allowed align
    have ram := entry.platform.writeRAM u (fits_stable frame st) a 8 (.inr (.inr rfl))
      (fun i fit => write (allowed i fit)) align
    exact ⟨ram.trans,ram.permit,ram.data,ram.unmasked,ram.mstatus,ram.user,ram.translationMode⟩
  · intro a b source dest alias
    rcases source with code | data
    · exact entry.platform.codeSeparate b a (write dest) (fits_code_in code) alias.symm
    · exact entry.platform.backingSeparate b a (Ne.symm (fits_data_apart entry loans data dest))
        (write dest) (.inl (read (.inl data))) alias.symm
  · intro a b first second alias
    by_cases same : a = b
    · exact same
    · exact (entry.platform.backingSeparate a b same (write first) (.inr (write second)) alias).elim

end Discv5.NodeAdd.RISCV64
