import Proofs.Discv5EntrySetRISCV64Baseline

namespace Discv5.EntrySet.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement push_sp)
set_option linter.unusedSimpArgs false


def DataGranted (p : Placement) (s : Machine) (e : Access) : Prop :=
  (∀ a n, e.read = some (a, n) → ∀ i < n,
    Readable s (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.write = some (a, n) → ∀ i < n,
    Writable s (a + BitVec.ofNat 64 i) ∧ p.writable (a + BitVec.ofNat 64 i))

theorem spill_data_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n < 13) :
    DataGranted p s (observation (pushState p s base n) base ⟨n + 1, by omega⟩) := by
  let index : SiteIndex := ⟨n + 1, by omega⟩
  obtain ⟨_, _, opcode⟩ := spill_opcode n fit index rfl
  have stackReg : (pushState p s base n).regs.get? .x2 = some (stack s).base := push_sp p s base n
  have sign : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  change DataGranted p s (observation (pushState p s base n) base index)
  unfold DataGranted observation observe
  rw [opcode]
  simp only
  constructor
  · intro a w impossible
    contradiction
  · intro a w hit i fits
    simp only [baseRegister, stackReg, Option.getD_some, sign, Option.some.injEq, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩
    have span := (spill_slot entry n fit).1 i fits
    have own : Writable s ((stack s).base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i) := ⟨stack s,by simp [writeRegions],span⟩
    exact ⟨own, (entry.platform.writeGrant _ own).1⟩


theorem spills_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13) :
    ∃ trace, Replay base (link s) s trace (pushState p s base n) ∧
      trace.length = n + 1 ∧ ∀ e ∈ trace, DataGranted p s e := by
  induction n with
  | zero =>
    refine ⟨_, allocate_stack entry, rfl, ?_⟩
    intro e inside
    simp only [List.mem_singleton] at inside
    subst e
    simp [DataGranted, observation, observe, siteAt, sites]
  | succ n ih =>
    obtain ⟨trace, run, size, granted⟩ := ih (by omega)
    refine ⟨_, run.append (spill_one entry n (by omega)), ?_, ?_⟩
    · simp [List.length_append, size]
    · intro e inside
      rcases List.mem_append.mp inside with earlier | later
      · exact granted e earlier
      · simp only [List.mem_singleton] at later
        subst e
        exact spill_data_granted entry n (by omega)



theorem copy_data_granted {p : Placement} {s before after : Machine} {base : Address}
    {trace : List Discv5.Copy.RISCV64.Access}
    (checked : Equal Discv5.Copy.RISCV64.requirements)
    (entry : Discv5.Copy.RISCV64.Entry (copyPlacement p) (copyPC base) before)
    (readLift : ∀ a, (Discv5.Copy.RISCV64.input before).Contains a → Readable s a)
    (writeLift : ∀ a, (Discv5.Copy.RISCV64.output before).Contains a → Writable s a)
    (run : Discv5.Copy.RISCV64.Call (copyPC base) before after trace) :
    ∀ e ∈ trace.map copyAccess, DataGranted p s e := by
  intro event included
  obtain ⟨source,sourceIn,rfl⟩ := List.mem_map.mp included
  have grants := checked.memorySafety (copyPlacement p) (copyPC base) before after _ entry run
  constructor
  · intro addr n read i fit
    change source.read.map (fun a => (a,1)) = some (addr,n) at read
    cases data : source.read with
    | none => simp [data] at read
    | some value =>
      simp only [data,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
      rcases read with ⟨rfl,rfl⟩
      have zero : i = 0 := by omega
      subst i
      have member : value ∈ trace.filterMap Discv5.Copy.RISCV64.Access.read :=
        List.mem_filterMap.mpr ⟨source,sourceIn,data⟩
      have granted := grants.2.1 value member
      simpa [copyPlacement] using (show Readable s value ∧ p.readable value from ⟨readLift value granted.1,granted.2⟩)
  · intro addr n write i fit
    change source.write.map (fun a => (a,1)) = some (addr,n) at write
    cases data : source.write with
    | none => simp [data] at write
    | some value =>
      simp only [data,Option.map_some,Option.some.injEq,Prod.mk.injEq] at write
      rcases write with ⟨rfl,rfl⟩
      have zero : i = 0 := by omega
      subst i
      have member : value ∈ trace.filterMap Discv5.Copy.RISCV64.Access.write :=
        List.mem_filterMap.mpr ⟨source,sourceIn,data⟩
      have granted := grants.2.2.1 value member
      simpa [copyPlacement] using (show Writable s value ∧ p.writable value from ⟨writeLift value granted.1,granted.2⟩)

theorem spill_failure_write {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n < 13) :
    FailureWrite s (observation (pushState p s base n) base ⟨n+1,by omega⟩) := by
  let index : SiteIndex := ⟨n+1,by omega⟩
  obtain ⟨_,_,opcode⟩ := spill_opcode n fit index rfl
  have stackReg : (pushState p s base n).regs.get? .x2 = some (stack s).base := push_sp p s base n
  have sign : (BitVec.ofNat 12 (8*n)).signExtend 64 = BitVec.ofNat 64 (8*n) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  change FailureWrite s (observation (pushState p s base n) base index)
  unfold FailureWrite observation observe
  rw [opcode]
  intro a width hit i fits
  simp only [baseRegister,stackReg,Option.getD_some,sign,Option.some.injEq,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩
  exact (spill_slot entry n fit).1 i fits

theorem spills_failure_write {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13) :
    ∃ trace, Replay base (link s) s trace (pushState p s base n) ∧ trace.length = n+1 ∧
      ∀ e ∈ trace, FailureWrite s e := by
  induction n with
  | zero =>
    refine ⟨_,allocate_stack entry,rfl,?_⟩
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    simp [FailureWrite,observation,observe,siteAt,sites]
  | succ n ih =>
    obtain ⟨trace,run,length,writes⟩ := ih (by omega)
    refine ⟨_,run.append (spill_one entry n (by omega)),by simp [List.length_append,length],?_⟩
    intro e member
    rcases List.mem_append.mp member with old | new
    · exact writes e old
    · simp only [List.mem_singleton] at new
      subst e
      exact spill_failure_write entry n (by omega)

theorem data_granted_no_access {p : Placement} {initial current : Machine} {base : Address} {i : SiteIndex}
    (noRead : (observation current base i).read = none)
    (noWrite : (observation current base i).write = none) :
    DataGranted p initial (observation current base i) := by
  constructor
  · intro a n hit
    rw [noRead] at hit
    contradiction
  · intro a n hit
    rw [noWrite] at hit
    contradiction

theorem data_granted_load {p : Placement} {initial current : Machine} {base : Address} {i : SiteIndex}
    (entry : Entry p initial base) (offset : BitVec 12) (src dst : regidx) (signed : Bool) (width : Nat)
    (opcode : (siteAt i).scalar = .LOAD (offset,src,dst,signed,Int.ofNat width))
    (span : ∀ j < width, Readable initial (baseRegister current src + offset.signExtend 64 + BitVec.ofNat 64 j)) :
    DataGranted p initial (observation current base i) := by
  unfold DataGranted observation observe
  rw [opcode]
  simp only [Int.toNat_natCast]
  constructor
  · intro a n hit j fit
    simp only [Option.some.injEq,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩
    have readable := span j fit
    exact ⟨readable,(entry.platform.readGrant _ readable).1⟩
  · intro a n hit
    contradiction

theorem data_granted_store {p : Placement} {initial current : Machine} {base : Address} {i : SiteIndex}
    (entry : Entry p initial base) (offset : BitVec 12) (src dst : regidx) (width : Nat)
    (opcode : (siteAt i).scalar = .STORE (offset,src,dst,Int.ofNat width))
    (span : ∀ j < width, Writable initial (baseRegister current dst + offset.signExtend 64 + BitVec.ofNat 64 j)) :
    DataGranted p initial (observation current base i) := by
  unfold DataGranted observation observe
  rw [opcode]
  simp only [Int.toNat_natCast]
  constructor
  · intro a n hit
    contradiction
  · intro a n hit j fit
    simp only [Option.some.injEq,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩
    have writable := span j fit
    exact ⟨writable,(entry.platform.writeGrant _ writable).1⟩

end Discv5.EntrySet.RISCV64
