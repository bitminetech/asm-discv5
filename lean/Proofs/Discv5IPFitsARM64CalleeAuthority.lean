import Proofs.Discv5IPFitsARM64Authority
import Proofs.Discv5IPFitsARM64LANCall
import Proofs.Discv5IPFitsReference

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (writeBytes_allPerm)
open Discv5.ENREndpoint.ARM64 (canRead_same)

private theorem executable_bytes (m : Memory) (pc : Address) (width : Nat)
    (grant : ∀ i < width, m.canExec (pc + BitVec.ofNat 64 i) 1 = true) :
    m.canExec pc width = true := by
  induction width generalizing pc with
  | zero => rfl
  | succ width ih =>
    unfold Memory.canExec at *
    rw [Nat.add_comm width 1, Discv5.Zero.ARM64.allPerm_split]
    refine Bool.and_eq_true_iff.mpr ⟨by simpa using grant 0 (by omega), ih _ ?_⟩
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grant (1 + i) (by omega)

theorem LANCall.parent_grant {initial child : State} {region : Region} (entry : Entry initial)
    (childPC : child.pc = lanTarget initial.pc) (childMem : child.mem = spilled initial)
    (separate : region.Disjoint (stack initial))
    (within : ∀ a, (IPLAN.ARM64.input child).Contains a → region.Contains a)
    (readLoan : ∀ a width, Span region a width →
      (Span (candidateLoan initial) a width ∨ Span (tableLoan initial) a width))
    {observation : IPLAN.ARM64.Observation}
    (grant : IPLAN.ARM64.Granted child observation) :
    Granted initial (LANCall.event observation) := by
  have code : Span (lanCode initial) observation.pc 4 := by
    intro i hi
    have claim := (grant.2.1 i hi).1
    change (Region.mk child.pc 212).Contains _ at claim
    rw [childPC] at claim
    exact claim
  have execute : initial.mem.canExec observation.pc 4 = true := by
    apply executable_bytes
    intro i hi
    have allowed := (grant.2.1 i hi).2
    rw [childMem, spilled, Memory.canExec, writeBytes_allPerm] at allowed
    exact allowed
  refine ⟨⟨execute, Or.inr (Or.inl code)⟩, ?_, by simp [LANCall.event]⟩
  intro a width found
  obtain ⟨inChild, readable⟩ := grant.2.2 a width found
  have inLoan : Span region a width := fun i hi => within _ (inChild i hi)
  have same (i : Nat) (hi : i < width) :
      (spilled initial).cells (a + BitVec.ofNat 64 i) =
        initial.mem.cells (a + BitVec.ofNat 64 i) :=
    spill_same entry separate (inLoan i hi)
  rw [childMem] at readable
  refine ⟨(canRead_same _ _ same).symm.trans readable, ?_⟩
  rcases readLoan a width inLoan with candidate | table
  · exact Or.inr (Or.inl candidate)
  · exact Or.inr (Or.inr (Or.inr (Or.inl table)))

theorem PrefixCall.parent_grant {initial child : State} (entry : Entry initial)
    (childPC : child.pc = prefixTarget initial.pc) (childMem : child.mem = spilled initial)
    {observation : Discv5.Model.PrefixEqual.ARM64.Observation}
    (code : child.mem.canExec observation.1 4 = true ∧
      ∀ i < 4, (Discv5.Requirements.PrefixEqual.ARM64.codeExtent child).Contains
        (observation.1 + BitVec.ofNat 64 i))
    (data : ∀ a, observation.2 = some a →
      ((candidateLoan initial).Contains a ∨ (tableLoan initial).Contains a) ∧
      child.mem.canRead a 1 = true) :
    Granted initial (PrefixCall.event observation) := by
  obtain ⟨execute, inside⟩ := code
  rw [childMem, spilled, Memory.canExec, writeBytes_allPerm] at execute
  have codeScope : Span (prefixCode initial) observation.1 4 := by
    intro i hi
    have claim := inside i hi
    change (Region.mk child.pc 80).Contains _ at claim
    rw [childPC] at claim
    exact claim
  refine ⟨⟨execute, Or.inr (Or.inr codeScope)⟩, ?_, by simp [PrefixCall.event]⟩
  intro a width found
  cases read : observation.2 with
  | none => simp [PrefixCall.event, read] at found
  | some address =>
    have pair : (address, 1) = (a, width) :=
      Option.some.inj (by simpa only [PrefixCall.event, read, Option.map_some] using found)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    obtain ⟨inLoan, readable⟩ := data address read
    have outside : ¬(stack initial).Contains address := by
      rcases inLoan with candidate | table
      · exact entry.separateFrame (candidateLoan initial) (by simp) _ candidate
      · exact entry.separateFrame (tableLoan initial) (by simp) _ table
    have same (i : Nat) (hi : i < 1) :
        (spilled initial).cells (address + BitVec.ofNat 64 i) =
          initial.mem.cells (address + BitVec.ofNat 64 i) := by
      have z : i = 0 := by omega
      have sameByte := stack_prefix_outside entry (bytes := Discv5.Bucket.ARM64.savedBytes initial 6)
        (by rw [Discv5.Bucket.ARM64.saved_length]; decide) outside
      simpa only [z, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using sameByte
    rw [childMem] at readable
    refine ⟨(canRead_same _ _ same).symm.trans readable, ?_⟩
    have one (r : Region) (member : r.Contains address) : Span r address 1 := by
      intro i hi
      have z : i = 0 := by omega
      simpa only [z, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using member
    rcases inLoan with candidate | table
    · exact Or.inr (Or.inl (one _ candidate))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (one _ table))))

theorem LANCall.candidate_grant {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 19 s) (arg : s.readReg64 .x0 = candidateBase initial)
    {observation : IPLAN.ARM64.Observation}
    (grant : IPLAN.ARM64.Granted (enterCall initial s .candidateLAN) observation) :
    Granted initial (LANCall.event observation) := by
  let child := enterCall initial s .candidateLAN
  have ep : IPLAN.ARM64.endpoint child = candidateBase initial :=
    (Discv5.Model.NodeCount.ARM64.write_other s 30 0 _ _ (by decide)).trans arg
  have input : IPLAN.ARM64.input child = candidateLoan initial := by
    unfold IPLAN.ARM64.input candidateLoan
    rw [ep]
  apply LANCall.parent_grant entry (child := child) (region := candidateLoan initial) rfl cursor.mem
    (entry.separateFrame (candidateLoan initial) (by simp)) _ (fun _ _ h => Or.inl h) grant
  intro a inside
  rwa [← input]

theorem LANCall.slot_grant {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 46 s) {index : Nat} (listed : index < slots)
    (arg : s.readReg64 .x0 = slotBase initial index + 0x48)
    {observation : IPLAN.ARM64.Observation}
    (grant : IPLAN.ARM64.Granted (enterCall initial s .slotLAN) observation) :
    Granted initial (LANCall.event observation) := by
  let child := enterCall initial s .slotLAN
  have ep : IPLAN.ARM64.endpoint child = slotBase initial index + 0x48 :=
    (Discv5.Model.NodeCount.ARM64.write_other s 30 0 _ _ (by decide)).trans arg
  have inputBase : (IPLAN.ARM64.input child).base =
      (tableLoan initial).base + BitVec.ofNat 64 (index * stride + 80) := by
    change IPLAN.ARM64.endpoint child + 8#64 = _
    rw [ep, BitVec.add_assoc]
    exact slot_address_add initial index 80
  apply LANCall.parent_grant entry (child := child) (region := tableLoan initial) rfl cursor.mem
    (entry.separateFrame (tableLoan initial) (by simp)) _ (fun _ _ h => Or.inr h) grant
  exact span_subregion (loan_valid entry).2.2.2 inputBase
    (slot_offset_fits listed (off := 80) (width := 24) (by decide))

theorem prefix_loan_scope {initial s : State} (entry : Entry initial) {index : Nat} (listed : index < slots)
    (left : s.readReg64 .x0 = slotBase initial index + 0x58)
    (right : s.readReg64 .x1 = candidateBase initial + 16)
    (bits : (s.readReg64 .x2).toNat = (policy initial).prefix (endpoint initial.mem (candidateBase initial))) :
    ∀ a, Discv5.Requirements.PrefixEqual.ARM64.authorized (enterCall initial s .subnetPrefix) a →
      (candidateLoan initial).Contains a ∨ (tableLoan initial).Contains a := by
  let child := enterCall initial s .subnetPrefix
  have kept (r : BitVec 5) (ne : r ≠ 30#5) :
      child.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    Discv5.Model.NodeCount.ARM64.write_other s 30 r _ _ ne
  have l : (Discv5.Requirements.PrefixEqual.ARM64.leftExtent child).base =
      (tableLoan initial).base + BitVec.ofNat 64 (index * stride + 88) :=
    ((kept 0 (by decide)).trans left).trans
      (slot_address_add initial index 88)
  have r : (Discv5.Requirements.PrefixEqual.ARM64.rightExtent child).base =
      (candidateLoan initial).base + BitVec.ofNat 64 8 := by
    have arg := (kept 1 (by decide)).trans right
    change child.readReg64 (.gpr 1) = _
    rw [arg]
    change candidateBase initial + 16#64 = candidateBase initial + 8#64 + 8#64
    rw [BitVec.add_assoc]
    rfl
  have childBits : Discv5.Requirements.PrefixEqual.ARM64.bits child =
      (policy initial).prefix (endpoint initial.mem (candidateBase initial)) :=
    (congrArg BitVec.toNat (kept 2 (by decide))).trans bits
  have count : Discv5.Requirements.PrefixEqual.ARM64.count child ≤ 16 := by
    unfold Discv5.Requirements.PrefixEqual.ARM64.count
    rw [childBits]
    exact prefixBytes_within _ entry.prefixFits
  intro a permission
  rcases permission with leftIn | rightIn
  · exact Or.inr (span_subregion (loan_valid entry).2.2.2 l
      (slot_offset_fits listed (off := 88) (width := Discv5.Requirements.PrefixEqual.ARM64.count child)
        (by unfold stride; omega)) a leftIn)
  · exact Or.inl (span_subregion (loan_valid entry).2.1 r (by change 8 + Discv5.Requirements.PrefixEqual.ARM64.count child ≤ 24; omega) a rightIn)

theorem LANCall.candidate_trace_granted {initial s : State} {trace : List Access} (entry : Entry initial)
    (cursor : Cursor initial 19 s) (arg : s.readReg64 .x0 = candidateBase initial)
    (safety : LANCall.ChildSafety initial s .candidateLAN trace) : TraceGranted initial trace := by
  obtain ⟨_, rfl, grants, _⟩ := safety
  apply TraceGranted.append (TraceGranted.one (plain_granted entry 19))
  intro event recorded
  obtain ⟨e, seen, rfl⟩ := List.mem_map.mp recorded
  exact LANCall.candidate_grant entry cursor arg (grants e seen)

theorem LANCall.slot_trace_granted {initial s : State} {trace : List Access} (entry : Entry initial)
    (cursor : Cursor initial 46 s) {index : Nat} (listed : index < slots)
    (arg : s.readReg64 .x0 = slotBase initial index + 0x48)
    (safety : LANCall.ChildSafety initial s .slotLAN trace) : TraceGranted initial trace := by
  obtain ⟨_, rfl, grants, _⟩ := safety
  apply TraceGranted.append (TraceGranted.one (plain_granted entry 46))
  intro event recorded
  obtain ⟨e, seen, rfl⟩ := List.mem_map.mp recorded
  exact LANCall.slot_grant entry cursor listed arg (grants e seen)

theorem PrefixCall.trace_granted {initial s : State} {trace : List Access} (entry : Entry initial)
    (cursor : Cursor initial 41 s) {index : Nat} (listed : index < slots)
    (left : s.readReg64 .x0 = slotBase initial index + 0x58)
    (right : s.readReg64 .x1 = candidateBase initial + 16)
    (bits : (s.readReg64 .x2).toNat = (policy initial).prefix (endpoint initial.mem (candidateBase initial)))
    (safety : PrefixCall.ChildSafety initial s trace) : TraceGranted initial trace := by
  obtain ⟨obs, rfl, code, data, _⟩ := safety
  apply TraceGranted.append (TraceGranted.one (plain_granted entry 41))
  intro event recorded
  obtain ⟨e, seen, rfl⟩ := List.mem_map.mp recorded
  apply PrefixCall.parent_grant entry (child := enterCall initial s .subnetPrefix) rfl cursor.mem (code e seen)
  intro a read
  have member : a ∈ obs.filterMap Prod.snd := List.mem_filterMap.mpr ⟨e, seen, read⟩
  obtain ⟨authorized, permit⟩ := data a member
  exact ⟨prefix_loan_scope entry listed left right bits a authorized, permit⟩

end Discv5.IPFits.ARM64
