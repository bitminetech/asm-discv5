import Proofs.Discv5NodeAddRISCV64ComparePeer
import Proofs.Discv5NodeAddRISCV64EqualPrepare

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem compareSite_extent {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) : site.offset < 36 := by
  have image : Discv5.Model.ByteEqual.RISCV64.sites.all (fun x => decide (x.offset < 36)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp image site member)

private theorem equal_callee_nat {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (childPC base .equal).toNat = base.toNat - 7616 := by
  have low := entry.codeBelow
  exact BitVec.toNat_sub_of_le (show 7616 ≤ base.toNat by omega)

private theorem equal_return_nat {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (resumePC base 60).toNat = base.toNat + 64 := by
  have valid := entry.textValid (callerCode base) (by simp [codeRegions])
  change base.toNat + 356 ≤ 2^64 at valid
  unfold resumePC
  rw [BitVec.toNat_add]
  change (base.toNat + 64) % 2^64 = base.toNat + 64
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem equal_input_loan {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (leftEq : Discv5.Model.ByteEqual.RISCV64.left t = stateBase p s + 72#64)
    (rightEq : Discv5.Model.ByteEqual.RISCV64.right t = enrBase s)
    (countEq : Discv5.Model.ByteEqual.RISCV64.remaining t = 32#64) :
    ∀ a, Discv5.Requirements.ByteEqual.RISCV64.DataAuthorized t a → Readable p s a := by
  have state := entry.stateExtent
  have stateId : (stateBase p s + 72#64).toNat = (stateBase p s).toNat + 72 := by
    rw [BitVec.toNat_add]
    change ((stateBase p s).toNat + 72) % 2^64 = (stateBase p s).toNat + 72
    rw [Nat.mod_eq_of_lt (by omega)]
  have leftRegion : Discv5.Requirements.ByteEqual.RISCV64.leftExtent t = ⟨stateBase p s + 72#64, 32⟩ := by
    simp only [Discv5.Requirements.ByteEqual.RISCV64.leftExtent, Discv5.Requirements.ByteEqual.RISCV64.count, leftEq,countEq]
    rfl
  have rightRegion : Discv5.Requirements.ByteEqual.RISCV64.rightExtent t = ⟨enrBase s, 32⟩ := by
    simp only [Discv5.Requirements.ByteEqual.RISCV64.rightExtent, Discv5.Requirements.ByteEqual.RISCV64.count, rightEq,countEq]
    rfl
  intro a inRegion
  rcases inRegion with own | own
  · have low := own.1
    have high := own.2
    rw [leftRegion] at low high
    change (stateBase p s + 72#64).toNat ≤ a.toNat at low
    change a.toNat < (stateBase p s + 72#64).toNat + 32 at high
    rw [stateId] at low high
    refine ⟨stateHeader p s, by simp [readRegions], ?_⟩
    change (stateBase p s).toNat ≤ a.toNat ∧ a.toNat < (stateBase p s).toNat + 2096
    omega
  · rw [rightRegion] at own
    exact ⟨enrInput s, by simp [readRegions], ⟨own.1, Nat.lt_of_lt_of_le own.2 (by simp [enrInput])⟩⟩

private theorem equal_entry {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (frame : Frame p s t) (pc : t.regs.get? .PC = some (childPC base .equal))
    (link : t.regs.get? .x1 = some (resumePC base 60))
    (left : t.regs.get? .x10 = some (stateBase p s + 72#64))
    (right : t.regs.get? .x11 = some (enrBase s))
    (count : t.regs.get? .x12 = some 32#64)
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    Discv5.Requirements.ByteEqual.RISCV64.Entry (view p t) t := by
  have pcEq : Discv5.Model.ByteEqual.RISCV64.pc t = childPC base .equal := by
    simp [Discv5.Model.ByteEqual.RISCV64.pc, pc]
  have linkEq : Discv5.Model.ByteEqual.RISCV64.link t = resumePC base 60 := by
    simp [Discv5.Model.ByteEqual.RISCV64.link, link]
  have leftEq : Discv5.Model.ByteEqual.RISCV64.left t = stateBase p s + 72#64 := by
    simp [Discv5.Model.ByteEqual.RISCV64.left, left]
  have rightEq : Discv5.Model.ByteEqual.RISCV64.right t = enrBase s := by
    simp [Discv5.Model.ByteEqual.RISCV64.right, right]
  have countEq : Discv5.Model.ByteEqual.RISCV64.remaining t = 32#64 := by
    simp [Discv5.Model.ByteEqual.RISCV64.remaining, count]
  have state := entry.stateExtent
  have stateId : (stateBase p s + 72#64).toNat = (stateBase p s).toNat + 72 := by
    rw [BitVec.toNat_add]
    change ((stateBase p s).toNat + 72) % 2^64 = (stateBase p s).toNat + 72
    rw [Nat.mod_eq_of_lt (by omega)]
  have leftRegion : Discv5.Requirements.ByteEqual.RISCV64.leftExtent t = ⟨stateBase p s + 72#64, 32⟩ := by
    simp only [Discv5.Requirements.ByteEqual.RISCV64.leftExtent, Discv5.Requirements.ByteEqual.RISCV64.count, leftEq,countEq]
    rfl
  have rightRegion : Discv5.Requirements.ByteEqual.RISCV64.rightExtent t = ⟨enrBase s, 32⟩ := by
    simp only [Discv5.Requirements.ByteEqual.RISCV64.rightExtent, Discv5.Requirements.ByteEqual.RISCV64.count, rightEq,countEq]
    rfl
  refine {
    environment := ?_
    codeAlign := ?_
    atPC := pcEq ▸ pc
    leftRegister := leftEq ▸ left
    rightRegister := rightEq ▸ right
    countRegister := countEq ▸ count
    returnRegister := linkEq ▸ link
    leftValid := ?_
    rightValid := ?_
    stackAlign := ?_
    returnAligned := ?_
    returnExecutable := ?_
    returnOutside := ?_
  }
  · rw [pcEq]
    apply equal_child_environment entry frame
    exact equal_input_loan entry leftEq rightEq countEq
  · rw [pcEq, equal_callee_nat entry]
    have low := entry.codeBelow
    have alignment := entry.alignment
    change (base.toNat - 7616) % 4 = 0
    omega
  · rw [leftRegion]
    change (stateBase p s + 72#64).toNat + 32 ≤ 2^64
    rw [stateId]
    omega
  · rw [rightRegion]
    have valid := entry.readValid (enrInput s) (by simp [readRegions])
    change (enrBase s).toNat + 128 ≤ 2^64 at valid
    change (enrBase s).toNat + 32 ≤ 2^64
    omega
  · refine ⟨_, sp, ?_⟩
    rw [local_stack_nat entry]
    have aligned := entry.stackAligned
    have low := entry.stackBelow
    omega
  · rw [linkEq]
    apply halfword_aligned_of_toNat
    rw [equal_return_nat entry]
    have alignment := entry.alignment
    omega
  · rw [linkEq]
    have fits : (callerCode base).Contains (resumePC base 60) :=
      offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions])) (show 64 < 356 by decide)
    exact (entry.platform.execGrant _ ⟨callerCode base, by simp [codeRegions], fits⟩).1
  · intro site member same
    rw [pcEq, linkEq] at same
    have fit := compareSite_extent member
    have callee := equal_callee_nat entry
    have ret := equal_return_nat entry
    have sumSmall : (childPC base .equal).toNat + site.offset < 2^64 := by
      have bound := base.isLt
      omega
    have siteSmall : site.offset < 2^64 := by omega
    have sameNat := congrArg BitVec.toNat same
    rw [ret, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt siteSmall, Nat.mod_eq_of_lt sumSmall, callee] at sameNat
    omega

private theorem compare_replay {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.Model.ByteEqual.RISCV64.Observation}
    (replay : Discv5.Model.ByteEqual.RISCV64.Replay (childPC base .equal) t trace u) :
    Replay base (continuation s) t (trace.map (fun e => findAccess (Discv5.NodeFind.RISCV64.childAccess e))) u := by
  induction replay with
  | done => exact .done _
  | @next before after final tail site listed pc fetched decoded retired _ rest =>
    have text : Text base (childPC base .equal + BitVec.ofNat 64 site.offset) := by
      refine ⟨childCode base .equal, by simp [codeRegions], ?_⟩
      exact offset_in_region (entry.textValid (childCode base .equal) (by simp [codeRegions]))
        (compareSite_extent listed)
    have running : before.regs.get? .PC ≠ some (continuation s) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    exact .next running (.sameId (.next site listed pc fetched decoded retired (.done _))) rest

private theorem compare_framed_safe {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.Model.ByteEqual.RISCV64.Observation}
    (run : Discv5.Model.ByteEqual.RISCV64.FramedReplay (childPC base .equal) t trace u)
    (frame : Frame p s t) (sp : t.regs.get? .x2 = some (localStack s).base)
    (grants : ∀ e ∈ trace, EventGranted p s base (findAccess (Discv5.NodeFind.RISCV64.childAccess e))) :
    SafeReplay p s base t (trace.map (fun e => findAccess (Discv5.NodeFind.RISCV64.childAccess e))) u := by
  induction run with
  | done => exact .done ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩
  | next actual preserves _ rest ih =>
    have after := equal_frame frame preserves
    have stack := (preserves.registers .x2 rfl).trans sp
    have one := SafeReplay.singleton
      ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩
      ⟨stack_at_depth entry (n := 144) (by decide) stack,after⟩
      (grants _ (List.mem_cons_self ..)) (compare_replay entry actual)
    exact one.append (ih after stack (fun e listed => grants e (List.mem_cons_of_mem _ listed)))

open Discv5.Model.ByteEqual.RISCV64 in
private theorem compare_completed_safe {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (child : Discv5.Requirements.ByteEqual.RISCV64.Entry (view p t) t)
    (pcEq : Discv5.Model.ByteEqual.RISCV64.pc t = childPC base .equal)
    (inputs : ∀ a, Discv5.Requirements.ByteEqual.RISCV64.DataAuthorized t a → Readable p s a)
    {trace : List Discv5.Model.ByteEqual.RISCV64.Observation}
    (completed : Discv5.Requirements.ByteEqual.RISCV64.Completed t u trace) :
    SafeReplay p s base t (trace.map (fun e => findAccess (Discv5.NodeFind.RISCV64.childAccess e))) u ∧ PeerReplay p s base t (trace.map (fun e => findAccess (Discv5.NodeFind.RISCV64.childAccess e))) u := by
  have input : readableTail (left t) (right t) (Discv5.Requirements.ByteEqual.RISCV64.count t)
      (Discv5.Requirements.ByteEqual.RISCV64.leftExtent t)
      (Discv5.Requirements.ByteEqual.RISCV64.rightExtent t) := by
    intro i inside
    exact ⟨.inl (region_contains_offset _ child.leftValid i inside),
      .inr (region_contains_offset _ child.rightValid i inside)⟩
  obtain ⟨actual, checked, _, done, _⟩ := replay_call child.environment child.atPC
    (left t) (right t) (remaining t) (link t) child.leftRegister child.rightRegister child.countRegister
    child.returnRegister child.returnAligned input
  obtain ⟨sameTrace, sameFinish⟩ :=
    (checked.match_prefix child.returnOutside done completed.1).2.2 completed.2
  subst u
  rw [sameTrace, pcEq] at checked
  have access := (RISCV64.discv5_equal.equal.memorySafety (view p t) t child).2 _ _ completed
  have grants (e) (listed : e ∈ trace) : EventGranted p s base
      (findAccess (Discv5.NodeFind.RISCV64.childAccess e)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a w contains i inside
      have span := (access.2.2 e listed (a,w) contains).1
      have own := span i inside
      unfold Discv5.Requirements.ByteEqual.RISCV64.codeExtent at own
      rw [pcEq] at own
      have text : Text base (a + BitVec.ofNat 64 i) := ⟨childCode base .equal, by simp [codeRegions],own⟩
      exact ⟨text, (entry.platform.execGrant _ text).1⟩
    · intro a w occurrence i inside
      change e.data.map (fun addr => (addr,1)) = some (a,w) at occurrence
      obtain ⟨address, value, same⟩ := Option.map_eq_some_iff.mp occurrence
      cases same
      have zero : i = 0 := by omega
      subst i
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      have allowed := (access.2.1 a (List.mem_filterMap.mpr ⟨e,listed,value⟩)).1
      have read := inputs a allowed
      exact ⟨read, (entry.platform.readGrant _ read).1⟩
    · intro _ _ bad
      cases bad
  exact ⟨compare_framed_safe entry checked frame sp grants,
    compare_peer_replay entry frame checked.raw grants⟩

def identityAccess (e : Discv5.Model.ByteEqual.RISCV64.Observation) : Discv5.Bucket.RISCV64.Access :=
  findAccess (Discv5.NodeFind.RISCV64.childAccess e)

theorem equal_run {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (frame : Frame p s t) (pc : t.regs.get? .PC = some (base + 46#64))
    (scratchReg : t.regs.get? .x26 = some (scratchBase s)) (enrReg : t.regs.get? .x9 = some (enrBase s))
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    ∃ (out : Machine) (trace : List Discv5.Bucket.RISCV64.Access),
      Replay base (continuation s) t trace out ∧ trace.length ≤ 297 ∧ Frame p s out ∧
      out.regs.get? .PC = some (resumePC base 60) ∧
      Discv5.Model.ByteEqual.RISCV64.Preserves (equalEntered p s t base) out ∧
      out.regs.get? .x10 = some (Discv5.Requirements.ByteEqual.RISCV64.referenceResult (view p (equalEntered p s t base))
        (equalEntered p s t base)) ∧
      (SafeReplay p s base t trace out ∧ PeerReplay p s base t trace out) ∧
      ∃ childTrace, Discv5.Requirements.ByteEqual.RISCV64.Entry (view p (equalEntered p s t base)) (equalEntered p s t base) ∧
        Discv5.Requirements.ByteEqual.RISCV64.Completed (equalEntered p s t base) out childTrace ∧
        trace = identityPrepareTrace s base ++ childTrace.map identityAccess := by
  let u := equalEntered p s t base
  obtain ⟨⟨_, prelude,prepLength,prepTrace⟩, ready, loc, link⟩ := equal_prepared entry frame pc scratchReg enrReg sp
  obtain ⟨stack, lhs, rhs, count⟩ := equal_registers (p := p) (base := base) sp
  have leaf := equal_entry entry ready loc link lhs rhs count stack
  have theProof := RISCV64.discv5_equal.equal
  obtain ⟨⟨out, trace, completed, childLength⟩, _⟩ := theProof.termination (view p u) u leaf
  have result := theProof.reference (view p u) u out trace leaf completed
  obtain ⟨ret, preserves⟩ := theProof.abi (view p u) u out trace leaf completed
  have atPC : Discv5.Model.ByteEqual.RISCV64.pc u = childPC base .equal := by
    change ((equalEntered p s t base).regs.get? .PC).getD 0 = _
    rw [loc]; rfl
  have atLink : Discv5.Model.ByteEqual.RISCV64.link u = resumePC base 60 := by
    change ((equalEntered p s t base).regs.get? .x1).getD 0 = _
    rw [link]; rfl
  rw [atLink] at ret
  have maxLength : trace.length = 292 := by
    unfold Discv5.Requirements.ByteEqual.RISCV64.retirementBudget at childLength
    have fixed : Discv5.Requirements.ByteEqual.RISCV64.count u = 32 := by
      change (((equalEntered p s t base).regs.get? .x12).getD 0).toNat = 32
      rw [count]; rfl
    rw [fixed] at childLength
    exact childLength
  have readable := equal_input_loan entry
    (show Discv5.Model.ByteEqual.RISCV64.left u = stateBase p s + 72#64 from by
      change ((equalEntered p s t base).regs.get? .x10).getD 0 = _
      rw [lhs]; rfl)
    (show Discv5.Model.ByteEqual.RISCV64.right u = enrBase s from by
      change ((equalEntered p s t base).regs.get? .x11).getD 0 = _
      rw [rhs]; rfl)
    (show Discv5.Model.ByteEqual.RISCV64.remaining u = 32#64 from by
      change ((equalEntered p s t base).regs.get? .x12).getD 0 = _
      rw [count]; rfl)
  have compared := compare_completed_safe entry ready stack leaf atPC readable completed
  have safe := prelude.1.append compared.1
  refine ⟨out, _, safe.replay, ?_, equal_frame ready preserves, ret, preserves, result, ⟨safe, prelude.2.append compared.2⟩, trace, leaf, completed, by rw [prepTrace]; rfl⟩
  rw [List.length_append,prepLength,List.length_map,maxLength]
  decide

end Discv5.NodeAdd.RISCV64
