import Proofs.Discv5ShellCloseARM64WindowsNoRetry
import Proofs.Discv5ShellCloseARM64WindowsStore
import Proofs.Discv5ShellCloseARM64WindowsCall

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Lifecycle)
open Discv5.ShellNow.ARM64.System (sitePC site_succ)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint)

private abbrev CloseContext := Discv5.ShellClose.Windows.Context

theorem socketWriteEncoding (s u : State) (c : CloseContext) (value : Address)
    (encoded : contextEncoded (context s).base u c) :
    contextEncoded (context s).base (storeField u (socketField s) value) {c with slot := value} := by
  refine ⟨read64_write64 _ _ _, ?_⟩
  apply Eq.trans _ encoded.2
  apply read64_write64_disjoint
  intro i fit inside
  obtain ⟨j, bounded, eq⟩ := inside
  have impossible : 16#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    simp only [socketField, BitVec.add_assoc] at eq
    bv_omega
  have ints := congrArg BitVec.toNat impossible
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ints
  omega

theorem lifecycleWriteEncoding (s u : State) (c : CloseContext) (life : Lifecycle)
    (encoded : contextEncoded (context s).base u c) :
    contextEncoded (context s).base (storeField u (lifecycleField s) life.encoding)
      {c with life := life} := by
  refine ⟨?_, read64_write64 _ _ _⟩
  apply Eq.trans _ encoded.1
  apply read64_write64_disjoint
  intro i fit inside
  obtain ⟨j, bounded, eq⟩ := inside
  have impossible : BitVec.ofNat 64 i = 16#64 + BitVec.ofNat 64 j := by
    simp only [lifecycleField, BitVec.add_assoc] at eq
    bv_omega
  have ints := congrArg BitVec.toNat impossible
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ints
  omega

theorem zeroAndReturn {targets : ImportTargets} {c result : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (pc : u.pc = sitePC s.pc 27) (encoded : contextEncoded (context s).base u result) :
    ∃ observations final, CertifiedReplay s targets replies u observations [] final ∧ Returned s final result ∧ observations.length = 6 ∧ observations = publicExit s.pc s.sp := by
  let mid := clearStatus s u
  have ready : Restoring s mid := ⟨rest.writes, rest.saved, rest.sp, rest.running, (rest.preserved.write (by decide) _).setPC _⟩
  exact ⟨_, exit s mid, (zeroStatus entry rest pc).append (restore entry ready rfl), ⟨rfl, rfl,
    rest.running, rfl, encoded, restoreABI ready, ready.writes⟩, rfl, zeroRestorePublic rest pc⟩


abbrev cleanupOutcome := Discv5.ShellClose.Windows.cleanupOutcome

private theorem writeMarker {targets : ImportTargets} {c old : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (address : u.readReg64 (.gpr 19) = (context s).base)
    (encoded : contextEncoded (context s).base u old)
    (branch : (u.pc = sitePC s.pc 22) ∨ (u.pc = sitePC s.pc 25)) :
    ∃ trace v, CertifiedReplay s targets replies u trace [] v ∧ Restoring s v ∧ v.pc = sitePC s.pc 27 ∧
      contextEncoded (context s).base v {old with life := (if u.pc = sitePC s.pc 22 then .socketUnknown else .startupUnknown)} ∧ trace.length ≤ 3 ∧
      trace = if u.pc = sitePC s.pc 22 then publicSocketUnknown s.pc (context s).base
        else publicStartupUnknown s.pc (context s).base := by
  have apart : sitePC s.pc 25 ≠ sitePC s.pc 22 := by
    unfold sitePC
    bv_omega
  rcases branch with pc | pc
  · let mid := (u.writeReg64 (.gpr 9) Lifecycle.socketUnknown.encoding).setPC (sitePC s.pc 23)
    have step : (program s.pc).evalInst instructions[22]! u = mid := by
      change (u.writeReg64 (.gpr 9) Lifecycle.socketUnknown.encoding).setPC (u.pc + 4#64) = _
      rw [pc, site_succ]
    have first := executeMain (replies := replies) entry rest.writes ⟨22, by decide⟩ pc rest.running step
    have midRest : Restoring s mid := ⟨rest.writes, rest.saved, rest.sp, rest.running, (rest.preserved.write (by decide) _).setPC _⟩
    have midAddr : mid.readReg64 (.gpr 19) + 16 = (lifecycleField s).base := by
      change u.readReg64 (.gpr 19) + 16 = _
      exact congrArg (· + 16) address
    let stored := storeField mid (lifecycleField s) Lifecycle.socketUnknown.encoding
    have second : CertifiedReplay s targets replies mid [observe mid instructions[23]!] [] stored :=
      executeStore entry midRest ⟨23, by decide⟩ 9 16 (Or.inr rfl) rfl (by decide +kernel) midAddr
    have storedRest := storeRestoring entry midRest (Or.inr rfl) Lifecycle.socketUnknown.encoding
    let v := stored.setPC (sitePC s.pc 27)
    have pc24 : stored.pc = sitePC s.pc 24 := by
      change sitePC s.pc 23 + 4#64 = _
      exact site_succ s.pc 23
    have step24 : (program s.pc).evalInst instructions[24]! stored = v := by
      change stored.setPC (stored.pc + 12) = _
      rw [pc24]
      simp only [v, sitePC, BitVec.add_assoc]
      rfl
    have third := executeMain (replies := replies) entry storedRest.writes ⟨24, by decide⟩
      pc24 rest.running step24
    have result : contextEncoded (context s).base v {old with life := .socketUnknown} :=
      lifecycleWriteEncoding s mid old .socketUnknown encoded
    refine ⟨_, v, first.append (second.append third), ⟨storedRest.writes, storedRest.saved, storedRest.sp, storedRest.running, storedRest.preserved.setPC _⟩, rfl, by simpa only [pc, if_true] using result, by change 3 ≤ 3; decide, ?_⟩
    rw [if_pos pc]
    unfold publicSocketUnknown atSite
    change ([⟨u.pc, none, none, none⟩, ⟨sitePC s.pc 23, none, some (u.readReg64 (.gpr 19) + 16, 8), none⟩,
      ⟨stored.pc, none, none, none⟩] : List Observation) = _
    rw [pc, pc24, address]
  · let mid := (u.writeReg64 (.gpr 9) Lifecycle.startupUnknown.encoding).setPC (sitePC s.pc 26)
    have step : (program s.pc).evalInst instructions[25]! u = mid := by
      change (u.writeReg64 (.gpr 9) Lifecycle.startupUnknown.encoding).setPC (u.pc + 4#64) = _
      rw [pc, site_succ]
    have first := executeMain (replies := replies) entry rest.writes ⟨25, by decide⟩ pc rest.running step
    have midRest : Restoring s mid := ⟨rest.writes, rest.saved, rest.sp, rest.running, (rest.preserved.write (by decide) _).setPC _⟩
    have midAddr : mid.readReg64 (.gpr 19) + 16 = (lifecycleField s).base := by
      change u.readReg64 (.gpr 19) + 16 = _
      exact congrArg (· + 16) address
    let v := storeField mid (lifecycleField s) Lifecycle.startupUnknown.encoding
    have second : CertifiedReplay s targets replies mid [observe mid instructions[26]!] [] v :=
      executeStore entry midRest ⟨26, by decide⟩ 9 16 (Or.inr rfl) rfl (by decide +kernel) midAddr
    have vRest := storeRestoring entry midRest (Or.inr rfl) Lifecycle.startupUnknown.encoding
    have result : contextEncoded (context s).base v {old with life := .startupUnknown} :=
      lifecycleWriteEncoding s mid old .startupUnknown encoded
    refine ⟨_, v, first.append second, vRest, site_succ s.pc 26,
      by simpa only [pc, if_neg apart] using result, by change 2 ≤ 3; decide, ?_⟩
    rw [if_neg (fun eq => apart (pc.symm.trans eq))]
    unfold publicStartupUnknown atSite
    change ([⟨u.pc, none, none, none⟩, ⟨sitePC s.pc 26, none, some (u.readReg64 (.gpr 19) + 16, 8), none⟩] : List Observation) = _
    rw [pc, address]

theorem publishSocketUnknown {targets : ImportTargets} {c old : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (address : u.readReg64 (.gpr 19) = (context s).base)
    (encoded : contextEncoded (context s).base u old) (pc : u.pc = sitePC s.pc 22) :
    ∃ trace v, CertifiedReplay s targets replies u trace [] v ∧ Restoring s v ∧ v.pc = sitePC s.pc 27 ∧
      contextEncoded (context s).base v {old with life := .socketUnknown} ∧ trace.length ≤ 3 ∧
      trace = publicSocketUnknown s.pc (context s).base := by
  simpa only [pc, if_true] using writeMarker (replies := replies) entry rest address encoded (Or.inl pc)

theorem publishStartupUnknown {targets : ImportTargets} {c old : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (address : u.readReg64 (.gpr 19) = (context s).base)
    (encoded : contextEncoded (context s).base u old) (pc : u.pc = sitePC s.pc 25) :
    ∃ trace v, CertifiedReplay s targets replies u trace [] v ∧ Restoring s v ∧ v.pc = sitePC s.pc 27 ∧
      contextEncoded (context s).base v {old with life := .startupUnknown} ∧ trace.length ≤ 3 ∧
      trace = publicStartupUnknown s.pc (context s).base := by
  have apart : sitePC s.pc 25 ≠ sitePC s.pc 22 := by
    unfold sitePC
    bv_omega
  simpa only [pc, if_neg apart] using writeMarker (replies := replies) entry rest address encoded (Or.inr pc)

theorem publishReleased {targets : ImportTargets} {c old : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u)
    (address : u.readReg64 (.gpr 19) = (context s).base)
    (encoded : contextEncoded (context s).base u old) (pc : u.pc = sitePC s.pc 20) :
    ∃ trace v, CertifiedReplay s targets replies u trace [] v ∧ Restoring s v ∧ v.pc = sitePC s.pc 27 ∧
      contextEncoded (context s).base v {old with life := .released} ∧ trace.length ≤ 3 ∧
      trace = publicRelease s.pc (context s).base := by
  let stored := storeField u (lifecycleField s) 0
  have addr : u.readReg64 (.gpr 19) + 16 = (lifecycleField s).base := congrArg (· + 16) address
  have first : CertifiedReplay s targets replies u [observe u instructions[20]!] [] stored := by
    apply executeMain entry rest.writes ⟨20, by decide⟩ pc rest.running
    have canWrite : u.mem.canWrite (u.readReg64 (.gpr 19) + 16) 8 = true :=
      addr ▸ fieldWritable entry rest.writes (Or.inr rfl)
    change (if !u.mem.canWrite (u.readReg64 (.gpr 19) + 16) 8 then _
      else (u.setMem (u.mem.write64 (u.readReg64 (.gpr 19) + 16) 0)).advancePC) = _
    rw [canWrite]
    change (u.setMem (u.mem.write64 (u.readReg64 (.gpr 19) + 16) 0)).advancePC = _
    rw [addr]
    rfl
  have storedRest := storeRestoring entry rest (Or.inr rfl) (0 : Address)
  let v := stored.setPC (sitePC s.pc 27)
  have pc21 : stored.pc = sitePC s.pc 21 := by
    change u.pc + 4#64 = _
    rw [pc, site_succ]
  have step : (program s.pc).evalInst instructions[21]! stored = v := by
    change stored.setPC (stored.pc + 24) = _
    rw [pc21]
    simp only [v, sitePC, BitVec.add_assoc]
    rfl
  have second := executeMain (replies := replies) entry storedRest.writes ⟨21, by decide⟩ pc21 rest.running step
  refine ⟨_, v, first.append second, ⟨storedRest.writes, storedRest.saved, storedRest.sp, storedRest.running, storedRest.preserved.setPC _⟩, rfl, lifecycleWriteEncoding s u old .released encoded, by change 2 ≤ 3; decide, ?_⟩
  unfold publicRelease atSite
  change ([⟨u.pc, none, some (u.readReg64 (.gpr 19) + 16, 8), none⟩,
    ⟨stored.pc, none, none, none⟩] : List Observation) = _
  rw [pc, address, pc21]

end Discv5.ShellClose.ARM64.Windows
