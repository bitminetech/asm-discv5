import Proofs.Discv5LookupDistancesRISCV64ScalarEffects
import Proofs.Discv5LookupDistancesRISCV64ScalarSites

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement advance put_replace)

def scalarPC (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 i

def scalarEvent (base : Address) (i : Fin 55) : Access :=
  observe (scalarPC base (siteAt i).offset) (siteAt i) 0

structure ScalarCursor (p : Placement) (initial s : Machine) (base : Address) (small : ScalarState) : Prop where
  pc : s.regs.get? .PC = some (scalarPC base small.pc)
  loan : Frame p initial s
  stack : s.regs.get? .x2 = some (stack initial).base
  memory : s.mem = (Discv5.Bucket.RISCV64.spillMemory p initial 13).mem
  reads : ∀ r v, small.get r = some v → r.machineRead s = some v

private theorem scalar_aligned {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (pc : Nat) (fits : pc < 140) (even : pc % 2 = 0) :
    Sail.BitVec.access (scalarPC base pc) 0 = 0#1 := by
  have extent := entry.callerValid
  have aligned := entry.alignment
  change base.toNat + 140 ≤ 2^64 at extent
  apply halfword_aligned_of_toNat
  simp only [scalarPC, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show pc < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + pc < 2^64 by omega)]
  omega

private theorem scalar_fall {pc next : Nat} {index : Fin 55}
    (atPc : (siteAt index).offset = pc)
    (fall : pc + (siteAt index).encoding.width = next) (base : Address) :
    scalarPC base (siteAt index).offset + BitVec.ofNat 64 (siteAt index).encoding.width =
      scalarPC base next := by
  rw [scalarPC, scalarPC, BitVec.add_assoc, ← BitVec.ofNat_add, atPc, fall]

private theorem writes_step {p : Placement} {initial s : Machine} {base : Address}
    {small : ScalarState} (entry : Entry p initial base) (cursor : ScalarCursor p initial s base small)
    (index : Fin 55) (next : Nat) (dst : ScalarReg) (word : Address)
    (different : dst ≠ .zero)
    (atPc : (siteAt index).offset = small.pc)
    (fall : small.pc + (siteAt index).encoding.width = next)
    (withoutData : effectiveAddress s (siteAt index) = 0)
    (effect : (executeScalar (siteAt index).scalar).run (put s .nextPC (scalarPC base next)) =
      .ok (.Retire_Success ()) (dst.machineWrite (put s .nextPC (scalarPC base next)) word)) :
    ∃ t, BodyReplay base (link initial) s [scalarEvent base index] t ∧
      ScalarCursor p initial t base (small.write next dst word) := by
  let staged := put s .nextPC (scalarPC base next)
  let updated := dst.machineWrite staged word
  let t := put updated .PC (scalarPC base next)
  have pc : s.regs.get? .PC = some (scalarPC base (siteAt index).offset) := by rw [atPc]; exact cursor.pc
  have nextPC : updated.regs.get? .nextPC = some (scalarPC base next) :=
    (dst.write_nextPC staged word).trans (read_put _ _ _)
  have native := retire_at entry cursor.loan (site_mem index) pc
    (by rw [show base + BitVec.ofNat 64 (siteAt index).offset = scalarPC base (siteAt index).offset from rfl,
      scalar_fall atPc fall base]; exact effect) nextPC
  refine ⟨t, ?_, ⟨read_put _ _ _, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [observed, scalarEvent, withoutData] using native
  · exact ((cursor.loan.put .nextPC _ rfl).write_scalar dst word).put .PC _ rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans
      ((dst.write_SP staged word).trans ((read_put_other _ _ _ _ (by decide)).trans cursor.stack))
  · exact (dst.write_memory staged word).trans cursor.memory
  · intro r v h
    change (if r = dst then some word else small.get r) = some v at h
    rw [show r.machineRead t = r.machineRead updated from r.read_PC updated _]
    by_cases same : r = dst
    · subst r
      rw [if_pos rfl] at h
      cases Option.some.inj h
      exact dst.read_same different staged word
    · rw [if_neg same] at h
      rw [ScalarReg.read_other same staged word, ScalarReg.read_nextPC]
      exact cursor.reads r v h

private theorem control_step {p : Placement} {initial s : Machine} {base : Address}
    {small : ScalarState} (entry : Entry p initial base) (cursor : ScalarCursor p initial s base small)
    (index : Fin 55) (next target : Nat)
    (atPc : (siteAt index).offset = small.pc)
    (fall : small.pc + (siteAt index).encoding.width = next)
    (withoutData : effectiveAddress s (siteAt index) = 0)
    (effect : (executeScalar (siteAt index).scalar).run (put s .nextPC (scalarPC base next)) =
      .ok (.Retire_Success ()) (put s .nextPC (scalarPC base target))) :
    ∃ t, BodyReplay base (link initial) s [scalarEvent base index] t ∧
      ScalarCursor p initial t base (small.advance target) := by
  let t := advance s (scalarPC base target)
  have pc : s.regs.get? .PC = some (scalarPC base (siteAt index).offset) := by rw [atPc]; exact cursor.pc
  have retired := retire_at entry cursor.loan (site_mem index) pc
    (by rw [show base + BitVec.ofNat 64 (siteAt index).offset = scalarPC base (siteAt index).offset from rfl,
      scalar_fall atPc fall base]; exact effect) (read_put _ _ _)
  refine ⟨t, ?_, ⟨read_put _ _ _, advance_frame cursor.loan _, ?_, cursor.memory, ?_⟩⟩
  · simpa only [observed, scalarEvent, withoutData] using retired
  · exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans cursor.stack)
  · intro r v known
    change r.machineRead (put (put s .nextPC (scalarPC base target)) .PC (scalarPC base target)) = some v
    rw [ScalarReg.read_PC, ScalarReg.read_nextPC]
    exact cursor.reads r v known

private theorem executed_step {p : Placement} {initial s : Machine} {base : Address}
    {small following : ScalarState} (entry : Entry p initial base) (cursor : ScalarCursor p initial s base small)
    {index : Fin 55} {next : Nat} {inst : ScalarInstruction}
    (found : scalarAt small.pc = some (index, next, inst))
    (math : inst.apply small next = some following) :
    ∃ t, BodyReplay base (link initial) s [scalarEvent base index] t ∧
      ScalarCursor p initial t base following := by
  obtain ⟨atPc, fall, decoded, sane⟩ := selected_site found
  let u := put s .nextPC (scalarPC base next)
  have known (r : ScalarReg) (v : Address) (h : small.get r = some v) : r.machineRead u = some v :=
    (r.read_nextPC s _).trans (cursor.reads r v h)
  have pc : u.regs.get? .PC = some (scalarPC base small.pc) :=
    (read_put_other _ _ _ _ (by decide)).trans cursor.pc
  have comp := (entry.platform.profile u (cursor.loan.put .nextPC _ rfl).stable).1
  cases inst with
  | addImmediate dst src imm =>
    cases hv : small.get src with
    | none => simp [ScalarInstruction.apply, hv] at math
    | some v =>
      have eq : small.write next dst (v + imm.signExtend 64) = following := by
        simpa only [ScalarInstruction.apply, hv, Option.map_some, Option.some.injEq] using math
      subst following
      apply writes_step entry cursor index next dst _ sane atPc fall
      · simp only [effectiveAddress, decoded, ScalarInstruction.decodedAt]
      · rw [decoded]
        exact native_addImmediate u dst src imm v (known src v hv)
  | move dst src =>
    cases hv : small.get src with
    | none => simp [ScalarInstruction.apply, hv] at math
    | some v =>
      have eq : small.write next dst v = following := by
        simpa only [ScalarInstruction.apply, hv, Option.map_some, Option.some.injEq] using math
      subst following
      apply writes_step entry cursor index next dst _ sane atPc fall
      · simp only [effectiveAddress, decoded, ScalarInstruction.decodedAt]
      · rw [decoded]
        exact native_move u dst src v (known src v hv)
  | binary dst lhs rhs operation =>
    cases hx : small.get lhs with
    | none => simp [ScalarInstruction.apply, hx] at math
    | some x =>
      cases hy : small.get rhs with
      | none => simp [ScalarInstruction.apply, hx, hy] at math
      | some y =>
        cases hv : binaryValue operation x y with
        | none => simp [ScalarInstruction.apply, hx, hy, hv] at math
        | some v =>
          have eq : small.write next dst v = following := by
            simpa [ScalarInstruction.apply, hx, hy, hv] using math
          subst following
          apply writes_step entry cursor index next dst _ sane atPc fall
          · simp only [effectiveAddress, decoded, ScalarInstruction.decodedAt]
          · rw [decoded]
            exact native_binary u dst lhs rhs operation x y v (known lhs x hx) (known rhs y hy) hv
  | shiftImmediate dst src amount =>
    cases hv : small.get src with
    | none => simp [ScalarInstruction.apply, hv] at math
    | some v =>
      have eq : small.write next dst (immediateShift v amount) = following := by
        simpa only [ScalarInstruction.apply, hv, Option.map_some, Option.some.injEq] using math
      subst following
      apply writes_step entry cursor index next dst _ sane atPc fall
      · simp only [effectiveAddress, decoded, ScalarInstruction.decodedAt]
      · rw [decoded]
        exact native_shift u dst src amount v (known src v hv)
  | branch lhs rhs condition target =>
    cases hx : small.get lhs with
    | none => simp [ScalarInstruction.apply, hx] at math
    | some x =>
      cases hy : small.get rhs with
      | none => simp [ScalarInstruction.apply, hx, hy] at math
      | some y =>
        cases hb : branchTaken condition x y with
        | none => simp [ScalarInstruction.apply, hx, hy, hb] at math
        | some take =>
          have eq : small.advance (if take then target else next) = following := by
            simpa [ScalarInstruction.apply, hx, hy, hb] using math
          subst following
          obtain ⟨fits, even, destination⟩ := sane
          have address : scalarPC base small.pc + (branchOperand small.pc target).signExtend 64 =
              scalarPC base target := by
            simp only [scalarPC, BitVec.add_assoc, destination]
          have align := scalar_aligned entry target fits even
          rw [← address] at align
          have effect := native_branch u lhs rhs condition (branchOperand small.pc target) _ x y take pc
            (known lhs x hx) (known rhs y hy) hb align comp
          rw [address] at effect
          apply control_step entry cursor index next _ atPc fall
          · simp only [effectiveAddress, decoded, ScalarInstruction.decodedAt]
          · rw [decoded]
            cases take
            · simpa only [Bool.false_eq_true, if_false, u] using effect
            · simpa only [if_true, u, put_replace] using effect
  | jump target =>
    have eq : small.advance target = following := Option.some.inj math
    subst following
    obtain ⟨fits, even, destination⟩ := sane
    have address : scalarPC base small.pc + (jumpOperand small.pc target).signExtend 64 =
        scalarPC base target := by
      simp only [scalarPC, BitVec.add_assoc, destination]
    have align := scalar_aligned entry target fits even
    rw [← address] at align
    have effect := native_jump u (jumpOperand small.pc target) _ _ pc (read_put _ _ _) align comp
    rw [address] at effect
    apply control_step entry cursor index next target atPc fall
    · simp only [effectiveAddress, decoded, ScalarInstruction.decodedAt]
    · rw [decoded]
      simpa only [u, put_replace] using effect

theorem scalar_replay {p : Placement} {initial s : Machine} {base : Address} {small final : ScalarState}
    {path : List (Fin 55)} {fuel : Nat} (entry : Entry p initial base)
    (cursor : ScalarCursor p initial s base small) (run : scalarRun fuel small = some (final, path)) :
    ∃ t, BodyReplay base (link initial) s (path.map (scalarEvent base)) t ∧
      ScalarCursor p initial t base final ∧ final.pc = 108 ∧ path.length ≤ fuel := by
  induction fuel generalizing s small path with
  | zero => simp [scalarRun] at run
  | succ fuel shorter =>
    simp only [scalarRun] at run
    by_cases complete : small.pc = 108
    · rw [if_pos complete] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
      exact ⟨s, .done _, cursor, complete, Nat.zero_le _⟩
    · rw [if_neg complete] at run
      cases chosen : scalarAt small.pc with
      | none => simp [chosen] at run
      | some inst =>
        obtain ⟨index, next, operation⟩ := inst
        cases step : operation.apply small next with
        | none => simp [chosen, step] at run
        | some nextSmall =>
          cases remaining : scalarRun fuel nextSmall with
          | none => simp [chosen, step, remaining] at run
          | some result =>
            obtain ⟨endSmall, tail⟩ := result
            simp [chosen, step, remaining] at run
            obtain ⟨rfl, rfl⟩ := run
            obtain ⟨mid, native, nextCursor⟩ := executed_step entry cursor chosen step
            obtain ⟨t, rest, endCursor, stop, length⟩ := shorter nextCursor remaining
            exact ⟨t, native.append rest, endCursor, stop, Nat.succ_le_succ length⟩

end Discv5.LookupDistances.RISCV64
