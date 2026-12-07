import Requirements.Discv5CopyRISCV64
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.Copy.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.StoreBE.RISCV64 (patchRAM)

private theorem region_offset {r : Region} (fit : r.Valid) {i : Nat} (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have fits : r.base.toNat + r.size ≤ 2 ^ 64 := fit
  have sum : r.base.toNat + i < 2 ^ 64 := by omega
  have index : i < 2 ^ 64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt index, Nat.mod_eq_of_lt sum]
  exact ⟨by omega, by omega⟩

private theorem entry_run {layout : Placement} {base : Address} {s : Machine} (entry : Entry layout base s) :
    let done := loopPlan layout base (link s) (output s).size s (pointer s) (sourcePointer s)
    StatePath base s (publicTrace base (output s).size (pointer s) (sourcePointer s)) done.1 done.2 ∧
      Kept s done.2 ∧ done.2.regs.get? .PC = some (link s) ∧
      done.2.mem = (outputMemory layout s (pointer s) (disclosed layout s)).mem ∧
      done.2.regs.get? .x10 = some (pointer s + count s) ∧ RAMFrame layout.ordinary s done.2 := by
  have countReg : s.regs.get? .x12 = some (BitVec.ofNat 64 (output s).size) := by
    simpa [output] using entry.lengthRegister
  have run := loop_fetched entry.ram (Kept.refl s) (RAMFrame.refl _ _) entry.loaded entry.codeAligned entry.imageFit
    entry.atEntry entry.outputRegister entry.sourceRegister entry.linkRegister entry.linkAligned
    (output s).size (count s).isLt countReg (fun _ => region_offset entry.outputFit)
    (fun _ => region_offset entry.inputFit)
  simpa only [output, BitVec.ofNat_toNat] using run

private theorem first_return {layout : Placement} {base : Address} {s : Machine} (entry : Entry layout base s) :
    ∀ e ∈ publicTrace base (output s).size (pointer s) (sourcePointer s), e.pc ≠ link s := by
  intro event seen eq
  obtain ⟨index, bound, located⟩ := trace_pcs seen
  apply entry.returnOutside
  rw [← eq, located]
  exact region_offset entry.imageFit bound

private theorem canonical {layout : Placement} {base : Address} {s : Machine} (entry : Entry layout base s) :
    ∃ t, Call base s t (publicTrace base (output s).size (pointer s) (sourcePointer s)) ∧ Kept s t ∧
      t.mem = (outputMemory layout s (pointer s) (disclosed layout s)).mem ∧
      t.regs.get? .x10 = some (pointer s + count s) ∧ RAMFrame layout.ordinary s t := by
  obtain ⟨path, kept, returned, mem, dst, metadata⟩ := entry_run entry
  exact ⟨_, ⟨path.forget, returned, first_return entry⟩, kept, mem, dst, metadata⟩

private theorem actual {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout base s) (call : Call base s t trace) :
    trace = publicTrace base (output s).size (pointer s) (sourcePointer s) ∧ Kept s t ∧
      t.mem = (outputMemory layout s (pointer s) (disclosed layout s)).mem ∧
      t.regs.get? .x10 = some (pointer s + count s) ∧ RAMFrame layout.ordinary s t := by
  obtain ⟨expected, witnessed, kept, memory, dst, metadata⟩ := canonical entry
  obtain ⟨state, events⟩ := retires_first_unique call.retires witnessed.retires
    call.returns witnessed.returns call.first witnessed.first
  exact ⟨events, state.symm ▸ kept, state.symm ▸ memory, state.symm ▸ dst, state.symm ▸ metadata⟩

private theorem phys_distinct {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout base s) (i j : Nat) (inI : i < (output s).size)
    (inJ : j < (output s).size) (diff : i ≠ j) :
    layout.physical (pointer s + BitVec.ofNat 64 i) ≠ layout.physical (pointer s + BitVec.ofNat 64 j) := by
  intro aliases
  have left : (output s).Contains (pointer s + BitVec.ofNat 64 i) := region_offset entry.outputFit inI
  have right : (output s).Contains (pointer s + BitVec.ofNat 64 j) := region_offset entry.outputFit inJ
  have same := entry.ram.distinct _ _ left right aliases
  have offset := congrArg BitVec.toNat ((BitVec.add_right_inj (pointer s)).mp same)
  have len : (output s).size < 2 ^ 64 := (count s).isLt
  have smallI : i < 2 ^ 64 := by omega
  have smallJ : j < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallI, Nat.mod_eq_of_lt smallJ] at offset
  exact diff offset

private theorem inputBytes_get (layout : Placement) (s : Machine) (n : Nat) (p : Address)
    (i : Nat) (bound : i < (inputBytes layout s n p).length) :
    (inputBytes layout s n p)[i] = virtualMemory layout s (p + BitVec.ofNat 64 i) := by
  induction n generalizing p i with
  | zero => simp [inputBytes] at bound
  | succ n ih =>
    cases i with
    | zero => simp [inputBytes]
    | succ i =>
      change (inputBytes layout s n (p + 1#64))[i]'(by simpa only [inputBytes, List.length_cons,
        Nat.add_lt_add_iff_right] using bound) = _
      rw [ih, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]

private theorem referenceResult {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout base s) (call : Call base s t trace) :
    inputBytes layout t (output s).size (pointer s) = disclosed layout s := by
  obtain ⟨_, _, memory, _⟩ := actual entry call
  have writtenLen : (disclosed layout s).length = (output s).size := inputBytes_length _ _ _ _
  apply List.ext_getElem
  · rw [inputBytes_length, writtenLen]
  · intro i iout ibytes
    rw [inputBytes_get]
    unfold virtualMemory
    rw [memory]
    have result := outputMemory_get layout s (pointer s) (disclosed layout s) i ibytes
      (by simpa only [writtenLen] using phys_distinct entry)
    simp [result]

private theorem physical_frame {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout base s) (call : Call base s t trace) (p : Nat)
    (outside : ¬outputBacking layout s p) : t.mem[p]? = s.mem[p]? := by
  obtain ⟨_, _, memory, _⟩ := actual entry call
  rw [memory]
  apply outputMemory_frame
  intro i inside eq
  exact outside ⟨i, by simpa only [disclosed, inputBytes_length] using inside, eq⟩

private theorem tracesAgree {layout : Placement} {base : Address} {a b a' b' : Machine}
    {left right : List Access}
    (ea : Entry layout base a) (eb : Entry layout base b) (pub : SamePublic a b)
    (runA : Call base a a' left) (runB : Call base b b' right) :
    left = right ∧ a'.regs.get? .PC = b'.regs.get? .PC := by
  refine ⟨?_, runA.returns.trans ((congrArg some pub.link).trans runB.returns.symm)⟩
  have nEq : (output a).size = (output b).size := pub.length
  rw [(actual ea runA).1, (actual eb runB).1, pub.pointer, pub.source, nEq]

private theorem peer_suffix {layout : Placement} {base peer : Address} {s mid t : Machine}
    {trace before after : List Access} {byte : BitVec 8}
    (entry : Entry layout base s) (call : Call base s t trace)
    (beforeRun : Retires base s before mid) (pieces : trace = before ++ after)
    (ordinary : layout.ordinary peer)
    (outsideCode : ∀ a, (codeRegion base).Contains a → layout.physical a ≠ peer)
    (outsideInput : ∀ a, (input s).Contains a → layout.physical a ≠ peer)
    (outsideOutput : ¬outputBacking layout s peer.toNat) :
    Retires base (patchRAM mid peer byte) after (patchRAM t peer byte) := by
  obtain ⟨tagged, _, returned, _⟩ := entry_run entry
  obtain ⟨sameFinish, sameTrace⟩ := retires_first_unique tagged.forget call.retires returned
    call.returns (first_return entry) call.first
  have loadedPatch : CodeLoaded layout base (patchRAM s peer byte) := by
    apply patch_keeps_code_physical entry.loaded _ byte
    intro i
    exact outsideCode _ (region_offset entry.imageFit i.isLt)
  have patchedEntry : Entry layout base (patchRAM s peer byte) :=
    {entry with loaded := loadedPatch, ram := patchBoundary entry.ram peer byte ordinary}
  obtain ⟨paired, _⟩ := entry_run patchedEntry
  have distinctDst (i : Nat) (valid : i < (output s).size) :
      peer ≠ layout.physical (pointer s + BitVec.ofNat 64 i) := by
    intro eq
    exact outsideOutput ⟨i, valid, congrArg BitVec.toNat eq⟩
  have distinctSrc (i : Nat) (valid : i < (input s).size) :
      peer ≠ layout.physical (sourcePointer s + BitVec.ofNat 64 i) :=
    (outsideInput _ (region_offset entry.inputFit valid)).symm
  let done := loopPlan layout base (link s) (output s).size s (pointer s) (sourcePointer s)
  let patchedDone := loopPlan layout base (link s) (output s).size (patchRAM s peer byte) (pointer s) (sourcePointer s)
  have samePlan : patchedDone = patchPlan done peer byte :=
    loop_plan_patch layout base (link s) (pointer s) (sourcePointer s) peer (output s).size s byte distinctDst distinctSrc
  change StatePath base (patchRAM s peer byte) (publicTrace base (output s).size (pointer s) (sourcePointer s))
    patchedDone.1 patchedDone.2 at paired
  rw [samePlan, sameTrace, pieces] at paired
  rw [sameTrace, pieces] at tagged
  rw [← sameFinish]
  exact StatePath.patch_suffix beforeRun tagged paired

theorem baseline : Equal requirements where
  reference := by
    intro layout base s t trace entry call
    exact ⟨referenceResult entry call, (actual entry call).2.2.2.1⟩
  abi := by
    intro layout base s t trace entry call
    have kept := (actual entry call).2.1
    exact ⟨kept, kept.protectedRegisters .x2 rfl, call.returns⟩
  memorySafety := by
    intro layout base s t trace entry call
    have traceEq := (actual entry call).1
    refine ⟨?_, ?_, ?_, physical_frame entry call, (actual entry call).2.2.2.2⟩
    · intro event seen g member
      rw [traceEq] at seen
      have contained := trace_fetchSpans seen entry.codeAligned entry.imageFit member
      exact ⟨contained, fun j lim => entry.ram.execGrant _ (contained j lim)⟩
    · intro addr read
      rw [traceEq, trace_reads] at read
      obtain ⟨index, inRange, eq⟩ := List.mem_map.mp read
      rw [← eq]
      have contained := region_offset entry.inputFit (List.mem_range.mp inRange)
      exact ⟨contained, entry.ram.readGrant _ contained⟩
    · intro addr written
      rw [traceEq, trace_writes] at written
      obtain ⟨index, inRange, eq⟩ := List.mem_map.mp written
      rw [← eq]
      have contained := region_offset entry.outputFit (List.mem_range.mp inRange)
      exact ⟨contained, entry.ram.writeGrant _ contained⟩
  termination := by
    intro layout base s entry
    obtain ⟨finish, run, _⟩ := canonical entry
    refine ⟨⟨finish, _, run, publicTrace_length _ _ _ _⟩, ?_, ?_⟩
    · intro t trace call
      rw [(actual entry call).1, publicTrace_length]
    · intro t trace partialRun
      rw [← publicTrace_length base (pointer s) (sourcePointer s) (output s).size]
      apply retires_bounded run.retires partialRun run.returns
      intro site member equal
      apply entry.returnOutside
      rw [← equal]
      exact region_offset entry.imageFit (siteBound member)
  concurrency := by
    intro layout base s t trace entry call mid before after preRun _ split peer byte ordinary code src out
    exact peer_suffix entry call preRun split ordinary code src out
  publicTrace := fun _ _ _ _ _ _ _ _ ea eb pub left right => tracesAgree ea eb pub left right
  disclosure := fun _ _ _ _ _ _ _ _ ea eb _ bytes left right =>
    (referenceResult ea left).trans (bytes.trans (referenceResult eb right).symm)
  timing := fun charge _ _ _ _ _ _ _ _ ea eb pub left right =>
    congrArg (modeledTime charge) (tracesAgree ea eb pub left right).1
  effects := by
    intro layout base s t trace entry call
    have kept := (actual entry call).2.1
    exact ⟨kept.effects, kept.tags, kept.choice, kept.counter, kept.protectedRegisters .cur_privilege rfl⟩

end Discv5.Copy.RISCV64

theorem RISCV64.discv5_copy.equal : Discv5.Baseline.Equal Discv5.Copy.RISCV64.requirements :=
  Discv5.Copy.RISCV64.baseline
