import Proofs.Discv5StoreBEEthLib
import Proofs.Discv5StoreBERISCV64Mapped
import Requirements.Discv5StoreBERISCV64
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.StoreBE.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

private theorem region_offset {r : Region} (fit : r.Valid) {i : Nat} (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have fits : r.base.toNat + r.size ≤ 2 ^ 64 := fit
  have sum : r.base.toNat + i < 2 ^ 64 := by omega
  have index : i < 2 ^ 64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt index, Nat.mod_eq_of_lt sum]
  exact ⟨by omega, by omega⟩

private theorem canonical {layout : Placement} {base : Address} {s : Machine} (entry : Entry layout base s) :
    ∃ t, Call base s t (publicTrace base (pointer s) (output s).size) ∧ Kept s t ∧
      t.mem = (outputMemory layout s (pointer s) (encode (inputValue s) (output s).size)).mem := by
  obtain ⟨t, retired, kept, returned, mem⟩ := fetchedCall entry.ram entry.loaded entry.codeAligned
    entry.imageFit entry.outputFit entry.atEntry entry.outputRegister entry.valueRegister entry.lengthRegister
    entry.linkRegister entry.linkAligned entry.length
  refine ⟨t, ⟨retired, returned, ?_⟩, kept, mem⟩
  intro event seen eq
  obtain ⟨index, bound, located⟩ := trace_pcs seen
  apply entry.returnOutside
  rw [← eq, located]
  exact region_offset entry.imageFit bound

private theorem actual {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout base s) (call : Call base s t trace) :
    trace = publicTrace base (pointer s) (output s).size ∧ Kept s t ∧
      t.mem = (outputMemory layout s (pointer s) (encode (inputValue s) (output s).size)).mem := by
  obtain ⟨expected, witnessed, kept, memory⟩ := canonical entry
  obtain ⟨state, events⟩ := retires_first_unique call.retires witnessed.retires
    call.returns witnessed.returns call.first witnessed.first
  exact ⟨events, state.symm ▸ kept, state.symm ▸ memory⟩

private theorem phys_distinct {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout base s) (i j : Nat) (inI : i < (output s).size)
    (inJ : j < (output s).size) (diff : i ≠ j) :
    layout.physical (pointer s + BitVec.ofNat 64 i) ≠ layout.physical (pointer s + BitVec.ofNat 64 j) := by
  intro aliases
  have left : (output s).Contains (pointer s + BitVec.ofNat 64 i) := region_offset entry.outputFit inI
  have right : (output s).Contains (pointer s + BitVec.ofNat 64 j) := region_offset entry.outputFit inJ
  have same := entry.ram.distinct _ _ left right aliases
  have offset := congrArg BitVec.toNat ((BitVec.add_right_inj (pointer s)).mp same)
  have len := entry.length
  have smallI : i < 2 ^ 64 := by omega
  have smallJ : j < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallI, Nat.mod_eq_of_lt smallJ] at offset
  exact diff offset

private theorem referenceResult {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout base s) (call : Call base s t trace) (i : Fin (output s).size) :
    virtualMemory layout t (pointer s + BitVec.ofNat 64 i.val) =
      (encode (inputValue s) (output s).size)[i.val]'(by simp [i.isLt]) := by
  obtain ⟨_, _, memory⟩ := actual entry call
  unfold virtualMemory
  rw [memory]
  have result := outputMemory_get layout s (pointer s) (encode (inputValue s) (output s).size) i.val
    (by simp [i.isLt]) (by simpa only [encode_length] using phys_distinct entry)
  simp [result]

private theorem physical_frame {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout base s) (call : Call base s t trace) (p : Nat)
    (outside : ¬outputBacking layout s p) : t.mem[p]? = s.mem[p]? := by
  obtain ⟨_, _, memory⟩ := actual entry call
  rw [memory]
  apply outputMemory_frame
  intro i inside eq
  apply outside
  exact ⟨i, by simpa using inside, eq⟩

private theorem physical_writes_equal {a b : Machine} (mem : a.mem = b.mem)
    (writes : List (Address × BitVec 8)) :
    (applyPhysicalWrites a writes).mem = (applyPhysicalWrites b writes).mem := by
  induction writes generalizing a b with
  | nil => exact mem
  | cons w rest ih =>
    apply ih
    simp [patchRAM, mem]

private theorem commuteWrites (layout : Placement) (s : Machine) (m : Machine)
    (writes : List (Address × BitVec 8))
    (outside : ∀ w ∈ writes, ¬outputBacking layout s w.1.toNat) :
    outputMemory layout (applyPhysicalWrites m writes) (pointer s) (encode (inputValue s) (output s).size) =
      applyPhysicalWrites (outputMemory layout m (pointer s) (encode (inputValue s) (output s).size)) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons w rest ih =>
    have apart (i : Nat) (inside : i < (encode (inputValue s) (output s).size).length) :
        w.1 ≠ layout.physical (pointer s + BitVec.ofNat 64 i) := by
      intro eq
      exact outside w List.mem_cons_self ⟨i, by simpa using inside, congrArg BitVec.toNat eq⟩
    have remaining : ∀ z ∈ rest, ¬outputBacking layout s z.1.toNat :=
      fun z h => outside z (List.mem_cons_of_mem _ h)
    change outputMemory layout (applyPhysicalWrites (patchRAM m w.1 w.2) rest) _ _ =
      applyPhysicalWrites (patchRAM (outputMemory layout m _ _) w.1 w.2) rest
    rw [ih _ remaining, outputMemory_commute _ _ _ _ _ _ apart]

private theorem tracesAgree {layout : Placement} {base : Address} {a b a' b' : Machine}
    {left right : List Access}
    (ea : Entry layout base a) (eb : Entry layout base b) (pub : SamePublic a b)
    (runA : Call base a a' left) (runB : Call base b b' right) :
    left = right ∧ a'.regs.get? .PC = b'.regs.get? .PC := by
  refine ⟨?_, runA.returns.trans ((congrArg some pub.link).trans runB.returns.symm)⟩
  have nEq : (output a).size = (output b).size := pub.length
  rw [(actual ea runA).1, (actual eb runB).1, pub.pointer, nEq]

private theorem encode_low {a b : BitVec 64} {n : Nat} (low : a.toNat % 256 ^ n = b.toNat % 256 ^ n) :
    encode a n = encode b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have factor : 256 ^ n ∣ 256 ^ (n + 1) := ⟨256, Nat.pow_succ _ _⟩
    have tail : a.toNat % 256 ^ n = b.toNat % 256 ^ n := by
      rw [← Nat.mod_mod_of_dvd a.toNat factor, ← Nat.mod_mod_of_dvd b.toNat factor, low]
    have digit (v : Nat) :
        v / 256 ^ n % 256 = (v % 256 ^ (n + 1)) / 256 ^ n % 256 := by
      let x := 256 ^ n
      have pos : 0 < x := Nat.pow_pos (by decide)
      have repr : v = v % 256 ^ (n + 1) + x * (256 * (v / 256 ^ (n + 1))) := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ]
        exact (Nat.mod_add_div _ _).symm
      conv => lhs; rw [repr]
      rw [Nat.add_mul_div_left _ _ pos]
      simp [Nat.add_mod, x]
    have first : byteAt a n = byteAt b n := by
      apply BitVec.eq_of_toNat_eq
      change a.toNat / 256 ^ n % 256 = b.toNat / 256 ^ n % 256
      rw [digit a.toNat, digit b.toNat, low]
    simp [encode, first, ih tail]

private theorem peer_suffix {layout : Placement} {base peer : Address} {s mid t : Machine}
    {trace before after : List Access} {byte : BitVec 8}
    (entry : Entry layout base s) (call : Call base s t trace)
    (beforeRun : Retires base s before mid) (pieces : trace = before ++ after)
    (ordinary : layout.ordinary peer)
    (outsideCode : ∀ a, (codeRegion base).Contains a → layout.physical a ≠ peer)
    (outsideOutput : ¬outputBacking layout s peer.toNat) :
    Retires base (patchRAM mid peer byte) after (patchRAM t peer byte) := by
  have original := fetchedCall_tagged entry.ram entry.loaded entry.codeAligned entry.imageFit
    entry.outputFit entry.atEntry entry.outputRegister entry.valueRegister entry.lengthRegister
    entry.linkRegister entry.linkAligned entry.length
  let done := callPlan layout base (pointer s) (inputValue s) (link s) (output s).size s
  change StatePath base s (publicTrace base (pointer s) (output s).size) done.1 done.2 ∧ _ ∧
    done.2.regs.get? .PC = some (link s) ∧ _ at original
  obtain ⟨tagged, _, returned, _⟩ := original
  have firstReturn : ∀ event ∈ publicTrace base (pointer s) (output s).size, event.pc ≠ link s := by
    intro event seen eq
    obtain ⟨i, bound, here⟩ := trace_pcs seen
    apply entry.returnOutside
    rw [← eq, here]
    exact region_offset entry.imageFit bound
  obtain ⟨sameFinish, sameTrace⟩ := retires_first_unique tagged.forget call.retires returned
    call.returns firstReturn call.first
  have loadedPatch : CodeLoaded layout base (patchRAM s peer byte) := by
    apply patch_keeps_code_physical entry.loaded _ byte
    intro i
    exact outsideCode _ (region_offset entry.imageFit i.isLt)
  have patched := fetchedCall_tagged (patchBoundary entry.ram peer byte ordinary) loadedPatch entry.codeAligned
    entry.imageFit entry.outputFit entry.atEntry entry.outputRegister entry.valueRegister entry.lengthRegister
    entry.linkRegister entry.linkAligned entry.length
  have distinct (i : Nat) (valid : i < (output s).size) :
      peer ≠ layout.physical (pointer s + BitVec.ofNat 64 i) := by
    intro eq
    exact outsideOutput ⟨i, valid, congrArg BitVec.toNat eq⟩
  have plan := call_plan_patch layout base (pointer s) (inputValue s) (link s) peer (output s).size s byte distinct
  let patchedDone := callPlan layout base (pointer s) (inputValue s) (link s) (output s).size (patchRAM s peer byte)
  change StatePath base (patchRAM s peer byte) (publicTrace base (pointer s) (output s).size)
    patchedDone.1 patchedDone.2 ∧ _ at patched
  obtain ⟨paired, _⟩ := patched
  have samePlan : patchedDone = patchPlan done peer byte := plan
  rw [samePlan] at paired
  rw [sameTrace, pieces] at tagged paired
  change StatePath base (patchRAM s peer byte) (before ++ after)
    (done.1.map fun m => patchRAM m peer byte) (patchRAM done.2 peer byte) at paired
  rw [← sameFinish]
  exact StatePath.patch_suffix beforeRun tagged paired

theorem baseline : Equal requirements where
  reference := fun _ _ _ _ _ entry call i => by
    simpa only [ethlibEncode_eq_encode] using referenceResult entry call i
  abi := by
    intro layout base s t trace entry call
    have kept := (actual entry call).2.1
    exact ⟨kept, kept.protectedRegisters .x2 rfl, call.returns⟩
  memorySafety := by
    intro layout base s t trace entry call
    have traceEq := (actual entry call).1
    refine ⟨?_, ?_, physical_frame entry call, ?_⟩
    · intro event seen g member
      rw [traceEq] at seen
      have contained := trace_fetchSpans seen entry.codeAligned entry.imageFit member
      exact ⟨contained, fun j lim => entry.ram.execGrant _ (contained j lim)⟩
    · intro addr written
      rw [traceEq, trace_writes] at written
      obtain ⟨index, inRange, eq⟩ := List.mem_map.mp written
      rw [← eq]
      have contained := region_offset entry.outputFit (List.mem_range.mp inRange)
      exact ⟨contained, entry.ram.writeGrant _ contained⟩
    · constructor
      case present =>
        intro a mapped
        rw [(actual entry call).2.2]
        exact outputMemory_present _ _ _ _ _ mapped
      intro physical metadata
      apply physical_frame entry call
      rintro ⟨i, hi, eq⟩
      have contained := region_offset entry.outputFit hi
      exact metadata (BitVec.eq_of_toNat_eq eq ▸ entry.ram.outputOrdinary _ contained)
  termination := by
    intro layout base s entry
    obtain ⟨finish, run, _⟩ := canonical entry
    refine ⟨⟨finish, _, run, publicTrace_length _ _ _⟩, ?_⟩
    intro t trace call
    rw [(actual entry call).1, publicTrace_length]
    exact ⟨rfl, by have limit := entry.length; omega⟩
  concurrency := by
    intro layout base s t trace entry call
    constructor
    · intro writes outside
      obtain ⟨_, _, memory⟩ := actual entry call
      rw [commuteWrites layout s s writes (fun write member => (outside write member).2)]
      exact physical_writes_equal memory.symm writes
    · intro mid before after beforeRun _ pieces peer byte ordinary outsideCode outsideOutput
      exact peer_suffix entry call beforeRun pieces ordinary outsideCode outsideOutput
  publicTrace := fun _ _ _ _ _ _ _ _ ea eb same l r => tracesAgree ea eb same l r
  disclosure := by
    intro layout base a b a' b' left right ea eb pub low runA runB i
    have nEq : (output a).size = (output b).size := pub.length
    let j : Fin (output b).size := ⟨i.val, nEq ▸ i.isLt⟩
    unfold disclosed at low
    rw [← nEq] at low
    have leftBytes := referenceResult ea runA i
    have rightBytes := referenceResult eb runB j
    rw [leftBytes, rightBytes]
    have exactEnc : encode (inputValue a) (output a).size = encode (inputValue b) (output b).size := by
      rw [← nEq]
      exact encode_low low
    exact List.getElem_of_eq exactEnc _
  timing := by
    intro charge layout base a b a' b' left right ea eb same runA runB
    rw [(tracesAgree ea eb same runA runB).1]
  effects := by
    intro layout base s t trace entry call
    have kept := (actual entry call).2.1
    refine ⟨kept.effects, kept.tags, kept.choice, ?_⟩
    intro a code
    have outside : ¬outputBacking layout s (layout.physical a).toNat := by
      rintro ⟨i, valid, eq⟩
      have within := region_offset entry.outputFit valid
      exact entry.ram.disjoint _ _ code within (BitVec.eq_of_toNat_eq eq)
    unfold virtualMemory
    have bytes := physical_frame entry call (layout.physical a).toNat outside
    exact congrArg (fun cell : Option (BitVec 8) => cell.getD 0) bytes

end Discv5.StoreBE.RISCV64

theorem RISCV64.discv5_store_be.equal : Discv5.Baseline.Equal Discv5.StoreBE.RISCV64.requirements :=
  Discv5.StoreBE.RISCV64.baseline
