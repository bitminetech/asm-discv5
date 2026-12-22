import Proofs.Discv5SessionPutRISCV64PatchCopy
import Proofs.Discv5SessionPutRISCV64CopyEntry

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

private theorem copy_trace_code {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {u t : Machine} {events : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires (copyTarget base) u events t) :
    ∀ e ∈ events, (copyCode base).Contains e.pc := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired keeps rest ih =>
    intro e hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ (copy_code_valid entry) _
        (Discv5.Copy.RISCV64.siteBound member)
    · exact ih e tail

private theorem copy_width {base : Address} {u t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires base u trace t) {e : Discv5.Copy.RISCV64.Access}
    (listed : e ∈ trace) {f : Address × Nat} (granule : f ∈ e.granules) :
    f.2 = 2 ∨ f.2 = 4 := by
  induction run with
  | done => simp at listed
  | next site member pc fetched decoded retired keeps rest ih =>
    rcases List.mem_cons.mp listed with rfl | tail
    · change f ∈ Discv5.LoadBE.RISCV64.granulesAt _ site.encoding at granule
      unfold Discv5.LoadBE.RISCV64.granulesAt at granule
      split at granule
      · obtain rfl := List.mem_singleton.mp granule
        exact .inr rfl
      · cases encoding : site.encoding
        · rw [encoding] at granule
          obtain rfl := List.mem_singleton.mp granule
          exact .inl rfl
        · rw [encoding] at granule
          simp only [List.mem_cons, List.not_mem_nil, or_false] at granule
          rcases granule with rfl | rfl <;> exact .inl rfl
    · exact ih tail

private theorem input_get (layout : Discv5.Copy.RISCV64.Placement) (s : Machine) (n : Nat) (p : Address)
    (i : Nat) (bound : i < (Discv5.Copy.RISCV64.inputBytes layout s n p).length) :
    (Discv5.Copy.RISCV64.inputBytes layout s n p)[i] =
      Discv5.Copy.RISCV64.virtualMemory layout s (p + BitVec.ofNat 64 i) := by
  induction n generalizing p i with
  | zero => simp [Discv5.Copy.RISCV64.inputBytes] at bound
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.RISCV64.inputBytes]
    | succ i =>
      change (Discv5.Copy.RISCV64.inputBytes layout s n (p + 1#64))[i]'(by
        simpa only [Discv5.Copy.RISCV64.inputBytes, List.length_cons, Nat.add_lt_add_iff_right] using bound) = _
      rw [ih, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]

open Discv5.Copy.RISCV64 in
private theorem copy_actual_trace {layout : Discv5.Copy.RISCV64.Placement} {base : Address}
    {s t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
    (entry : Discv5.Copy.RISCV64.Entry layout base s) (call : Call base s t trace) :
    trace = publicTrace base (output s).size (pointer s) (sourcePointer s) := by
  have countReg : s.regs.get? .x12 = some (BitVec.ofNat 64 (output s).size) := by
    simpa [output] using entry.lengthRegister
  have run := loop_fetched entry.ram (Kept.refl s) (RAMFrame.refl _ _) entry.loaded entry.codeAligned entry.imageFit
    entry.atEntry entry.outputRegister entry.sourceRegister entry.linkRegister entry.linkAligned
    (output s).size (count s).isLt countReg
    (fun j hj => Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.outputFit j hj)
    (fun j hj => Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.inputFit j hj)
  have first : ∀ e ∈ publicTrace base (output s).size (pointer s) (sourcePointer s), e.pc ≠ Discv5.Copy.RISCV64.link s := by
    intro e seen eq
    obtain ⟨i, bound, located⟩ := trace_pcs seen
    apply entry.returnOutside
    rw [← eq, located]
    exact Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.imageFit i bound
  exact (retires_first_unique call.retires run.1.forget call.returns run.2.2.1 call.first first).2

def copyCallTrace (p : Placement) (s : Machine) (base : Address) (ep : Bool) : List Access :=
  event base (copySite ep) ::
    (Discv5.Copy.RISCV64.publicTrace (copyTarget base) 32 (copyOutput p s ep) (copySource s ep)).map copyAccess

def CopyPhysical (p : Placement) (s : Machine) (ep : Bool) (address : Address) : Prop :=
  ∃ i < 32, p.physical (copyOutput p s ep + BitVec.ofNat 64 i) = address

structure CopyDone (p : Placement) (s u : Machine) (base : Address) (ep : Bool) (t : Machine) : Prop where
  cursor : Cursor p s base (copyReturn ep) t
  kept : ∀ r, Discv5.Copy.RISCV64.WritableRegister r = false → r ≠ .x1 →
    t.regs.get? r = u.regs.get? r
  outside : ∀ a, ¬CopyPhysical p s ep a → t.mem[a.toNat]? = u.mem[a.toNat]?
  bytes : ∀ i < 32, (view p t).byteAt (copyOutput p s ep + BitVec.ofNat 64 i) =
    (view p s).byteAt (copySource s ep + BitVec.ofNat 64 i)

theorem invoke_copy {p : Placement} {s u : Machine} {base : Address} {ep : Bool}
    (entry : Entry p s base) (ready : CopyReady p s base ep u) :
    ∃ t events, PatchSegment p s base u events t ∧ events.length = 227 ∧ GrantedTrace p s base events ∧ events = copyCallTrace p s base ep ∧ CopyDone p s u base ep t := by
  let l := copyPlacement p
  let child := copyEntryState base ep u
  let start := copyTarget base
  have atEntry := actual_copy_entry entry ready
  have contract := RISCV64.discv5_copy.equal
  obtain ⟨⟨t, trace, complete, bound⟩, _, _⟩ := contract.termination l start child atEntry
  have pointer : Discv5.Copy.RISCV64.pointer child = copyOutput p s ep := by
    change (child.regs.get? .x10).getD 0 = _
    rw [(copy_state_reg (base := base) (u := u) ep .x10 (by decide)).trans ready.dst]
    rfl
  have source : Discv5.Copy.RISCV64.sourcePointer child = copySource s ep := by
    change (child.regs.get? .x11).getD 0 = _
    rw [(copy_state_reg (base := base) (u := u) ep .x11 (by decide)).trans ready.src]
    rfl
  have count : Discv5.Copy.RISCV64.count child = 32#64 := by
    change (child.regs.get? .x12).getD 0 = _
    rw [(copy_state_reg (base := base) (u := u) ep .x12 (by decide)).trans ready.count]
    rfl
  have nout : (Discv5.Copy.RISCV64.output child).size = 32 := by simp [Discv5.Copy.RISCV64.output, count]
  have nin : (Discv5.Copy.RISCV64.input child).size = 32 := by simp [Discv5.Copy.RISCV64.input, count]
  have real := copy_segment (initial := s) atEntry complete (fun e he same =>
    entry.linkApart.1 (.inr (.inr (.inr (same ▸ copy_trace_code entry complete.retires e he))))) (by
      intro a ha
      apply Or.inl
      apply copy_source_contains p ep
      change (Region.mk (Discv5.Copy.RISCV64.sourcePointer child) (Discv5.Copy.RISCV64.input child).size).Contains a at ha
      rw [source, nin] at ha
      exact ha) (by
      intro i hi
      rw [nout] at hi
      rw [pointer]
      exact .inl (output_field entry (offset := copyOffset ep) (width := 32) (by cases ep <;> decide) i hi))
  have abi := contract.abi l start child t trace atEntry complete
  have mem := contract.memorySafety l start child t trace atEntry complete
  have kit : Discv5.SessionFind.RISCV64.Kept child t := by
    refine ⟨?_, abi.1.tags, abi.1.effects, abi.1.counter, abi.1.choice⟩
    intro r unchanged
    apply abi.1.protectedRegisters
    cases r <;> simp_all only [Discv5.SessionFind.RISCV64.volatile, Discv5.Copy.RISCV64.WritableRegister, Bool.true_eq_false]
  have notBacked {a : Address} (h : ¬ CopyPhysical p s ep a) :
      ¬ Discv5.Copy.RISCV64.outputBacking l child a.toNat := by
    intro hit
    obtain ⟨i, hi, alias⟩ := hit
    rw [nout] at hi
    apply h
    refine ⟨i, hi, BitVec.eq_of_toNat_eq ?_⟩
    rw [pointer] at alias
    exact alias.symm
  have outside : ∀ a, ¬CopyPhysical p s ep a → t.mem[a.toNat]? = u.mem[a.toNat]? := by
    intro a h
    exact (mem.2.2.2.1 _ (notBacked h)).trans
      (congrArg (fun bytes => bytes[a.toNat]?) (linked_memory base (copySite ep) u (copyTarget base) (copyBack base ep)))
  have childFrame := (actual_copy_call entry ready).2
  have frame : ObserveFrame p s t := by
    refine ⟨⟨childFrame.1.1.trans kit, childFrame.1.2.trans mem.2.2.2.2⟩, ?_,
      Discv5.RISCV64.RegistersPresent.trans childFrame.present
        (Discv5.RISCV64.RegistersPresent.copy atEntry complete)⟩
    intro a owned
    have avoid : ¬ CopyPhysical p s ep a := by
      intro hit
      obtain ⟨i, hi, alias⟩ := hit
      have span := output_field entry (offset := copyOffset ep) (width := 32) (by cases ep <;> decide)
      exact owned ⟨_, .inl (span i hi), alias⟩
    exact (mem.2.2.2.1 _ (notBacked avoid)).trans (childFrame.2 a owned)
  refine ⟨t, _, (actual_copy_call entry ready).1.append real, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, bound, nout]
  · apply GrantedTrace.append
    · cases ep
      · exact grant_pure entry 38 rfl rfl
      · exact grant_pure entry 42 rfl rfl
    · intro e listed
      obtain ⟨access, inTrace, rfl⟩ := List.mem_map.mp listed
      refine ⟨?_, ?_, ?_⟩
      · intro f granule
        obtain ⟨span, allowed⟩ := mem.1 access inTrace f granule
        refine ⟨copy_width complete.retires inTrace granule, fun j hj => ?_⟩
        have code : InputCode base (f.1 + BitVec.ofNat 64 j) := .inr (.inr (.inr (span j hj)))
        exact ⟨code, allowed j hj, entry.platform.ordinary _ (.inl code)⟩
      · intro a w signature j hj
        obtain ⟨addr, hit, pair⟩ := Option.map_eq_some_iff.mp signature
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
        have zero : j = 0 := by omega
        subst j
        simp only [BitVec.add_zero]
        obtain ⟨span, allowed⟩ := mem.2.1 addr (List.mem_filterMap.mpr ⟨access, inTrace, hit⟩)
        change (⟨Discv5.Copy.RISCV64.sourcePointer child, (Discv5.Copy.RISCV64.input child).size⟩ : Region).Contains addr at span
        rw [source, nin] at span
        have readable : Readable p s addr := .inl (copy_source_contains p ep span)
        exact ⟨readable, allowed, entry.platform.ordinary _ (.inr (.inl readable))⟩
      · intro a w signature j hj
        obtain ⟨addr, hit, pair⟩ := Option.map_eq_some_iff.mp signature
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
        have zero : j = 0 := by omega
        subst j
        simp only [BitVec.add_zero]
        obtain ⟨span, allowed⟩ := mem.2.2.1 addr (List.mem_filterMap.mpr ⟨access, inTrace, hit⟩)
        change (⟨Discv5.Copy.RISCV64.pointer child, (Discv5.Copy.RISCV64.output child).size⟩ : Region).Contains addr at span
        rw [pointer, nout] at span
        have writable : Writable p s addr := .inl ((copy_output_region entry ep).2 addr span)
        exact ⟨writable, allowed, entry.platform.ordinary _ (.inr (.inr writable))⟩
  · have events := copy_actual_trace atEntry complete
    rw [nout, pointer, source] at events
    have head : observed u (sitePC base (copySite ep)) (siteAt (copySite ep)) =
        event base (copySite ep) := by cases ep <;> rfl
    unfold copyCallTrace
    rw [head, events]
    rfl
  · refine ⟨⟨frame, ?_⟩, ?_, outside, ?_⟩
    · exact complete.returns.trans (congrArg some (copy_link ep))
    · intro r unchanged noLink
      by_cases rpc : r = .PC
      · subst r; contradiction
      by_cases rnext : r = .nextPC
      · subst r; contradiction
      exact (abi.1.protectedRegisters r unchanged).trans (copy_state_reg ep r ⟨rpc, rnext, noLink⟩)
    · intro i hi
      have results := (contract.reference l start child t trace atEntry complete).1
      unfold Discv5.Copy.RISCV64.disclosed Discv5.Copy.reference at results
      rw [nout, nin, pointer, source] at results
      have outBound : i < (Discv5.Copy.RISCV64.inputBytes l t 32 (copyOutput p s ep)).length := by
        rw [Discv5.Copy.RISCV64.inputBytes_length]; exact hi
      have inBound : i < (Discv5.Copy.RISCV64.inputBytes l child 32 (copySource s ep)).length := by
        rw [Discv5.Copy.RISCV64.inputBytes_length]; exact hi
      have bytes := congrArg (fun seq : List (BitVec 8) => seq[i]?) results
      dsimp only at bytes
      rw [List.getElem?_eq_getElem outBound, List.getElem?_eq_getElem inBound,
        input_get l t 32 (copyOutput p s ep) i outBound, input_get l child 32 (copySource s ep) i inBound] at bytes
      have pure : (view p t).byteAt (copyOutput p s ep + BitVec.ofNat 64 i) =
          (view p child).byteAt (copySource s ep + BitVec.ofNat 64 i) := Option.some.inj bytes
      exact pure.trans (frame_byte entry childFrame (.inr (copy_source_contains p ep
        (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ (copy_source_valid entry ep) i hi))))

end Discv5.SessionPut.RISCV64
