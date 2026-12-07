import Proofs.Discv5RequestMessageARM64Store
import Proofs.Discv5RLPUIntEthLib
import Proofs.Discv5RLPUIntARM64

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

set_option maxRecDepth 14000

abbrev uintBytes := RLPUInt.ethlibReference

theorem uint_bound (word : Address) : (uintBytes word).length ≤ 9 := by
  change (RLPUInt.ethlibReference word).length ≤ 9
  rw [RLPUInt.ethlibReference_eq]
  exact RLPUInt.reference_bound word

def uintChild (base : Address) (j : Site) (s : State) : State :=
  enter s (sitePC base j) (uintTarget base)

theorem uint_input {s u : State} {i j : Site} (entry : Entry s) (cursor : Cursor s i u)
    (off : Nat) (value : Address) (range : off + (uintBytes value).length ≤ 37)
    (dst : u.readReg64 .x0 = source s + BitVec.ofNat 64 off) (datum : u.readReg64 .x1 = value) :
    RLPUInt.ARM64.Entry (uintChild s.pc j u) := by
  let child := uintChild s.pc j u
  have output : RLPUInt.ARM64.output child = ⟨source s + BitVec.ofNat 64 off, (uintBytes value).length⟩ := by
    unfold RLPUInt.ARM64.output RLPUInt.ARM64.result RLPUInt.ARM64.length
    change Region.mk (u.readReg64 .x0) (RLPUInt.reference (u.readReg64 .x1)).length = _
    unfold uintBytes
    rw [dst, datum, RLPUInt.ethlibReference_eq]
  have endNat : (source s + BitVec.ofNat 64 off).toNat + (uintBytes value).length < 2^64 := by
    have src := source_nat entry
    have bound := entry.scratchValid
    change (scratch s).toNat + 11016 + 37 < 2^64 at bound
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, src, Nat.mod_eq_of_lt (show off < 2^64 by omega),
      Nat.mod_eq_of_lt (show (scratch s).toNat + 11016 + off < 2^64 by omega)]
    omega
  have lr : child.readReg64 .lr = sitePC s.pc j := rfl
  have sp : child.sp = (stack s).base := cursor.sp
  refine {
    running := cursor.live
    loaded := uint_live entry cursor.mem
    outputExtent := output.symm ▸ Nat.le_of_lt endNat
    pointerNoWrap := output.symm ▸ endNat
    codeExtent := uint_code_valid entry
    codeDisjoint := ?_
    writable := ?_
    stackAligned := sp.symm ▸ stack_aligned entry
    linkAligned := (entry.callerImage j).1
    linkOutside := ?_
    linkExecutable := (cursor.mem.execute _ _).trans (caller_exec entry j) }
  · rw [output]
    intro a inCode inside
    have actual : (temporary s).Contains a := by
      have baseNat : (source s + BitVec.ofNat 64 off).toNat = (source s).toNat + off := by
        have valid := temporary_valid entry
        change (source s).toNat + 37 ≤ 2^64 at valid
        have strictly := endNat
        have nonempty : 0 < (uintBytes value).length := by
          change 0 < (RLPUInt.ethlibReference value).length
          rw [RLPUInt.ethlibReference_eq]
          exact Nat.zero_lt_succ _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      change (source s + BitVec.ofNat 64 off).toNat ≤ a.toNat ∧
        a.toNat < (source s + BitVec.ofNat 64 off).toNat + (uintBytes value).length at inside
      rw [baseNat] at inside
      change (source s).toNat ≤ a.toNat ∧ a.toNat < (source s).toNat + 37
      omega
    exact entry.temporarySeparate (uintCode s) (by simp [code]) a inCode actual
  · rw [output]
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact temp_grant entry cursor.mem (off + k) 1 (by change k < (uintBytes value).length at hk; omega)
  · intro hit
    have high := hit.2
    change (sitePC s.pc j).toNat < (uintTarget s.pc).toNat + 84 at high
    rw [site_nat entry, uint_code_nat entry] at high
    have := entry.calleesBelow
    omega

def adaptUInt (e : RLPUInt.ARM64.Access) : Access :=
  ⟨e.pc, none, e.write.map (fun a => (a.1, 1))⟩

private theorem uint_observe (s : State) {i : Instr} (member : i ∈ RLPUInt.ARM64.instructions) :
    observe s i = adaptUInt (RLPUInt.ARM64.observe i s) := by
  simp only [RLPUInt.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inline_uint {initial a b : State} {trace : List RLPUInt.ARM64.Access} (entry : Entry initial)
    (run : RLPUInt.ARM64.Retires (uintTarget initial.pc) a trace b)
    (safe : ∀ ev ∈ trace, (uintCode initial).Contains ev.pc) :
    Replay initial.pc (returnPC initial) a (trace.map adaptUInt) b := by
  induction run with
  | done => exact .done _
  | @next a t b tail instr live fetch member effect _ _ _ ih =>
    have there : (uintCode initial).Contains a.pc := safe _ List.mem_cons_self
    have outside : a.pc ≠ returnPC initial := fun eq => entry.returnOutside _ (by simp [code]) (eq ▸ there)
    simp only [List.map_cons, ← uint_observe a member]
    rw [← effect] at ih
    exact .next live outside fetch (ih (fun ev h => safe ev (List.mem_cons_of_mem _ h)))

private theorem uint_loop_pc {base pointer : Address} {value : Address} {n : Nat} {e : RLPUInt.ARM64.Access}
    (member : e ∈ RLPUInt.ARM64.loopTrace base pointer value n) :
    ∃ j < 84, e.pc = base + BitVec.ofNat 64 j := by
  induction n generalizing pointer with
  | zero =>
    simp only [RLPUInt.ARM64.loopTrace, RLPUInt.ARM64.noWrite, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at member
    subst e
    exact ⟨80, by decide, rfl⟩
  | succ n ih =>
    simp only [RLPUInt.ARM64.loopTrace, RLPUInt.ARM64.noWrite, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons] at member
    rcases member with rfl | rfl | rfl | rfl | again
    · exact ⟨64, by decide, rfl⟩
    · exact ⟨68, by decide, rfl⟩
    · exact ⟨72, by decide, rfl⟩
    · exact ⟨76, by decide, rfl⟩
    · exact ih again

private theorem uint_trace_pc {s : State} {e : RLPUInt.ARM64.Access} (member : e ∈ RLPUInt.ARM64.callTrace s) :
    ∃ j < 84, e.pc = s.pc + BitVec.ofNat 64 j := by
  unfold RLPUInt.ARM64.callTrace at member
  dsimp only at member
  split at member
  · simp only [RLPUInt.ARM64.noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨12, by decide, rfl⟩
  · split at member
    · simp only [RLPUInt.ARM64.noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨16, by decide, rfl⟩
      · exact ⟨20, by decide, rfl⟩
      · exact ⟨24, by decide, rfl⟩
      · exact ⟨28, by decide, rfl⟩
    · simp only [RLPUInt.ARM64.noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | again
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨16, by decide, rfl⟩
      · exact ⟨20, by decide, rfl⟩
      · exact ⟨32, by decide, rfl⟩
      · exact ⟨36, by decide, rfl⟩
      · exact ⟨40, by decide, rfl⟩
      · exact ⟨44, by decide, rfl⟩
      · exact ⟨48, by decide, rfl⟩
      · exact ⟨52, by decide, rfl⟩
      · exact ⟨56, by decide, rfl⟩
      · exact ⟨60, by decide, rfl⟩
      · exact uint_loop_pc again

theorem uint_call_trace (callee : CheckedUInt) {s t : State} {trace : List RLPUInt.ARM64.Access}
    (entry : RLPUInt.ARM64.Entry s) (complete : RLPUInt.ARM64.Completed s t trace) :
    trace = RLPUInt.ARM64.callTrace s := by
  obtain ⟨other, run, returned, _⟩ := RLPUInt.ARM64.replay entry
  have done : RLPUInt.ARM64.Completed s other (RLPUInt.ARM64.callTrace s) := by
    refine ⟨run, returned, ?_⟩
    intro e seen eq
    obtain ⟨off, fit, loc⟩ := uint_trace_pc seen
    apply entry.linkOutside
    rw [← eq, loc]
    exact offset_in entry.codeExtent fit
  exact callee.publicTrace s s t other trace _ entry entry ⟨rfl, rfl, rfl, rfl, rfl⟩ complete done

theorem call_uint {s u : State} {i j : Site} (callee : CheckedUInt) (entry : Entry s) (cursor : Cursor s i u)
    (offset : Address) (code : instructions[i.val]! = .bl offset)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (target : sitePC s.pc i + offset = uintTarget s.pc)
    (off : Nat) (value : Address) (range : off + (uintBytes value).length ≤ 37)
    (dst : u.readReg64 .x0 = source s + BitVec.ofNat 64 off) (datum : u.readReg64 .x1 = value) :
    ∃ t trace, RLPUInt.ARM64.Entry (uintChild s.pc j u) ∧
      RLPUInt.ARM64.Completed (uintChild s.pc j u) t trace ∧
      Replay s.pc (returnPC s) u (plain s.pc i :: trace.map adaptUInt) t ∧ Cursor s j t ∧
      t.mem = u.mem.writeBytes (source s + BitVec.ofNat 64 off) (uintBytes value) ∧
      t.readReg64 .x0 = source s + BitVec.ofNat 64 (off + (uintBytes value).length) ∧
      (∀ r : BitVec 5, 7 ≤ r.toNat → r ≠ 30#5 → t.readReg64 (.gpr r) = u.readReg64 (.gpr r)) ∧ trace.length ≤ 45 ∧
      TraceGranted s (plain s.pc i :: trace.map adaptUInt) := by
  let child := uintChild s.pc j u
  have permit := uint_input (j := j) entry cursor off value range dst datum
  obtain ⟨t, trace, complete, bound, _⟩ := callee.termination child permit
  have grants := (callee.memorySafety child t trace permit complete).1
  have abi := callee.abi child t trace permit complete
  have valueEq : RLPUInt.ARM64.length child = value := datum
  have ptrEq : (RLPUInt.ARM64.output child).base = source s + BitVec.ofNat 64 off := dst
  have result := callee.reference child t trace permit complete
  dsimp only at result
  rw [valueEq, ptrEq, BitVec.add_assoc, ← BitVec.ofNat_add] at result
  have savedReg (r : BitVec 5) (h : 7 ≤ r.toNat) : t.readReg64 (.gpr r) = child.readReg64 (.gpr r) := by
    have safe := abi.2.2.2.registers r (.inr h)
    simp [State.readReg64, safe]
  have preserved : CoreFrame child t := by
    have environment : {RLPUInt.ARM64.preservedEnv t with sp := 0} =
        {RLPUInt.ARM64.preservedEnv child with sp := 0} := congrArg (fun st : State => {st with sp := 0}) abi.2.2.2.ambient
    refine ⟨environment, ?_⟩
    intro r keep
    apply savedReg
    have enough : ∀ r : BitVec 5, clobbered r = false → 7 ≤ r.toNat := by decide +kernel
    exact enough r keep
  have frame : MemFrame s t.mem := by
    rw [result.1]
    apply cursor.mem.writeBytes
    intro k hk
    exact .inr (.inr (.inl (temporary_point entry off _ _ range hk)))
  have join := direct_call entry cursor offset (uintTarget s.pc) code next target
  have introPath : Replay s.pc (returnPC s) u [plain s.pc i] child := join
  have inside (ev : RLPUInt.ARM64.Access) (seen : ev ∈ trace) : (uintCode s).Contains ev.pc := by
    have atPc := (grants ev seen).1 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atPc
  have formed := introPath.append (inline_uint entry complete.1 inside)
  have stable : CoreFrame s t :=
    (cursor.frame.trans (core_write u 30 _ _ (by decide))).trans preserved
  have safe : TraceGranted s (trace.map adaptUInt) := by
    intro ev observed
    obtain ⟨localEv, hit, rfl⟩ := List.mem_map.mp observed
    have authority := grants localEv hit
    refine ⟨(cursor.mem.execute _ _).symm.trans authority.2.1,
      fun k hk => ⟨uintCode s, by simp [Discv5.RequestMessage.ARM64.code], authority.1 k hk⟩,
      by simp [adaptUInt], ?_⟩
    intro a width wrote k hk
    cases eq : localEv.write with
    | none => simp [adaptUInt, eq] at wrote
    | some byte =>
      have pair : (byte.1, 1) = (a, width) :=
        Option.some.inj (by simpa only [adaptUInt, eq, Option.map_some] using wrote)
      injection pair with addrEq widthEq
      subst a
      subst width
      have zero : k = 0 := by omega
      subst k
      simp only [BitVec.add_zero]
      have onOutput := (authority.2.2 byte.1 byte.2 eq).1
      have actual : (RLPUInt.ARM64.output child).size = (uintBytes value).length := by
        simp only [RLPUInt.ARM64.output, RLPUInt.ARM64.result, valueEq, uintBytes]
        rw [← RLPUInt.ethlibReference_eq]
      change (Region.mk (RLPUInt.ARM64.output child).base (RLPUInt.ARM64.output child).size).Contains byte.1 at onOutput
      rw [ptrEq, actual] at onOutput
      obtain ⟨index, indexFit, ptr⟩ := MsgFinish.ARM64.within_of_contains onOutput
      change index < (uintBytes value).length at indexFit
      rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ⟨.inr (.inr (.inl (offset_in (temporary_valid entry) (show off + index < 37 by omega)))),
        write_subrange _ _ 37 _ _ entry.temporaryWrite (by omega)⟩
  refine ⟨t, trace, permit, complete, formed, ⟨abi.1, abi.2.2.1, frame, abi.2.1.trans cursor.sp, stable⟩,
    result.1, result.2, ?_, bound, grants_cons (grant_plain entry i) safe⟩
  intro r hr other
  exact (savedReg r hr).trans (Discv5.Model.NodeCount.ARM64.write_other _ _ _ _ _ other)

def scalarTrace (base pointer value : Address) : List RLPUInt.ARM64.Access :=
  let input : State := { pc := base }
  RLPUInt.ARM64.callTrace ((input.writeReg64 .x0 pointer).writeReg64 .x1 value)

theorem scalar_trace_eq (s : State) (base pointer value : Address)
    (pc : s.pc = base) (output : s.readReg64 .x0 = pointer) (input : s.readReg64 .x1 = value) :
    RLPUInt.ARM64.callTrace s = scalarTrace base pointer value := by
  unfold RLPUInt.ARM64.callTrace RLPUInt.ARM64.length scalarTrace
  rw [pc, output, input]
  rfl


end Discv5.RequestMessage.ARM64
